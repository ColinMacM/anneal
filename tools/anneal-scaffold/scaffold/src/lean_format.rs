// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean type, list, identity, and docstring formatting helpers.

use std::fmt::Write as _;

use serde_json::Value;

fn json_bool(value: &Value, name: &str) -> Result<bool, String> {
    value.get(name).and_then(Value::as_bool).ok_or_else(|| format!("type has no boolean `{name}`"))
}

fn int_width(value: &Value, name: &str) -> Result<&'static str, String> {
    match value.get(name).and_then(Value::as_str) {
        Some("i8") => Ok("i8"),
        Some("i16") => Ok("i16"),
        Some("i32") => Ok("i32"),
        Some("i64") => Ok("i64"),
        Some("i128") => Ok("i128"),
        Some("isize") => Ok("isize"),
        other => Err(format!("unknown integer width {other:?}")),
    }
}

fn mutability(value: &Value) -> Result<&'static str, String> {
    match value.get("mutability").and_then(Value::as_str) {
        Some("shared") => Ok("shared"),
        Some("mut") => Ok("mut"),
        other => Err(format!("unknown mutability {other:?}")),
    }
}

fn boxed(value: &Value, name: &str) -> Result<String, String> {
    lean_ty(value.get(name).ok_or_else(|| format!("type has no `{name}`"))?)
}

/// Captured type kinds without fields, each with the `MirTy` constructor the
/// capture's Lean emitter renders it as.
const NULLARY_TYS: &[(&str, &str)] = &[
    ("bool", "bool"),
    ("char", "char"),
    ("ordering", "ordering"),
    ("unit", "unit"),
    ("never", "never"),
    ("str", "str"),
    ("fmt_formatter", "fmtFormatter"),
];

/// Captured type kinds whose only field is one type, each with that field and
/// the `MirTy` constructor the capture's Lean emitter applies to it.
const WRAPPER_TYS: &[(&str, &str, &str)] = &[
    ("slice", "elem", "slice"),
    ("vec", "elem", "vec"),
    ("box", "pointee", "box"),
    ("range_to", "elem", "rangeTo"),
    ("range_from", "elem", "rangeFrom"),
    ("range", "elem", "range"),
    ("option", "elem", "option"),
    ("unsafe_cell", "inner", "unsafeCell"),
    ("atomic", "inner", "atomic"),
    ("non_null", "pointee", "nonNull"),
];

fn lookup(table: &[(&str, &'static str)], kind: &str) -> Option<&'static str> {
    table.iter().find(|(k, _)| *k == kind).map(|(_, ctor)| *ctor)
}

/// Render a captured type as the `Trusted.MirAst.MirTy` term that the
/// capture's own Lean emitter produces for it.
pub(super) fn lean_ty(ty: &Value) -> Result<String, String> {
    let kind = ty.get("kind").and_then(Value::as_str).ok_or("type has no kind")?;
    if let Some(ctor) = lookup(NULLARY_TYS, kind) {
        return Ok(format!("MirTy.{ctor}"));
    }
    if let Some(&(_, field, ctor)) = WRAPPER_TYS.iter().find(|(k, _, _)| *k == kind) {
        return Ok(format!("(MirTy.{ctor} {})", boxed(ty, field)?));
    }
    Ok(match kind {
        "int" => {
            format!("(MirTy.int IntWidth.{} {})", int_width(ty, "width")?, json_bool(ty, "signed")?)
        }
        "non_zero" => format!(
            "(MirTy.nonZero IntWidth.{} {})",
            int_width(ty, "width")?,
            json_bool(ty, "signed")?
        ),
        "float" => match ty.get("width").and_then(Value::as_str) {
            Some(w @ ("f32" | "f64")) => format!("(MirTy.float FloatWidth.{w})"),
            _ => return Err("float has no valid width".into()),
        },
        "simd" => {
            let elem = ty.get("elem").ok_or("simd has no elem")?;
            let elem_rendered = match elem.get("kind").and_then(Value::as_str) {
                Some("int") => format!(
                    "(SimdElemTy.int IntWidth.{} {})",
                    int_width(elem, "width")?,
                    json_bool(elem, "signed")?
                ),
                Some("float") => match elem.get("width").and_then(Value::as_str) {
                    Some(w @ ("f32" | "f64")) => format!("(SimdElemTy.float FloatWidth.{w})"),
                    _ => return Err("simd float elem has no valid width".into()),
                },
                _ => return Err("simd elem has no valid kind".into()),
            };
            let lanes = ty.get("lanes").and_then(Value::as_u64).ok_or("simd has no lanes")?;
            let align_log2 =
                ty.get("align_log2").and_then(Value::as_u64).ok_or("simd has no align_log2")?;
            format!("(MirTy.simd {elem_rendered} {lanes} {align_log2})")
        }
        "fn_def" => format!(
            "(MirTy.fnDef {})",
            ty.get("id").and_then(Value::as_u64).ok_or("fn_def has no id")?
        ),
        "fn_ptr" => format!(
            "(MirTy.fnPtr {})",
            ty.get("id").and_then(Value::as_u64).ok_or("fn_ptr has no id")?
        ),
        "overflow_pair" => format!(
            "(MirTy.tuple [(MirTy.int IntWidth.{} {}), MirTy.bool])",
            int_width(ty, "width")?,
            json_bool(ty, "signed")?
        ),
        "tuple" => {
            let fields = ty.get("fields").and_then(Value::as_array).ok_or("tuple has no fields")?;
            let fields = fields.iter().map(lean_ty).collect::<Result<Vec<_>, _>>()?;
            format!("(MirTy.tuple {})", lean_list(&fields))
        }
        "struct" | "union" => {
            let ctor = if kind == "struct" { "MirTy.struct_" } else { "MirTy.union_" };
            let layout = ty.get("layout").ok_or_else(|| format!("{kind} has no layout"))?;
            let nat = |key: &str| {
                layout
                    .get(key)
                    .and_then(Value::as_u64)
                    .ok_or_else(|| format!("{kind} layout has no {key}"))
            };
            let offsets = layout
                .get("field_offsets")
                .and_then(Value::as_array)
                .ok_or_else(|| format!("{kind} layout has no field_offsets"))?
                .iter()
                .map(|off| {
                    off.as_u64()
                        .map(|o| o.to_string())
                        .ok_or_else(|| format!("{kind} field offset"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let fields = ty
                .get("fields")
                .and_then(Value::as_array)
                .ok_or_else(|| format!("{kind} has no fields"))?;
            let fields = fields.iter().map(lean_ty).collect::<Result<Vec<_>, _>>()?;
            format!(
                "({ctor} (StructLayout.mk {} {} {} {}) {})",
                nat("id")?,
                nat("size")?,
                nat("align_log2")?,
                lean_list(&offsets),
                lean_list(&fields)
            )
        }
        "ref" => format!("(MirTy.ref Mutability.{} {})", mutability(ty)?, boxed(ty, "pointee")?),
        "raw_ptr" => {
            format!("(MirTy.rawPtr Mutability.{} {})", mutability(ty)?, boxed(ty, "pointee")?)
        }
        "array" => {
            let len = ty.get("len").and_then(Value::as_u64).ok_or("array has no len")?;
            format!("(MirTy.array {} {len})", boxed(ty, "elem")?)
        }
        "enum" => {
            let id = ty.get("id").and_then(Value::as_u64).ok_or("enum has no id")?;
            let tag = ty.get("tag_repr").ok_or("enum has no tag_repr")?;
            let tag = match tag.get("kind").and_then(Value::as_str) {
                Some("zero_sized") => "EnumTagRepr.zeroSized".to_owned(),
                Some("scalar") => format!(
                    "(EnumTagRepr.scalar IntWidth.{} {})",
                    int_width(tag, "width")?,
                    json_bool(tag, "signed")?
                ),
                other => return Err(format!("unknown enum tag_repr {other:?}")),
            };
            let discriminants =
                ty.get("discriminants").and_then(Value::as_array).ok_or("enum discriminants")?;
            let discriminants = discriminants
                .iter()
                .map(|d| {
                    d.as_str()
                        .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                        .map(str::to_owned)
                        .ok_or_else(|| "enum discriminant is not a decimal string".to_owned())
                })
                .collect::<Result<Vec<_>, _>>()?;
            format!(
                "(MirTy.enum {{ id := {id}, discrWidth := IntWidth.{}, discrSigned := {}, \
                 tagRepr := {tag}, discriminants := {} }})",
                int_width(ty, "discr_width")?,
                json_bool(ty, "discr_signed")?,
                lean_list(&discriminants)
            )
        }
        "rec_adt" => {
            let id = ty.get("id").and_then(Value::as_u64).ok_or("rec_adt has no id")?;
            format!("(MirTy.recAdt {id} {})", boxed(ty, "defn")?)
        }
        "rec_self" => {
            let id = ty.get("id").and_then(Value::as_u64).ok_or("rec_self has no id")?;
            format!("(MirTy.recSelf {id})")
        }
        "adt_enum" => {
            let l = ty.get("layout").ok_or("adt_enum has no layout")?;
            let nat = |key: &str| {
                l.get(key)
                    .and_then(Value::as_u64)
                    .ok_or_else(|| format!("adt_enum layout has no {key}"))
            };
            let dec = |obj: &Value, key: &str| {
                obj.get(key)
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                    .map(str::to_owned)
                    .ok_or_else(|| format!("adt_enum {key} is not a decimal string"))
            };
            let discr = l.get("discr").ok_or("adt_enum layout has no discr")?;
            let tag = l.get("tag").ok_or("adt_enum layout has no tag")?;
            let discriminants = l
                .get("discriminants")
                .and_then(Value::as_array)
                .ok_or("adt_enum discriminants")?
                .iter()
                .map(|d| {
                    d.as_str()
                        .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                        .map(str::to_owned)
                        .ok_or_else(|| "adt_enum discriminant is not a decimal string".to_owned())
                })
                .collect::<Result<Vec<_>, _>>()?;
            let enc = l.get("encoding").ok_or("adt_enum layout has no encoding")?;
            let encoding = match enc.get("kind").and_then(Value::as_str) {
                Some("empty") => "AdtTagEncoding.empty".to_owned(),
                Some("single") => "AdtTagEncoding.single".to_owned(),
                Some("direct") => "AdtTagEncoding.direct".to_owned(),
                Some("niche") => {
                    let enat = |key: &str| {
                        enc.get(key)
                            .and_then(Value::as_u64)
                            .ok_or_else(|| format!("adt_enum niche has no {key}"))
                    };
                    format!(
                        "(AdtTagEncoding.niche {} {} {} {})",
                        enat("untagged")?,
                        enat("first")?,
                        enat("last")?,
                        dec(enc, "start")?,
                    )
                }
                other => return Err(format!("unknown adt_enum encoding {other:?}")),
            };
            let variants = ty
                .get("variants")
                .and_then(Value::as_array)
                .ok_or("adt_enum has no variants")?
                .iter()
                .map(lean_ty)
                .collect::<Result<Vec<_>, _>>()?;
            format!(
                "(MirTy.adtEnum {{ id := {}, size := {}, alignLog2 := {}, \
                 discrWidth := IntWidth.{}, discrSigned := {}, discriminants := {}, \
                 tagOffset := {}, tagWidth := IntWidth.{}, tagSigned := {}, \
                 tagValidStart := {}, tagValidEnd := {}, encoding := {encoding} }} {})",
                nat("id")?,
                nat("size")?,
                nat("align_log2")?,
                int_width(discr, "width")?,
                json_bool(discr, "signed")?,
                lean_list(&discriminants),
                nat("tag_offset")?,
                int_width(tag, "width")?,
                json_bool(tag, "signed")?,
                dec(l, "tag_valid_start")?,
                dec(l, "tag_valid_end")?,
                lean_list(&variants),
            )
        }
        "dyn_trait" => {
            let trait_id =
                ty.get("trait_id").and_then(Value::as_u64).ok_or("dyn_trait has no trait_id")?;
            format!("(MirTy.dynTrait {trait_id})")
        }
        "dyn_metadata" => {
            let trait_id =
                ty.get("trait_id").and_then(Value::as_u64).ok_or("dyn_metadata has no trait_id")?;
            format!("(MirTy.dynMetadata {trait_id})")
        }
        other => return Err(format!("unknown type kind `{other}`")),
    })
}

/// The most elements in one Lean list literal, as in the capture's emitter.
pub(super) const MAX_LIST_CHUNK_LEN: usize = 16;

/// Render `items` as a Lean list the way the capture's emitter (`list` in
/// `rustc-capture/src/lean.rs`) does: a literal of at most
/// [`MAX_LIST_CHUNK_LEN`] elements, or a balanced tree of
/// `_root_.List.append` over such literals. A long flat literal expands into
/// nested `let`s that exceed Lean's `maxRecDepth`, while the tree keeps the
/// term's depth logarithmic and is definitionally equal to the flat list.
pub(super) fn lean_list(items: &[String]) -> String {
    fn join(chunks: &[&[String]]) -> String {
        match chunks {
            [] => "[]".to_owned(),
            [leaf] => format!("[{}]", leaf.join(", ")),
            _ => {
                let (left, right) = chunks.split_at(chunks.len() / 2);
                format!("(_root_.List.append {} {})", join(left), join(right))
            }
        }
    }
    let chunks: Vec<&[String]> = items.chunks(MAX_LIST_CHUNK_LEN).collect();
    join(&chunks)
}

/// Render `s` exactly as the capture's Lean emitter renders a body identity:
/// a balanced tree of `Trusted.MirAst.stringAppend` over `String.ofList`
/// leaves of at most 16 numeric `Char`s. A string literal would force Lean to
/// unfold it character by character when comparing it with the captured
/// identity, which exceeds `maxRecDepth` on long identities; matching the
/// captured term keeps `identity_eq` a cheap definitional unfolding.
pub(super) fn lean_identity(s: &str) -> String {
    fn join(chunks: &[&[char]]) -> String {
        match chunks {
            [] => "(_root_.String.ofList [])".to_owned(),
            [leaf] => {
                let chars: Vec<String> =
                    leaf.iter().map(|c| format!("(_root_.Char.ofNat {})", u32::from(*c))).collect();
                format!("(_root_.String.ofList [{}])", chars.join(", "))
            }
            _ => {
                let (left, right) = chunks.split_at(chunks.len() / 2);
                format!("(Trusted.MirAst.stringAppend {} {})", join(left), join(right))
            }
        }
    }
    let chars: Vec<char> = s.chars().collect();
    let chunks: Vec<&[char]> = chars.chunks(MAX_LIST_CHUNK_LEN).collect();
    join(&chunks)
}

/// Render `s` for a Lean doc comment, escaping the comment delimiters and
/// non-ASCII characters.
pub(super) fn doc_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '`' => out.push('\''),
            ' '..='~' => out.push(c),
            _ => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
        }
    }
    out.replace("-/", "- /").replace("/-", "/ -")
}
