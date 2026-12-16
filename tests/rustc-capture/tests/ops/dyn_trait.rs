// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 `&dyn Trait` / `&mut dyn Trait` capture, vtables, and layout
//! query tests.

use serde_json::Value;

use crate::common::*;

#[test]
fn profile_v2_captures_local_dyn_trait_vtables_and_layout_queries() {
    let src = br#"
pub trait ByteHeader {
    fn tag(&self) -> u32;
    fn bump_tag(&mut self, delta: u32) -> u32;
}

#[repr(C)]
pub struct Header4 {
    pub tag: u32,
}

#[repr(C)]
pub struct Header16 {
    pub tag: u32,
    pub flags: u32,
    pub payload: u64,
}

impl ByteHeader for Header4 {
    fn tag(&self) -> u32 {
        self.tag
    }

    fn bump_tag(&mut self, delta: u32) -> u32 {
        self.tag = self.tag.wrapping_add(delta);
        self.tag
    }
}

impl ByteHeader for Header16 {
    fn tag(&self) -> u32 {
        self.tag
    }

    fn bump_tag(&mut self, delta: u32) -> u32 {
        self.tag = self.tag.wrapping_add(delta);
        self.tag
    }
}

pub fn dyn_layout_and_tag(h: &dyn ByteHeader) -> (usize, usize, u32) {
    let sz = core::mem::size_of_val(h);
    let al = core::mem::align_of_val(h);
    (sz, al, h.tag())
}

pub fn dyn_mut_bump_and_size(h: &mut dyn ByteHeader, delta: u32) -> (usize, u32) {
    let sz = core::mem::size_of_val(&*h);
    let next = h.bump_tag(delta);
    (sz, next)
}

pub fn unsize_header4(h: &Header4) -> u32 {
    let d: &dyn ByteHeader = h;
    d.tag()
}
"#;
    let fix = Capture::new(src);
    let out = fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "expected Profile v2 dyn trait capture to succeed: stdout={} stderr={}",
        stdout(&out),
        stderr(&out),
    );
    let env = status(&out);
    assert_eq!(env["status"], "captured", "{env}");
    let ir_json = fix.manifest();
    assert_eq!(ir_json["program"]["mir_profile_version"], 2, "{ir_json}");
    let vtables = ir_json["program"]["vtables"].as_array().expect("program vtables array");
    assert_eq!(vtables.len(), 2, "expected 2 concrete vtables (Header4, Header16): {vtables:?}");
    let mut sizes_aligns: Vec<(u64, u64)> = vtables
        .iter()
        .map(|vt| (vt["size"].as_u64().unwrap(), vt["align_log2"].as_u64().unwrap()))
        .collect();
    sizes_aligns.sort();
    assert_eq!(sizes_aligns, vec![(4, 2), (16, 3)], "{vtables:?}");
    for vt in vtables {
        let methods = vt["methods"].as_array().expect("vtable methods");
        assert!(methods.len() >= 2, "expected tag and bump_tag slots: {vt}");
        assert!(
            methods.iter().any(|m| !m.get("requires_mut").and_then(Value::as_bool).unwrap_or(false)),
            "expected shared &self slot: {vt}"
        );
        assert!(
            methods.iter().any(|m| m.get("requires_mut").and_then(Value::as_bool).unwrap_or(false)),
            "expected mutable &mut self slot: {vt}"
        );
    }
    let ir_text = ir_json.to_string();
    assert!(ir_text.contains("\"vtable_call\""), "expected vtable_call terminator in IR: {ir_text}");
    assert!(ir_text.contains("\"mem_size_of_val\""), "expected mem_size_of_val in IR: {ir_text}");
    assert!(ir_text.contains("\"mem_align_of_val\""), "expected mem_align_of_val in IR: {ir_text}");
    assert!(ir_text.contains("\"dyn_trait\""), "expected dyn_trait type in IR: {ir_text}");

    let lean = fix.lean_source();
    assert!(lean.contains(".vtableCall"), "expected .vtableCall in Captured.lean");
    assert!(lean.contains(".memSizeOfVal"), "expected .memSizeOfVal in Captured.lean");
    assert!(lean.contains(".memAlignOfVal"), "expected .memAlignOfVal in Captured.lean");
    assert!(lean.contains("vtables :="), "expected vtables field in Captured.lean");
}

#[test]
fn profile_v2_refuses_external_boxed_and_unsafe_dyn_traits() {
    let external_src = br#"
pub fn ext_size(d: &dyn core::fmt::Debug) -> usize {
    core::mem::size_of_val(d)
}
"#;
    let ext_fix = Capture::new(external_src);
    let ext_out = ext_fix.command().args(["--select", "ext_size"]).output().unwrap();
    assert!(
        !ext_out.status.success(),
        "expected refusal for external dyn trait: {}",
        String::from_utf8_lossy(&ext_out.stderr),
    );
    let ext_env = status(&ext_out);
    assert_eq!(ext_env["status"], "unsupported", "{ext_env}");
    ext_fix.assert_no_capture_artifacts();

    let boxed_src = br#"
extern crate alloc;
use alloc::boxed::Box;

pub trait LocalObj {
    fn id(&self) -> u32;
}

pub struct Item(pub u32);

impl LocalObj for Item {
    fn id(&self) -> u32 {
        self.0
    }
}

pub fn boxed_id(b: Box<dyn LocalObj>) -> u32 {
    b.id()
}
"#;
    let box_fix = Capture::new(boxed_src);
    let box_out = box_fix.command().args(["--select", "boxed_id"]).output().unwrap();
    assert!(
        !box_out.status.success(),
        "expected refusal for Box<dyn LocalObj>: {}",
        String::from_utf8_lossy(&box_out.stderr),
    );
    let box_env = status(&box_out);
    assert_eq!(box_env["status"], "unsupported", "{box_env}");
    box_fix.assert_no_capture_artifacts();

    let unsafe_impl_src = br#"
pub unsafe trait UnsafeLocal {
    fn id(&self) -> u32;
}

pub struct Item(pub u32);

unsafe impl UnsafeLocal for Item {
    fn id(&self) -> u32 {
        self.0
    }
}

pub fn unsafe_id(d: &dyn UnsafeLocal) -> u32 {
    d.id()
}
"#;
    let unsafe_fix = Capture::new(unsafe_impl_src);
    let unsafe_out = unsafe_fix.command().args(["--select", "unsafe_id"]).output().unwrap();
    assert!(
        !unsafe_out.status.success(),
        "expected refusal for unsafe dyn trait impl: {}",
        String::from_utf8_lossy(&unsafe_out.stderr),
    );
    let unsafe_env = status(&unsafe_out);
    assert_eq!(unsafe_env["status"], "unsupported", "{unsafe_env}");
    unsafe_fix.assert_no_capture_artifacts();
}

#[test]
fn profile_v2_refuses_generic_predicated_excluded_and_supertrait_dyn_traits() {
    let generic_impl_src = br#"
pub trait Obj {
    fn id(&self) -> u32;
}

pub struct Base(pub u32);
pub struct Wrap<T>(pub T);

impl Obj for Base {
    fn id(&self) -> u32 {
        self.0
    }
}

impl<T> Obj for Wrap<T> {
    fn id(&self) -> u32 {
        99
    }
}

pub fn call_obj(o: &dyn Obj) -> u32 {
    o.id()
}
"#;
    let gen_fix = Capture::new(generic_impl_src);
    let gen_out = gen_fix.command().args(["--select", "call_obj"]).output().unwrap();
    assert!(
        !gen_out.status.success(),
        "expected refusal when captured dyn trait has a generic impl: {}",
        String::from_utf8_lossy(&gen_out.stderr),
    );
    let gen_env = status(&gen_out);
    assert_eq!(gen_env["status"], "unsupported", "{gen_env}");
    gen_fix.assert_no_capture_artifacts();

    let predicated_impl_src = br#"
pub trait Obj {
    fn id(&self) -> u32;
}

#[derive(Copy, Clone)]
pub struct Item(pub u32);

impl Obj for Item where Item: Copy {
    fn id(&self) -> u32 {
        self.0
    }
}

pub fn call_obj(o: &dyn Obj) -> u32 {
    o.id()
}
"#;
    let pred_fix = Capture::new(predicated_impl_src);
    let pred_out = pred_fix.command().args(["--select", "call_obj"]).output().unwrap();
    assert!(
        !pred_out.status.success(),
        "expected refusal when captured dyn trait has a predicated impl: {}",
        String::from_utf8_lossy(&pred_out.stderr),
    );
    let pred_env = status(&pred_out);
    assert_eq!(pred_env["status"], "unsupported", "{pred_env}");
    pred_fix.assert_no_capture_artifacts();

    let excluded_impl_src = br#"
pub trait Obj {
    fn id(&self) -> u32;
}

pub struct Good(pub u32);

impl Obj for Good {
    fn id(&self) -> u32 {
        self.0
    }
}

pub struct DebugHost;

impl core::fmt::Debug for DebugHost {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        struct Hidden(u32);
        impl Obj for Hidden {
            fn id(&self) -> u32 {
                self.0
            }
        }
        let _ = Hidden(1);
        Ok(())
    }
}

pub fn call_obj(o: &dyn Obj) -> u32 {
    o.id()
}
"#;
    let excl_fix = Capture::new(excluded_impl_src);
    let excl_out = excl_fix
        .command()
        .args(["--scope=crate", "--exclude-trait", "core::fmt::Debug"])
        .output()
        .unwrap();
    assert!(
        !excl_out.status.success(),
        "expected refusal when captured dyn trait has an excluded impl: {}",
        String::from_utf8_lossy(&excl_out.stderr),
    );
    let excl_env = status(&excl_out);
    assert_eq!(excl_env["status"], "unsupported", "{excl_env}");
    excl_fix.assert_no_capture_artifacts();

    let supertrait_src = br#"
pub unsafe trait UnsafeSuper {
    fn secret(&self) -> u32;
}

pub trait SafeSub: UnsafeSuper {
    fn public(&self) -> u32;
}

pub struct Item(pub u32);

unsafe impl UnsafeSuper for Item {
    fn secret(&self) -> u32 {
        self.0
    }
}

impl SafeSub for Item {
    fn public(&self) -> u32 {
        self.secret()
    }
}

pub fn call_sub(s: &dyn SafeSub) -> u32 {
    s.secret()
}
"#;
    let sup_fix = Capture::new(supertrait_src);
    let sup_out = sup_fix.command().args(["--select", "call_sub"]).output().unwrap();
    assert!(
        !sup_out.status.success(),
        "expected refusal for dyn trait with supertrait: {}",
        String::from_utf8_lossy(&sup_out.stderr),
    );
    let sup_env = status(&sup_out);
    assert_eq!(sup_env["status"], "unsupported", "{sup_env}");
    sup_fix.assert_no_capture_artifacts();
}

#[test]
fn profile_v2_captures_lifetime_generic_vtable_methods_and_erased_generic_dyn_trait() {
    let src = br#"
pub trait LifetimeMethod {
    fn tag<'a>(&'a self, extra: &'a u32) -> u32;
}

#[repr(C)]
pub struct Small(pub u32);

impl LifetimeMethod for Small {
    fn tag<'a>(&'a self, extra: &'a u32) -> u32 {
        self.0.wrapping_add(*extra)
    }
}

pub fn call_lt_method<'a>(o: &'a dyn LifetimeMethod, extra: &'a u32) -> u32 {
    o.tag(extra)
}

pub fn direct_and_virtual<'a>(s: &'a Small, extra: &'a u32) -> u32 {
    let direct = s.tag(extra);
    let obj: &'a dyn LifetimeMethod = s;
    direct.wrapping_add(obj.tag(extra))
}

pub trait GenArg<T> {
    fn id(&self) -> u32;
}

impl<'a> GenArg<&'a u32> for Small {
    fn id(&self) -> u32 {
        self.0
    }
}

pub fn gen_dyn_a<'a>(o: &dyn GenArg<&'a u32>) -> u32 {
    o.id()
}

pub fn gen_dyn_b<'b>(o: &dyn GenArg<&'b u32>) -> u32 {
    gen_dyn_a(o)
}
"#;
    let fix = Capture::new(src);
    let out = fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "expected lifetime-generic vtable methods and region-erased generic dyn trait to capture: stdout={} stderr={}",
        stdout(&out),
        stderr(&out),
    );
    let env = status(&out);
    assert_eq!(env["status"], "captured", "{env}");
    let ir_json = fix.manifest();
    let vtables = ir_json["program"]["vtables"].as_array().expect("program vtables array");
    assert_eq!(vtables.len(), 2, "expected 2 vtables (LifetimeMethod + GenArg<&u32>): {vtables:?}");
    let gen_a = ir_json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|b| b["identity"].as_str().unwrap().ends_with("::gen_dyn_a"))
        .expect("gen_dyn_a body");
    let gen_b = ir_json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|b| b["identity"].as_str().unwrap().ends_with("::gen_dyn_b"))
        .expect("gen_dyn_b body");
    assert_eq!(
        gen_a["local_tys"][1], gen_b["local_tys"][1],
        "region-erased generic dyn trait_id must match across distinct free lifetimes"
    );
}

#[test]
fn profile_v2_refuses_trait_track_caller_and_filters_dyn_auto_trait_impls() {
    let track_caller_src = br#"
pub trait CallerTracked {
    #[track_caller]
    fn tag(&self) -> u32;
}

pub struct Item(pub u32);

impl CallerTracked for Item {
    fn tag(&self) -> u32 {
        self.0
    }
}

pub fn call_tracked(o: &dyn CallerTracked) -> u32 {
    o.tag()
}
"#;
    let tc_fix = Capture::new(track_caller_src);
    let tc_out = tc_fix.command().args(["--select", "call_tracked"]).output().unwrap();
    assert!(
        !tc_out.status.success(),
        "expected refusal for trait-level #[track_caller] vtable method: {}",
        String::from_utf8_lossy(&tc_out.stderr),
    );
    let tc_env = status(&tc_out);
    assert_eq!(tc_env["status"], "unsupported", "{tc_env}");
    tc_fix.assert_no_capture_artifacts();

    let sync_auto_src = br#"
pub trait SyncObj {
    fn id(&self) -> u32;
}

#[repr(C)]
pub struct Good(pub u32);

pub struct LocalOnly(core::cell::Cell<u32>);

impl SyncObj for Good {
    fn id(&self) -> u32 {
        self.0
    }
}

impl SyncObj for LocalOnly {
    fn id(&self) -> u32 {
        self.0.get()
    }
}

pub fn call_sync_only(o: &(dyn SyncObj + Sync)) -> u32 {
    o.id()
}

pub fn call_any(o: &dyn SyncObj) -> u32 {
    o.id()
}
"#;
    let sync_fix = Capture::new(sync_auto_src);
    let sync_out = sync_fix
        .command()
        .args(["--select", "call_sync_only"])
        .output()
        .unwrap();
    assert!(
        sync_out.status.success(),
        "expected &(dyn SyncObj + Sync) to filter out !Sync Cell impl: stdout={} stderr={}",
        stdout(&sync_out),
        stderr(&sync_out),
    );
    let sync_env = status(&sync_out);
    assert_eq!(sync_env["status"], "captured", "{sync_env}");
    let ir_json = sync_fix.manifest();
    let vtables = ir_json["program"]["vtables"].as_array().expect("program vtables array");
    assert_eq!(vtables.len(), 1, "expected only Good vtable for dyn SyncObj + Sync: {vtables:?}");

    let any_fix = Capture::new(sync_auto_src);
    let any_out = any_fix.command().args(["--select", "call_any"]).output().unwrap();
    assert!(
        !any_out.status.success(),
        "expected &dyn SyncObj (without + Sync) to fail closed on Cell impl: {}",
        String::from_utf8_lossy(&any_out.stderr),
    );
    let any_env = status(&any_out);
    assert_eq!(any_env["status"], "unsupported", "{any_env}");
    any_fix.assert_no_capture_artifacts();
}

#[test]
fn profile_v2_refuses_colliding_sibling_dyn_traits_and_zero_impl_unsafe_or_abi_virtual_calls() {
    // Sibling block-local structs with identical Debug/def_path_str used as
    // generic arguments to `dyn Tag<K>` must fail closed on structural
    // identity collision instead of collapsing onto one `trait_id`.
    let sibling_generic_src = br#"
pub trait Tag<T> {
    fn tag(&self) -> u32;
}

pub struct A(pub u32);
pub struct B(pub u32);

pub fn use_both() -> u32 {
    let x = {
        struct K;
        impl Tag<K> for A {
            fn tag(&self) -> u32 { self.0 }
        }
        let a = A(1);
        let d: &dyn Tag<K> = &a;
        d.tag()
    };
    let y = {
        struct K;
        impl Tag<K> for B {
            fn tag(&self) -> u32 { self.0 }
        }
        let b = B(2);
        let d: &dyn Tag<K> = &b;
        d.tag()
    };
    x.wrapping_add(y)
}
"#;
    let sg_fix = Capture::new(sibling_generic_src);
    let sg_out = sg_fix.command().args(["--select", "use_both"]).output().unwrap();
    assert!(
        !sg_out.status.success(),
        "expected colliding sibling generic dyn Tag<K> traits to fail closed: {}",
        String::from_utf8_lossy(&sg_out.stderr),
    );
    let sg_env = status(&sg_out);
    assert_eq!(sg_env["status"], "unsupported", "{sg_env}");
    sg_fix.assert_no_capture_artifacts();

    // Sibling methodless block-local traits with identical `def_path_str` must
    // also fail closed on structural identity collision (e.g., `size_of_val`).
    let sibling_methodless_src = br#"
pub fn use_methodless() -> usize {
    let s1 = {
        trait T {}
        impl T for u32 {}
        let v: u32 = 1;
        let d: &dyn T = &v;
        core::mem::size_of_val(d)
    };
    let s2 = {
        trait T {}
        impl T for u64 {}
        let v: u64 = 2;
        let d: &dyn T = &v;
        core::mem::size_of_val(d)
    };
    s1.wrapping_add(s2)
}
"#;
    let sm_fix = Capture::new(sibling_methodless_src);
    let sm_out = sm_fix.command().args(["--select", "use_methodless"]).output().unwrap();
    assert!(
        !sm_out.status.success(),
        "expected colliding sibling methodless dyn T traits to fail closed: {}",
        String::from_utf8_lossy(&sm_out.stderr),
    );
    let sm_env = status(&sm_out);
    assert_eq!(sm_env["status"], "unsupported", "{sm_env}");
    sm_fix.assert_no_capture_artifacts();

    // Zero-impl traits with `unsafe fn` or `extern "C" fn` virtual methods must
    // fail closed inside `virtual_trait_call` even when no local impl exists.
    let zero_impl_unsafe_src = br#"
pub trait ZeroUnsafe {
    unsafe fn danger(&self) -> u32;
}

pub unsafe fn call_unsafe(o: &dyn ZeroUnsafe) -> u32 {
    unsafe { o.danger() }
}
"#;
    let zu_fix = Capture::new(zero_impl_unsafe_src);
    let zu_out = zu_fix.command().args(["--select", "call_unsafe"]).output().unwrap();
    assert!(
        !zu_out.status.success(),
        "expected zero-impl unsafe fn virtual call to fail closed: {}",
        String::from_utf8_lossy(&zu_out.stderr),
    );
    let zu_env = status(&zu_out);
    assert_eq!(zu_env["status"], "unsupported", "{zu_env}");
    zu_fix.assert_no_capture_artifacts();

    let zero_impl_abi_src = br#"
pub trait ZeroExternC {
    extern "C" fn c_method(&self) -> u32;
}

pub fn call_abi(o: &dyn ZeroExternC) -> u32 {
    o.c_method()
}
"#;
    let za_fix = Capture::new(zero_impl_abi_src);
    let za_out = za_fix.command().args(["--select", "call_abi"]).output().unwrap();
    assert!(
        !za_out.status.success(),
        "expected zero-impl extern \"C\" virtual call to fail closed: {}",
        String::from_utf8_lossy(&za_out.stderr),
    );
    let za_env = status(&za_out);
    assert_eq!(za_env["status"], "unsupported", "{za_env}");
    za_fix.assert_no_capture_artifacts();
}

#[test]
fn profile_v2_refuses_struct_carrying_dyn_trait_ref_field() {
    for (name, src) in [
        (
            "struct-shared-dyn-ref-field",
            &b"pub trait T { fn f(&self) -> u32; }\nimpl T for u32 { fn f(&self) -> u32 { *self } }\npub struct Wrap<'a>(pub &'a dyn T);\npub fn use_wrap<'a>(w: Wrap<'a>) -> u32 { w.0.f() }\n"[..],
        ),
        (
            "struct-mut-dyn-ref-field",
            &b"pub trait T { fn f(&mut self) -> u32; }\nimpl T for u32 { fn f(&mut self) -> u32 { *self } }\npub struct WrapMut<'a>(pub &'a mut dyn T);\npub fn use_wrap_mut<'a>(w: WrapMut<'a>) -> u32 { w.0.f() }\n"[..],
        ),
    ] {
        let fix = Capture::new(src);
        let out = fix.command().arg("--scope=crate").output().unwrap();
        assert!(
            !out.status.success(),
            "{name}: expected struct carrying dyn Trait ref field to fail closed: {}",
            String::from_utf8_lossy(&out.stderr),
        );
        let env = status(&out);
        assert_eq!(env["status"], "unsupported", "{name}: {env}");
        let reason = env["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            reason.contains("outside the Profile v2 owned data fragment: Wrap"),
            "{name}: expected refusal reason containing 'outside the Profile v2 owned data \
             fragment: Wrap', got {env}"
        );
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_refuses_zero_admissible_vtable_impls() {
    // (a) Library trait with 0 local impls must fail closed rather than
    // emitting an uninhabited entry domain or skipping VtableCall checks.
    let empty_trait_src = br#"
pub trait Empty {
    fn f(&self) -> u32;
}

pub fn call_empty(e: &dyn Empty) -> u32 {
    e.f()
}

pub fn size_empty(e: &dyn Empty) -> usize {
    core::mem::size_of_val(e)
}
"#;
    for sel in ["call_empty", "size_empty"] {
        let fix = Capture::new(empty_trait_src);
        let out = fix.command().args(["--select", sel]).output().unwrap();
        assert!(
            !out.status.success(),
            "{sel}: expected zero-impl dyn Empty to fail closed: {}",
            String::from_utf8_lossy(&out.stderr),
        );
        let env = status(&out);
        assert_eq!(env["status"], "unsupported", "{sel}: {env}");
        let reasons: String = env["unsupported"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|e| e["reason"].as_str())
            .collect::<Vec<_>>()
            .join("; ");
        assert!(
            reasons.contains("zero admissible local vtable implementations"),
            "{sel}: expected zero-admissible-vtable reason, got {env}"
        );
        fix.assert_no_capture_artifacts();
    }

    // (b) `&(dyn Foo + Send)` whose only local impl is `!Send` filters down to
    // zero admissible candidates and must fail closed.
    let not_send_src = br#"
pub trait Foo {
    fn f(&self) -> u32;
}

pub struct NotSend(pub *const u8);

impl Foo for NotSend {
    fn f(&self) -> u32 {
        1
    }
}

pub fn call_send(x: &(dyn Foo + Send)) -> u32 {
    x.f()
}
"#;
    let ns_fix = Capture::new(not_send_src);
    let ns_out = ns_fix.command().args(["--select", "call_send"]).output().unwrap();
    assert!(
        !ns_out.status.success(),
        "expected &(dyn Foo + Send) with only !Send impl to fail closed: {}",
        String::from_utf8_lossy(&ns_out.stderr),
    );
    let ns_env = status(&ns_out);
    assert_eq!(ns_env["status"], "unsupported", "{ns_env}");
    let ns_reasons: String = ns_env["unsupported"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|e| e["reason"].as_str())
        .collect::<Vec<_>>()
        .join("; ");
    assert!(
        ns_reasons.contains("zero admissible local vtable implementations"),
        "expected zero-admissible-vtable reason for !Send impl, got {ns_env}"
    );
    ns_fix.assert_no_capture_artifacts();

    // (c) Generic `&dyn Gen<u64>` when only `impl Gen<u32>` exists locally
    // filters down to zero matching impls and must fail closed.
    let gen_mismatch_src = br#"
pub trait Gen<T> {
    fn val(&self) -> u32;
}

pub struct Local(pub u32);

impl Gen<u32> for Local {
    fn val(&self) -> u32 {
        self.0
    }
}

pub fn call_gen_u64(x: &dyn Gen<u64>) -> u32 {
    x.val()
}
"#;
    let gm_fix = Capture::new(gen_mismatch_src);
    let gm_out = gm_fix.command().args(["--select", "call_gen_u64"]).output().unwrap();
    assert!(
        !gm_out.status.success(),
        "expected &dyn Gen<u64> with only impl Gen<u32> to fail closed: {}",
        String::from_utf8_lossy(&gm_out.stderr),
    );
    let gm_env = status(&gm_out);
    assert_eq!(gm_env["status"], "unsupported", "{gm_env}");
    let gm_reasons: String = gm_env["unsupported"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|e| e["reason"].as_str())
        .collect::<Vec<_>>()
        .join("; ");
    assert!(
        gm_reasons.contains("zero admissible local vtable implementations"),
        "expected zero-admissible-vtable reason for generic arg mismatch, got {gm_env}"
    );
    gm_fix.assert_no_capture_artifacts();

    // (d) Uninhabited local concrete impls (`core::convert::Infallible`,
    // `[core::convert::Infallible; 1]`) must be refused rather than admitted
    // as vtables producing a vacuously False `ValidEntryArgsV2` domain.
    for (label, impl_ty) in [
        ("infallible", "core::convert::Infallible"),
        ("infallible-array-1", "[core::convert::Infallible; 1]"),
    ] {
        let src = format!(
            "pub trait VoidTrait {{\n\
                 fn f(&self) -> u32;\n\
             }}\n\
             impl VoidTrait for {impl_ty} {{\n\
                 fn f(&self) -> u32 {{ 0 }}\n\
             }}\n\
             pub fn call_void(v: &dyn VoidTrait) -> u32 {{\n\
                 v.f()\n\
             }}\n"
        );
        let fix = Capture::new(src.as_bytes());
        let out = fix.command().args(["--select", "call_void"]).output().unwrap();
        assert!(
            !out.status.success(),
            "{label}: expected uninhabited dyn impl to fail closed: {}",
            String::from_utf8_lossy(&out.stderr),
        );
        let env = status(&out);
        assert_eq!(env["status"], "unsupported", "{label}: {env}");
        let reasons: String = env["unsupported"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|e| e["reason"].as_str())
            .collect::<Vec<_>>()
            .join("; ");
        assert!(
            reasons.contains("outside Profile v2 concrete dyn types")
                || reasons.contains("zero admissible local vtable implementations"),
            "{label}: expected uninhabited dyn refusal reason, got {env}"
        );
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_dyn_trait_pins_same_signature_method_slots() {
    // Two trait methods with identical signatures (`fn first(&self) -> u32`
    // and `fn second(&self) -> u32`): pin the exact `VtableCall.slot_idx` ->
    // `VTableMethodEntry.callee` -> `body.identity` mapping so any slot
    // permutation between `first` and `second` fails immediately.
    let src = br#"
pub trait PairOps {
    fn first(&self) -> u32;
    fn second(&self) -> u32;
}

pub struct Alpha(pub u32);
pub struct Beta(pub u32);

impl PairOps for Alpha {
    fn first(&self) -> u32 {
        self.0.wrapping_add(10)
    }
    fn second(&self) -> u32 {
        self.0.wrapping_add(20)
    }
}

impl PairOps for Beta {
    fn first(&self) -> u32 {
        self.0.wrapping_add(100)
    }
    fn second(&self) -> u32 {
        self.0.wrapping_add(200)
    }
}

pub fn call_first(p: &dyn PairOps) -> u32 {
    p.first()
}

pub fn call_second(p: &dyn PairOps) -> u32 {
    p.second()
}
"#;
    let fix = Capture::new(src);
    let out = fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "expected PairOps crate capture to succeed: {}",
        String::from_utf8_lossy(&out.stderr),
    );
    let manifest = fix.manifest();
    let bodies = manifest["program"]["bodies"]
        .as_array()
        .expect("program bodies array");
    let vtables = manifest["program"]["vtables"]
        .as_array()
        .expect("program vtables array");
    assert_eq!(vtables.len(), 2, "expected Alpha and Beta vtables: {vtables:?}");

    let find_vtable_call_slot = |fn_suffix: &str| -> (u64, u64) {
        let body = bodies
            .iter()
            .find(|b| {
                b["identity"]
                    .as_str()
                    .is_some_and(|id| id.ends_with(fn_suffix))
            })
            .unwrap_or_else(|| panic!("missing body ending with {fn_suffix}"));
        for blk in body["blocks"].as_array().expect("blocks array") {
            let term = &blk["terminator"];
            if term["kind"] == "vtable_call" {
                let tid = term["trait_id"].as_u64().expect("vtable_call trait_id");
                let slot = term["slot_idx"].as_u64().expect("vtable_call slot_idx");
                return (tid, slot);
            }
        }
        panic!("no vtable_call terminator found in {fn_suffix}: {body}");
    };

    let (tid_first, slot_first) = find_vtable_call_slot("::call_first");
    let (tid_second, slot_second) = find_vtable_call_slot("::call_second");
    assert_eq!(tid_first, tid_second, "both calls must target the same trait_id");
    assert_ne!(
        slot_first, slot_second,
        "first and second must occupy distinct vtable slots"
    );
    // rustc COMMON_VTABLE_ENTRIES reserves slots 0 (drop), 1 (size), 2 (align).
    assert!(slot_first >= 3, "expected method slot >= 3, got {slot_first}");
    assert!(slot_second >= 3, "expected method slot >= 3, got {slot_second}");

    for vt in vtables {
        assert_eq!(vt["trait_id"].as_u64(), Some(tid_first));
        let methods = vt["methods"].as_array().expect("vtable methods");
        assert_eq!(methods.len(), 2, "expected exactly 2 methods in {vt}");

        let first_entry = methods
            .iter()
            .find(|m| m["slot_idx"].as_u64() == Some(slot_first))
            .unwrap_or_else(|| panic!("missing slot_first={slot_first} in {vt}"));
        let second_entry = methods
            .iter()
            .find(|m| m["slot_idx"].as_u64() == Some(slot_second))
            .unwrap_or_else(|| panic!("missing slot_second={slot_second} in {vt}"));

        let first_callee_idx = first_entry["callee"].as_u64().expect("first callee idx") as usize;
        let second_callee_idx = second_entry["callee"].as_u64().expect("second callee idx") as usize;
        let first_id = bodies[first_callee_idx]["identity"].as_str().unwrap();
        let second_id = bodies[second_callee_idx]["identity"].as_str().unwrap();

        assert!(
            first_id.ends_with("::first"),
            "slot_first={slot_first} must dispatch to ::first, got `{first_id}`"
        );
        assert!(
            second_id.ends_with("::second"),
            "slot_second={slot_second} must dispatch to ::second, got `{second_id}`"
        );
    }
}
