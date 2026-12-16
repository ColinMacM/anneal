// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_corpus_scan::{CrateScanReport as Rep, MacroOrigin, SCAN_SCHEMA};

const DRV: &str = env!("CARGO_BIN_EXE_anneal-corpus-scan-driver");
const AMB: &str = "crate_gate_ambient_builtin_macros_and_exported_macros";
const EXT: &str = "crate_gate_external_deps_proc_macro";
const CTFE_B: &str = "ctfe_ambient_location_and_intrinsics";
const LANG: &str = "crate_gate_crate_local_lang_items";
const LIB: &str = "--crate-type=lib";

struct Ctx(PathBuf, String, String);
impl Drop for Ctx {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
impl Ctx {
    fn new(tag: &str) -> Self {
        let p = env::temp_dir().join(format!("anneal-drv-{tag}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(p.join("src")).unwrap();
        let rc = env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        let sr = Command::new(&rc).args(["--print", "sysroot"]).output().unwrap();
        Self(p, rc, format!("--sysroot={}", String::from_utf8(sr.stdout).unwrap().trim()))
    }
    fn exec(&self, exe: &str, out: &Path, st: bool, ex: &[&str], ev: &[(&str, &str)]) -> i32 {
        let mut c = Command::new(exe);
        c.current_dir(&self.0).env("CARGO_MANIFEST_DIR", &self.0);
        c.env("ANNEAL_CORPUS_SCAN_OUT", out).env("ANNEAL_CORPUS_SCAN_RUSTC", &self.1);
        c.env("ANNEAL_CORPUS_SCAN_STOP", if st { "1" } else { "0" });
        for &(k, v) in ev {
            c.env(k, v);
        }
        c.args(ex).output().unwrap().status.code().unwrap_or(1)
    }
    fn rustc(&self, exe: &str, out: &Path, a: &[&str]) -> i32 {
        let od = self.0.to_str().unwrap();
        self.exec(exe, out, true, &[a, &["--edition=2024", &self.2, "--out-dir", od]].concat(), &[])
    }
    fn run(&self, o: &Path, st: bool, p: &str, n: &str, x: &[&str], e: &[(&str, &str)]) -> i32 {
        let od = self.0.to_str().unwrap();
        let b = [p, "--crate-name", n, "--edition=2024", &self.2, "--out-dir", od];
        self.exec(DRV, o, st, &[&b[..], x].concat(), e)
    }
    fn scan(&self, s: &str, st: bool, x: &[&str], e: &[(&str, &str)]) -> (Option<Rep>, i32) {
        let out = self.0.join("report.json");
        let _ = fs::remove_file(&out);
        fs::write(self.0.join("src/lib.rs"), s).unwrap();
        let rc = self.run(&out, st, "src/lib.rs", "sample", x, e);
        (fs::read_to_string(&out).ok().map(|s| serde_json::from_str(&s).unwrap()), rc)
    }
    fn lib(&self, src: &str, ex: &[&str]) -> Rep {
        self.scan(src, true, &[&[LIB], ex].concat(), &[]).0.unwrap()
    }
}

fn has(v: &[String], s: &str) -> bool {
    v.iter().any(|b| b == s)
}
fn ub(r: &Rep, s: &str) -> bool {
    has(&r.unit_level_blockers, s)
}
fn cb(r: &Rep, s: &str) -> bool {
    has(&r.crate_level_blockers, s)
}
fn read_rep(p: &Path) -> Rep {
    serde_json::from_str(&fs::read_to_string(p).unwrap()).unwrap()
}
fn bad(r: &Rep, rc: i32) {
    assert!(rc != 0 && r.rustc_exit_code != 0 && r.post_write_compiler_error);
    assert_eq!(r.transitive_admitted_loc, 0);
}
fn ok_open(r: &Rep) {
    assert!(!r.post_write_compiler_error && r.scanned_loc > 0 && !r.functions.is_empty());
    assert!(r.direct_admitted_loc > 0 && r.transitive_admitted_loc > 0);
}
fn libcore(rc: &str) -> String {
    let o = Command::new(rc).args(["--print=target-libdir"]).output().unwrap();
    let d = fs::read_dir(String::from_utf8(o.stdout).unwrap().trim()).unwrap();
    let p = d.flatten().map(|e| e.path()).find(|p| {
        p.file_name().is_some_and(|n| {
            n.to_string_lossy().starts_with("libcore-") && n.to_string_lossy().ends_with(".rmeta")
        })
    });
    p.unwrap().display().to_string()
}

#[test]
fn driver_unit_macro_gates_and_post_write_error() {
    let x = Ctx::new("unit");
    let c = x.lib("pub fn add(a: u32, b: u32) -> u32 { a + b }\n", &[]);
    ok_open(&c);
    assert_eq!(c.schema, SCAN_SCHEMA);
    assert!(c.unit_level_blockers.is_empty() && c.functions[0].direct_blockers.is_empty());
    let unw = x.lib("pub union U{a:u8,b:u8}pub static S:u32=1;unsafe extern \"C\"{fn ext()->u32;}\npub fn fl(x:f64)->f64{x+1.0}pub unsafe fn op(p:*const u8,u:U)->u32{unsafe{core::arch::asm!(\"\");*p as u32+u.a as u32+S+ext()}}\n", &[]);
    assert_eq!((unw.direct_admitted_loc, unw.transitive_admitted_loc), (0, 0));
    assert!(unw.functions.iter().all(|f| !f.direct_admissible && !f.transitive_admissible));
    let g = x.lib("pub static S:u32=1;\npub unsafe trait M{}\npub fn f()->u32{line!()+S}", &[]);
    assert!(cb(&g, "item_statics_and_static_mut") && cb(&g, "item_unsafe_trait_or_impl"));
    assert!(ub(&g, AMB) && g.unsafe_trait_or_impl_decls == 1 && g.transitive_admitted_loc == 0);
    let e = x.lib("macro_rules! w{($e:expr)=>{let _x=$e;}}\n#[macro_export] macro_rules! m{()=>{}}\npub fn g(a:u32)->u32{w!(a+1);a}\n", &[]);
    let f = e.functions.iter().find(|f| f.def_path.ends_with("g")).unwrap();
    assert!(cb(&e, AMB) && e.unit_level_blockers.is_empty());
    assert!(f.macro_origin == MacroOrigin::DirectSource && !f.unique_source_lines.is_empty());
    let p = x.lib("macro_rules! pm{($x:expr)=>{$x}}\npub fn g(a:u32)->u32{pm!(a)}", &[]);
    ok_open(&p);
    assert!(p.crate_level_blockers.is_empty() && p.unit_level_blockers.is_empty());
    let sym = x.lib("pub trait T{unsafe extern \"C\" fn f(&self);}\n#[unsafe(no_mangle)] pub fn nm()->u32{1}\n#[unsafe(export_name=\"e\")] pub fn ex()->u32{2}\n", &[]);
    let ffi = "item_extern_ffi_and_non_rust_abi";
    assert!(cb(&sym, "item_unsafe_trait_or_impl") && cb(&sym, ffi));
    assert!(sym.unsafe_trait_or_impl_decls == 1 && !sym.functions.is_empty());
    assert!(sym.functions.iter().all(|f| has(&f.direct_blockers, ffi)));
    let nbt = x.lib("#![no_builtins]\npub trait T { fn m(&self); }\n", &[]);
    assert!(cb(&nbt, "crate_gate_codegen_attrs"));
    let bin = x.scan("fn main() {}\n", true, &[], &[]).0.unwrap();
    ok_open(&bin);
    assert!(bin.unit_level_blockers.is_empty());
    let bb = x.scan("fn broken(\n", true, &[], &[]).0.unwrap();
    assert_eq!((&*bin.crate_type, &*bin.edition, &*bb.crate_type), ("bin", "2024", "bin"));
    let nd = "const _: () = assert!(!cfg!(debug_assertions));\npub fn ok() -> u32 { 1 }\n";
    let dbg = &[LIB, "-Cdebug-assertions=yes"];
    assert!(matches!(x.scan(nd, true, dbg, &[]), (Some(_), 0)));
    assert_ne!(x.scan(nd, true, dbg, &[("ANNEAL_CORPUS_SCAN_NO_PINNED_FLAGS", "1")]).1, 0);
    let (resp, rsp_out) = (x.0.join("flags.rsp"), x.0.join("rsp.json"));
    fs::write(&resp, "--cfg=miri=\"1\"\n--extern=x=/no.rlib\n").unwrap();
    fs::write(x.0.join("src/lib.rs"), "pub fn a() -> u32 { 0 }\n").unwrap();
    let ra = format!("@{}", resp.display());
    assert_eq!(x.rustc(DRV, &rsp_out, &[&ra, "src/lib.rs", "--crate-name=sample", LIB]), 0);
    let mf = read_rep(&rsp_out);
    assert!(ub(&mf, "crate_gate_cfg_miri") && ub(&mf, EXT));
    let df = x.lib("pub fn h() -> u32 { 7 }\n", &["--crate-type=dylib"]);
    assert!(df.crate_type == "rlib,dylib" && ub(&df, EXT));
    let st_f = x.lib("#![allow(stable_features)]#![feature(associated_consts)]pub fn f(){}", &[]);
    let un_f = x.lib("#![feature(box_patterns)]\npub fn f() -> u32 { 1 }\n", &[]);
    let fg = "crate_gate_feature_flags";
    ok_open(&st_f);
    assert!(!ub(&st_f, fg) && ub(&un_f, fg));
    let pw = "fn mf<T>() { const { panic!(\"p\"); } }\npub fn e() { mf::<u8>(); }\n";
    for fl in [&[LIB][..], &[LIB, "-Ztreat-err-as-bug=1"][..]] {
        let (rep, rc) = x.scan(pw, false, fl, &[]);
        bad(&rep.unwrap(), rc);
    }
    let st = x.0.join("stale.json");
    fs::write(x.0.join("src/lib.rs"), "pub fn ok() -> u32 { 1 }\n").unwrap();
    assert_eq!(x.run(&st, true, "src/lib.rs", "sample", &[LIB], &[]), 0);
    ok_open(&read_rep(&st));
    fs::write(x.0.join("src/lib.rs"), "pub fn broken(\n").unwrap();
    let brc = x.run(&st, true, "src/lib.rs", "sample", &[LIB], &[]);
    bad(&read_rep(&st), brc);
}

#[test]
fn external_crates_and_gate_regressions() {
    let x = Ctx::new("ext");
    let (d_rs, l_rs, m_rs, pm_rs) = ("src/dep.rs", "src/pkg.rs", "src/main.rs", "src/w.rs");
    let w = |f: &str, s: &str| fs::write(x.0.join(f), s).unwrap();
    w(d_rs, "pub fn val() -> u32 { 7 }\npub fn as_ptr() -> *const u8 { &0 }\n");
    w(l_rs, "#[derive(Clone, Copy)] pub struct S(pub u8);\n#[test] fn t() {}\n");
    w(m_rs, "#[test] fn t() {}\nfn main() {}\n");
    const PM: &str = "extern crate proc_macro;\nuse proc_macro::{Delimiter, Group, Span, TokenStream, TokenTree};\nfn ms(s: &str) -> TokenStream { s.parse::<TokenStream>().unwrap().into_iter().map(|mut t| { t.set_span(Span::mixed_site()); t }).collect() }\n#[proc_macro] pub fn wrap(ts: TokenStream) -> TokenStream { let mut b = ms(\"let _s = 1;\"); b.extend(ts); let mut g = TokenTree::Group(Group::new(Delimiter::Brace, b)); g.set_span(Span::mixed_site()); [ms(\"pub fn m_a() -> u32\"), TokenStream::from(g), ms(\"pub fn m_b() -> u32 { 2 }\")].into_iter().flatten().collect() }\n";
    w(pm_rs, PM);
    let (od, no) = (x.0.to_str().unwrap(), x.0.join("none.json"));
    assert_eq!(x.rustc(&x.1, &no, &[d_rs, "--crate-name=dep", LIB]), 0);
    assert_eq!(x.rustc(&x.1, &no, &[pm_rs, "--crate-name=pm_wrap", "--crate-type=proc-macro"]), 0);
    let wr = x.lib("extern crate pm_wrap;\npm_wrap::wrap!(\n    42\n);\n", &["-L", od]);
    let f_ma = wr.functions.iter().find(|f| f.def_path.ends_with("m_a")).unwrap();
    let ls = &f_ma.unique_source_lines;
    assert!(ls.contains(&("src/lib.rs".into(), 3)) && !ls.iter().any(|l| l.1 == 2));
    let ext = format!("alloc={}", x.0.join("libdep.rlib").display());
    let np = format!("noprelude:core={}", libcore(&x.1));
    let dep_r = x.lib(
        "extern crate dep;\npub fn f() -> (u32, *const u8) { (dep::val(), dep::as_ptr()) }\n",
        &["-L", od],
    );
    assert!(
        ub(&dep_r, EXT)
            && !has(&dep_r.functions[0].direct_blockers, "core_slice_as_ptr_from_raw_parts")
    );
    assert!(ub(&x.lib("pub fn f() -> u32 { 1 }\n", &["--extern", &ext]), EXT));
    assert!(ub(&x.lib("extern crate proc_macro;\npub fn f() -> u32 { 1 }\n", &[]), EXT));
    let np_r =
        x.lib("#![no_std]\npub fn f() -> u32 { 1 }\n", &["-Zunstable-options", "--extern", &np]);
    ok_open(&np_r);
    assert!(!ub(&np_r, EXT));
    for s in [
        "#[global_allocator] static A: std::alloc::System = std::alloc::System; pub fn ok()->u32{1}",
        "#![feature(alloc_error_handler)]#![no_std]#[alloc_error_handler] fn o(_:core::alloc::Layout)->!{loop{}} pub fn ok()->u32{1}",
    ] {
        let r = x.lib(s, &[]);
        assert!(
            !r.post_write_compiler_error
                && !r.functions[0].transitive_admissible
                && ub(&r, LANG)
                && cb(&r, LANG)
        );
    }
    let drv = x.lib("#[derive(Clone, Copy)] pub struct S(pub u8);\n#[inline(always)] pub fn ok(x: S) -> u8 { x.0 }\n", &[]);
    let ok_f = drv.functions.iter().find(|f| f.def_path == "ok" || f.def_path.ends_with("::ok"));
    assert!(drv.unsafe_trait_or_impl_decls == 0 && drv.crate_level_blockers.is_empty());
    assert!(ok_f.unwrap().direct_blockers.is_empty());
    let gd = x.0.join("g");
    fs::create_dir_all(&gd).unwrap();
    fs::write(gd.join("g.rs"), "pub fn gen_fn() -> u32 { 42 }\n").unwrap();
    let ev = &[("OUT_DIR", gd.to_str().unwrap())];
    let og = x.scan("include!(concat!(env!(\"OUT_DIR\"),\"/g.rs\"));", true, &[LIB], ev).0.unwrap();
    let eod = x.scan("pub fn ok() -> u32 { 1 }\n", true, &[LIB], &[("OUT_DIR", "")]).0.unwrap();
    assert!(og.out_dir_generated_loc > 0 && eod.scanned_loc > 0 && eod.out_dir_generated_loc == 0);
    let wr_p = x.0.join("wrap.json");
    assert_eq!(x.rustc(DRV, &wr_p, &[&x.1, l_rs, "--crate-name=wrap", LIB]), 0);
    ok_open(&read_rep(&wr_p));
    let nb = x.lib("#![no_builtins]\npub fn f() -> u32 { 1 }\n", &[]);
    assert!(has(&nb.functions[0].direct_blockers, "crate_gate_codegen_attrs"));
    let ph = "#![no_std]\n#![no_main]\n#[panic_handler]\nfn p(_: &core::panic::PanicInfo) -> ! { loop {} }\npub fn ok() -> u32 { 1 }\n";
    let bph = x.scan(ph, true, &["--crate-type=bin", "-Cpanic=abort"], &[]).0.unwrap();
    let lph = x.lib(ph, &["-Cpanic=abort"]);
    ok_open(&bph);
    assert!(cb(&bph, LANG) && !ub(&bph, LANG) && ub(&lph, LANG));
    let oj = x.0.join("out_json");
    for (p, fl) in [(l_rs, LIB), (m_rs, "--crate-type=bin"), (l_rs, "--test"), (m_rs, "--test")] {
        assert_eq!(x.run(&oj, true, p, "pkg", &[fl], &[]), 0);
    }
    assert_eq!(fs::read_dir(&oj).unwrap().count(), 4);
    let em: &[&str] = &[LIB, "--emit=metadata"];
    assert_eq!(x.exec(DRV, &no, true, &[&x.1, "--crate-name=sample", "--version"], &[]), 0);
    let bs = &[&x.1, d_rs, "--crate-name=build_script_build", LIB, "--emit=metadata"];
    assert_eq!(x.rustc(DRV, &no, bs), 0);
    let (sk, rc) =
        x.scan("pub fn ok() -> u32 { 1 }\n", true, em, &[("ANNEAL_CORPUS_SCAN_CRATES", "other")]);
    assert!(rc == 0 && sk.is_none() && !no.exists());
}

#[test]
fn ctfe_audit_gates_ambient_location_fn_ptrs_and_static_reads() {
    let x = Ctx::new("ctfe");
    let pos = [
        "const fn f()->u32{core::panic::Location::caller().line()} pub const C:u32=f();",
        "static S: u8 = 1;\npub const P: *const u8 = &S;\n",
        "pub fn f() -> u32 { const { core::panic::Location::caller().line() } }\n",
        "#[track_caller]\nconst fn f() -> u32 { core::panic::Location::caller().line() }\npub const X: u32 = f();\n",
        "#[track_caller]\nconst fn f() -> u32 { 1 }\npub const F: fn() -> u32 = f;\n",
        "pub const FL: fn() -> &'static core::panic::Location<'static> = core::panic::Location::caller;\n",
        "pub const TID: core::any::TypeId = core::any::TypeId::of::<u8>();\n",
        "pub const N:usize=core::mem::size_of_val(&1u8 as &dyn core::fmt::Debug);",
        "pub trait U:core::fmt::Debug+Unpin{}impl U for u8{}trait W{type P;}impl W for (){type P=&'static dyn U;}trait O{type X;}impl O for (){type X=core::pin::Pin<<() as W>::P>;}pub const M:usize={let p0=core::pin::Pin::new(&1u8);let p:<() as O>::X=p0;core::mem::size_of_val(&p)};",
        "#![feature(coerce_unsized,unsize)] trait H{type P:?Sized;}impl<T:?Sized> H for T{type P=*const T;}struct S<T:?Sized>(u8,u16,<T as H>::P);impl<T:?Sized+core::marker::Unsize<U>,U:?Sized> core::ops::CoerceUnsized<S<U>> for S<T>{}pub const N:usize={let p=S::<u8>(0,0,&1u8) as S<dyn core::fmt::Debug>;core::mem::size_of_val(&p)};",
        "const fn c(p:*const u8)->bool{p.is_null()} pub const B:bool=c(core::ptr::null());",
    ];
    let neg = [
        "fn h() -> u32 { 1 }\npub const F: fn() -> u32 = h;\n",
        "fn h()->u32{1} pub const N:usize={let f:fn()->u32=h;core::mem::size_of_val(&f)};",
        "fn h()->u32{1} struct W<T>(T);impl<T> W<T>{const K:fn()->u32=h;} pub fn g<T>()->usize{core::mem::size_of_val(&W::<T>::K)}",
        "trait F{type T;}impl F for (){type T=fn();}pub const fn k(p:*const ())->*const <() as F>::T{p as _}pub const C:*const <() as F>::T=k(core::ptr::null());",
        "fn h(x:u8)->u8{x} unsafe fn uh(x:u8)->u8{x} pub static TBL:[unsafe fn(u8)->u8;2]=[h,uh]; pub const UF:unsafe fn(u8)->u8=h as fn(u8)->u8; pub fn ok(x:u8)->u8{x}",
        "pub fn fmt_user(f: &mut core::fmt::Formatter<'_>, x: u32) -> core::fmt::Result { f.write_fmt(core::format_args!(\"v={x}\")) }\npub fn clean(x: u8) -> u8 { x.wrapping_add(1) }\n",
        "pub trait T{const K:u32;} pub const fn u_null(p:*const u8)->bool{p.is_null()}",
        "struct A;impl A{const fn m()->u32{1}}pub const X:u32=A::m();",
        "pub fn g()->impl Copy{if false{let _s:&[_]=&[g()];}0u8}pub const fn r()->impl Copy{0u8}pub const V:()={if false{let _s:&[_]=&[r()];}};",
        "pub const S: usize = core::mem::size_of::<fn()>();",
        "use core::fmt::Debug as D; pub const X: Option<&dyn D> = None;",
        "use core::marker::PhantomData as P; pub const SL: &[P<fn()>] = &[P];",
        "use core::fmt::Debug as D; pub const DL: &[Option<&dyn D>] = &[None];",
        "use core::marker::PhantomData as P; struct M<T>(P<fn()->T>); impl<T> M<T>{const fn new()->Self{M(P)}} pub const C:M<u8>=M::new();",
        "#[track_caller] pub const fn u_tc()->u32{core::panic::Location::caller().line()}",
        "#[track_caller]\nconst fn f() -> u32 { assert!(1 + 1 == 2); 1 }\npub const X: u32 = f();\n#[track_caller]\npub fn rt_tc() -> &'static u32 { &42 }\n",
        "const C:u32={assert!(1+1==2);Some(3u32).unwrap()};const S:usize=match core::str::from_utf8(b\"ab\"){Ok(s)=>s.len(),Err(_)=>panic!()};pub fn ok()->usize{C as usize+S}",
        "trait Tr{type Arr;}const fn sz()->usize{4}impl Tr for (){type Arr=[u8;sz()];}pub const A:usize={if false{let _=core::ptr::null::<()>() as *const <() as Tr>::Arr;}4};",
    ];
    for (exp, list) in [(true, &pos[..]), (false, &neg[..])] {
        for src in list {
            let (rep, rc) = x.scan(src, true, &["--crate-type=lib"], &[]);
            let rep = rep.unwrap();
            assert_eq!((rc, has(&rep.unit_level_blockers, CTFE_B)), (0, exp), "{src}");
            assert!(!exp || rep.transitive_admitted_loc == 0, "{src}");
        }
    }
    let fmt_src = "pub fn fmt_user(f: &mut core::fmt::Formatter<'_>, x: u32) -> core::fmt::Result {\n\
                       f.write_fmt(core::format_args!(\"v={x}\"))\n\
                   }\n\
                   pub fn clean(x: u8) -> u8 { x.wrapping_add(1) }\n";
    let fmt_rep = x.lib(fmt_src, &["-Cpanic=abort"]);
    assert!(!has(&fmt_rep.unit_level_blockers, CTFE_B), "{:?}", fmt_rep.unit_level_blockers);
    let fmt_clean = fmt_rep.functions.iter().find(|f| f.def_path.ends_with("clean")).unwrap();
    assert!(fmt_clean.transitive_admissible, "{fmt_clean:?}");
    let lib = &["--crate-type=lib"];
    let ms = x.scan("fn mf<T>(){const{panic!(\"m\");}} pub fn e(){mf::<u8>();}\n", true, lib, &[]);
    let mr = ms.0.unwrap();
    assert!(ms.1 != 0 && mr.post_write_compiler_error && mr.transitive_admitted_loc == 0);
    assert!(!has(&mr.unit_level_blockers, CTFE_B));
    let late = "fn a(){} trait K{const X:usize=7;} impl<F> K for F{} fn ck<F>(_:F)->usize{<F as K>::X}\npub fn late()->usize{ck(a)}\npub fn p(b:bool){if b{panic!(\"ok\");}}\n";
    let rp = x.scan(late, false, lib, &[]);
    assert!(rp.1 == 0 && !has(&rp.0.unwrap().unit_level_blockers, CTFE_B));

    let inc = "const fn f()->u32{core::panic::Location::caller().line()} pub const C:u32=f();";
    let t_blk = "crate_tainted_errors_and_mir_phase";
    let (fa, fb) = (
        format!("incremental={}", x.0.join("ia").display()),
        format!("-Cincremental={}", x.0.join("ib").display()),
    );
    let npf = &[("ANNEAL_CORPUS_SCAN_NO_PINNED_FLAGS", "1")];
    for fl in [&[lib[0], &fb][..], &[lib[0], "-Zthreads=2"][..]] {
        let r = x.scan(inc, false, fl, npf).0.unwrap();
        assert!(has(&r.unit_level_blockers, t_blk) && r.transitive_admitted_loc == 0);
    }
    for _ in 0..2 {
        let r = x.scan(inc, false, &[lib[0], "-C", &fa], &[]).0.unwrap();
        assert!(has(&r.unit_level_blockers, CTFE_B) && r.transitive_admitted_loc == 0);
    }
}

#[test]
fn ty_classifier_gates_types_generics_promoted_box_and_closures() {
    let src = r#"
use core::cell::Cell;
use core::cmp::Ordering;
use core::fmt::Debug;
use core::mem::MaybeUninit;
use core::ops::{Range, RangeFull, RangeInclusive};

pub struct Node { v: usize, next: Option<Box<Node>> }
#[repr(C, packed)] pub struct Packed(u8, u32);
pub struct WithDrop(u8);
impl Drop for WithDrop { fn drop(&mut self) {} }
pub struct WithCell(Cell<u8>);
pub struct WithRefCell(core::cell::RefCell<u8>);
pub struct WithPinned(core::marker::PhantomPinned);
pub struct WithRef<'a>(&'a u8);
pub struct WithMutRef<'a>(&'a mut u8);
pub struct WithRawPtr(*const u8, *mut u16);
pub struct GenRef<'a, T: ?Sized>(&'a T);
pub struct GenMutRef<'a, T: ?Sized>(&'a mut T);
pub struct GenRawPtr<T: ?Sized>(*mut T);
pub struct NestedRef<'a>(&'a &'a u8);
pub struct RawPtrPtr(*const *const u8);
pub struct RefVec<'a>(&'a u8, Vec<u8>);
pub struct MixedStruct<'a>(&'a u8, *const u8);
pub struct MutA(Box<MutB>);
pub struct MutB(Box<MutA>);
#[repr(u8)] #[derive(Copy, Clone)] pub enum Tag { A = 0, B = 1 }
#[repr(u8, align(16))] pub enum Over { A = 0, B = 1 }
#[repr(align(16))] pub enum OverZst { Only }
#[repr(align(16))] #[derive(Copy, Clone)] pub struct Align16Zst;
#[derive(Copy, Clone)] pub enum Zero {}
#[derive(Copy, Clone)] pub enum OverZero { A(Align16Zst, Zero) }
pub enum UninhabPay { A(Zero) }
pub enum MultiUninhab { A(u8), B(Zero), C(u16) }
pub enum DropZero {}
impl Drop for DropZero { fn drop(&mut self) {} }

pub fn ok_lt<'a>(x: &'a u8, t: Tag) -> (&'a u8, Option<bool>, Range<usize>, Ordering, Tag) {
    let r = *x; let y = &r; let yy = &y; let _v = **yy;
    let t2 = match t { Tag::A => Tag::B, Tag::B => Tag::A };
    (x, Some(true), 0..1, Ordering::Equal, t2)
}
pub fn ok_box_deref(b: Box<u32>) -> u32 { let r = &*b; *r }
pub fn ok_slice_str_len(s: &[u8], _t: &str, u: &mut [u32]) -> usize {
    s.len() + if matches!(u, []) { 0 } else { 1 }
}
pub fn ok_rec_node(n: &Node) -> usize { n.v }
pub fn ok_vec_opt_ref(v: Vec<u8>, o: Option<&u8>) -> usize {
    if let Some(r) = o { v.len() + (*r as usize) } else { v.len() }
}
pub fn bad_vec_ptr(v: Vec<u8>, p: *const u8) -> (usize, *const u8) { (v.len(), p) }
pub struct D14(f64);
macro_rules! nest { ($a:ident, $b:ident) => { pub struct $a($b); }; }
nest!(D13, D14); nest!(D12, D13); nest!(D11, D12); nest!(D10, D11); nest!(D9, D10); nest!(D8, D9);
nest!(D7, D8); nest!(D6, D7); nest!(D5, D6); nest!(D4, D5); nest!(D3, D4); nest!(D2, D3); nest!(D1, D2);
pub fn deep_float_struct_ref(x: &D1) -> &D1 { x }
type B2<T> = Box<Box<T>>; type B4<T> = B2<B2<T>>;
pub fn bad_deep_box_ptr(x: B4<B4<Box<*const u8>>>) -> usize { core::mem::size_of_val(&x) }

pub fn ok_float_copy(x: f64) -> f64 { x }
pub fn ok_float_tuple_ref(p: &(f32, u32)) -> u32 { p.1 }
pub fn ok_float_slice_len(s: &[f32]) -> bool { s.is_empty() }
pub fn ok_mu_u8(x: MaybeUninit<u8>) -> MaybeUninit<u8> { x }
pub fn ok_mu_arr_nz(x: MaybeUninit<[core::num::NonZero<u16>; 2]>) -> MaybeUninit<[core::num::NonZero<u16>; 2]> { x }
pub fn ok_mu_ref_arg(x: &MaybeUninit<u32>) -> &MaybeUninit<u32> { x }
pub fn bad_union(x: MaybeUninit<&'static u8>) -> MaybeUninit<&'static u8> { x }
pub fn bad_mu_raw(x: MaybeUninit<*const u8>) -> MaybeUninit<*const u8> { x }
pub fn bad_mu_cell(x: MaybeUninit<Cell<u8>>) -> MaybeUninit<Cell<u8>> { x }
pub fn bad_mu_tuple(x: MaybeUninit<(u8, u16)>) -> MaybeUninit<(u8, u16)> { x }
pub fn bad_mu_opt(x: MaybeUninit<Option<u8>>) -> MaybeUninit<Option<u8>> { x }
pub fn bad_mu_vec(x: MaybeUninit<Vec<u8>>) -> MaybeUninit<Vec<u8>> { x }
pub fn ok_over_enum(e: Over) -> Over { e }
pub fn ok_over_zst_enum(e: OverZst) -> OverZst { e }
pub fn ok_over_zero_enum(e: OverZero) -> ! { match e { OverZero::A(_, z) => match z {} } }
pub fn ok_uninhab_payload_enum(e: UninhabPay) -> u8 { match e { UninhabPay::A(z) => match z {} } }
pub fn ok_multi_uninhab_enum(e: MultiUninhab) -> u16 { match e { MultiUninhab::A(x) => x as u16, MultiUninhab::B(z) => match z {}, MultiUninhab::C(y) => y } }
pub fn ok_uninhab_result(r: Result<Zero, Zero>) -> u8 { match r { Ok(z) | Err(z) => match z {} } }
pub fn ok_zero_enum(e: Zero) -> ! { match e {} }
pub fn ok_zero_slice_empty(s: &[Zero]) -> bool { s.is_empty() }
pub fn bad_drop_zero_enum(e: DropZero) -> ! { match e {} }
pub fn bad_uninhabited_tuple_arr(x: (Zero, [u8; 2])) -> (Zero, [u8; 2]) { x }
pub fn bad_uninhabited_tuple_enum(x: (Zero, Tag)) -> (Zero, Tag) { x }
pub fn bad_uninhabited_tuple_box(x: (Zero, Box<u8>)) -> (Zero, Box<u8>) { x }
pub fn bad_opt_opt(x: Option<Option<u8>>) -> Option<Option<u8>> { x }
pub fn bad_opt_ref_ref<'a>(x: Option<&'a &'a u8>) -> Option<&'a &'a u8> { x }
pub fn ok_mut_str(s: &mut str) -> usize { s.as_bytes().len() }
pub fn ok_raw_str(p: *const str) -> *const str { p }
pub fn ok_raw_str_casts(p: *mut [u8]) -> (*mut str, *mut [u8], *const u8) {
    let s = p as *mut str;
    (s, s as *mut [u8], s as *const u8)
}
pub fn bad_raw_str_const_to_mut(p: *const str) -> *mut str { p as *mut str }
pub fn ok_u32_range(r: Range<u32>) -> Range<u32> { r }
pub fn ok_full_range(r: RangeFull) -> RangeFull { r }
pub fn ok_inc_range(r: RangeInclusive<usize>) -> RangeInclusive<usize> { r }
pub fn ok_to_inc_range(r: core::ops::RangeToInclusive<u32>) -> core::ops::RangeToInclusive<u32> { r }
pub fn bad_range_ref_idx<'a>(r: Range<&'a u32>) -> Range<&'a u32> { r }
pub fn ok_packed(p: Packed) -> Packed { p } pub fn bad_drop(d: WithDrop) -> WithDrop { d }
pub fn ok_cell(c: WithCell) -> WithCell { c }
pub fn bad_refcell(c: WithRefCell) -> WithRefCell { c }
pub fn bad_pinned(p: WithPinned) -> WithPinned { p }
pub fn ok_ref_field<'a>(r: WithRef<'a>) -> WithRef<'a> { r }
pub fn ok_mut_ref_field<'a>(r: WithMutRef<'a>) -> WithMutRef<'a> { r }
pub fn ok_raw_ptr_field(p: WithRawPtr) -> WithRawPtr { p }
pub fn ok_generic_ref_struct<'a>(r: GenRef<'a, u8>) -> u8 { *r.0 }
pub fn ok_generic_mut_ref_struct<'a>(r: GenMutRef<'a, u8>) -> u8 { *r.0 = 1; *r.0 }
pub fn ok_generic_raw_ptr_struct(p: GenRawPtr<str>) -> GenRawPtr<str> { p }
pub fn ok_arr_ref_struct<'a>(a: [WithRef<'a>; 2]) -> u8 { *a[0].0 }
pub fn bad_nested_ref_field<'a>(r: NestedRef<'a>) -> u8 { **r.0 }
pub fn bad_raw_ptr_ptr_field(p: RawPtrPtr) -> RawPtrPtr { p }
pub fn bad_ref_vec_struct<'a>(r: RefVec<'a>) -> u8 { *r.0 }
pub fn ok_mixed_struct<'a>(m: MixedStruct<'a>) -> u8 { *m.0 }
pub fn ok_ref_struct_plus_raw_ptr<'a>(r: WithRef<'a>, p: *const u8) -> (*const u8, u8) { (p, *r.0) }
pub fn ok_raw_struct_plus_ref<'a>(p: WithRawPtr, r: &'a u8) -> (*const u8, u8) { (p.0, *r) }
pub fn bad_ref_to_ref_struct<'a>(r: &'a WithRef<'a>) -> u8 { *r.0 }
pub fn bad_mut_rec(a: MutA) -> MutA { a } pub fn ok_mixed(r: &u8, p: *const u8) -> (*const u8, u8) { (p, *r) }
pub fn bad_box_ptr(b: Box<u8>, p: *const u8) -> (u8, *const u8) { (*b, p) }
pub fn bad_ref_vec_ptr(v: &Vec<u8>, p: *const u8) -> (usize, *const u8) { (v.len(), p) }
pub fn bad_nested_ref<'a>(x: &'a mut &'a u8) -> u8 { **x } pub fn bad_sig_nested_ref<'a>(y: &'a &'a u8) -> u8 { **y }
pub fn bad_ret_nested_ref() -> &'static &'static u8 { const R: &u8 = &1; &R }
pub fn bad_sig_tuple_nested_ref<'a>(t: (u8, &'a &'a u8)) -> u8 { **t.1 }
pub fn bad_arr_ref<'a>(x: [&'a u8; 1]) -> &'a u8 { x[0] } pub fn bad_raw_box(p: *const Box<u8>) -> *const Box<u8> { p }
pub fn bad_box_box_deref(b: Box<Box<u8>>) -> u8 { **b } pub fn bad_box_vec_deref(b: Box<Vec<u8>>) -> usize { b.len() }
pub struct Pair(u8, u8);
pub fn bad_slice_pair_pat(s: &mut [Pair]) -> bool { matches!(s, []) }
pub fn bad_slice_arr_pat(s: &mut [[u8; 4]]) -> bool { matches!(s, []) }
pub fn bad_slice_box_pat(s: &mut [Box<u8>]) -> bool { matches!(s, []) }
pub struct Huge([u8; 1 << 60], [u8; 1 << 60]); pub fn bad_huge_struct(x: &Huge) -> &Huge { x }
pub fn bad_ref_raw_float(x: &*const f64) -> &*const f64 { x }
pub fn bad_ref_raw_dyn(x: &*const dyn Debug) -> &*const dyn Debug { x }
pub fn bad_generic<T>(x: T) -> T { x } pub fn bad_lt_bound<'a: 'b, 'b>(x: &'a u8) -> &'b u8 { x }
pub struct NonCopy(pub u8);
pub fn ok_closure_fn(x: u8) -> u8 { let f = |y: u8| y.wrapping_add(1); f(x) }
pub fn ok_closure_fnmut(x: u8, mut y: u8) -> u8 { let mut f = move |a: u8| { y = y.wrapping_add(a); y }; f(x) }
pub fn ok_closure_fnonce_borrow(x: u8, y: u8) -> u8 { let n = NonCopy(x); let f = || { let m = n; m.0.wrapping_add(y) }; f() }
pub fn bad_closure(v: Vec<u8>) -> usize { let f = move || v.len(); f() }
pub fn bad_closure_borrow_fn(x: u8, y: u8) -> u8 { let f = |a: u8| a.wrapping_add(y); f(x) }
pub fn bad_closure_ret(y: u8) -> impl Fn(u8) -> u8 { move |x| x.wrapping_add(y) }
pub fn bad_closure_nested(y: u8) -> u8 { let a = move || y; let b = move || a(); b() }
pub fn bad_dyn(d: &dyn Debug) -> &dyn Debug { d }
pub async fn bad_async() -> u32 { 1 }
#[repr(u8)] pub enum DropEnum { A = 0, B = 1 }
impl Drop for DropEnum { fn drop(&mut self) {} }
pub struct WrapDropEnum(DropEnum);
pub fn bad_drop_enum(e: DropEnum) -> DropEnum { e }
pub fn bad_wrap_drop_enum(w: WrapDropEnum) -> WrapDropEnum { w }
pub fn bad_eq_str(s: &str, t: &str) -> bool { s == t }
pub fn ok_nested_slice_local(s: &[u8]) -> usize { let r: &&[u8] = &s; (*r).len() }
pub fn ok_nested_str_local(s: &str) -> usize { let r: &&str = &s; (*r).as_bytes().len() }
pub fn ok_nested_mut_slice_local(s: &mut [u8]) -> usize { let r: &&mut [u8] = &s; (*r).len() }
pub fn ok_nested_mut_str_local(s: &mut str) -> usize { let r: &&mut str = &s; (*r).as_bytes().len() }
pub fn bad_mut_nested_mut_str_local(mut s: &mut str) -> usize { let r: &mut &mut str = &mut s; (*r).len() }
pub fn bad_mut_nested_slice_local(mut s: &[u8]) -> usize { let r: &mut &[u8] = &mut s; (*r).len() }
pub fn ok_prim_tuple_ref(p: &(u32, u8)) -> u32 { p.0 }
pub fn ok_prim_tuple_array(a: [(u8, u16); 2]) -> u16 { a[0].1 }
pub fn bad_uninhabited_prim_tuple(x: (u8, Zero)) -> u8 { x.0 }
pub fn bad_ref_ref_str<'a>(s: &'a &'a str) -> usize { s.len() }
pub fn bad_ref_ref_mut_str<'a>(s: &'a &'a mut str) -> usize { s.len() }
pub fn bad_ref_ref_slice<'a>(s: &'a &'a [u8]) -> usize { s.len() }
pub fn bad_ref_ref_float_slice<'a>(s: &'a &'a [f64]) -> usize { s.len() }
pub fn ok_float_neg(x: f32) -> f32 { -x }
pub fn bad_float_add(x: f32) -> f32 { x + x }
pub fn bad_ref_ref_raw_dyn_slice<'a>(s: &'a &'a [*const dyn Debug]) -> usize { s.len() }
"#;
    let x = Ctx::new("ty");
    let (rep, rc) = x.scan(src, true, &["--crate-type=lib", "-Cpanic=abort"], &[]);
    assert_eq!(rc, 0);
    let rep = rep.unwrap();
    let blk_of = |name: &str| {
        &rep.functions
            .iter()
            .find(|f| f.def_path == name || f.def_path.ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing fn {name}"))
            .direct_blockers
    };
    for ok in [
        "ok_lt",
        "ok_box_deref",
        "ok_slice_str_len",
        "ok_rec_node",
        "ok_vec_opt_ref",
        "ok_zero_enum",
        "ok_over_enum",
        "ok_over_zst_enum",
        "ok_over_zero_enum",
        "ok_uninhab_payload_enum",
        "ok_multi_uninhab_enum",
        "ok_uninhab_result",
        "ok_zero_slice_empty",
        "ok_mut_str",
        "ok_raw_str",
        "ok_raw_str_casts",
        "ok_u32_range",
        "ok_full_range",
        "ok_inc_range",
        "ok_to_inc_range",
        "ok_nested_slice_local",
        "ok_nested_str_local",
        "ok_nested_mut_slice_local",
        "ok_nested_mut_str_local",
        "ok_prim_tuple_ref",
        "ok_prim_tuple_array",
        "ok_float_copy",
        "deep_float_struct_ref",
        "ok_float_tuple_ref",
        "ok_float_slice_len",
        "ok_ref_field",
        "ok_mut_ref_field",
        "ok_raw_ptr_field",
        "ok_generic_ref_struct",
        "ok_generic_mut_ref_struct",
        "ok_generic_raw_ptr_struct",
        "ok_arr_ref_struct",
        "ok_packed",
        "ok_mixed",
        "ok_mixed_struct",
        "ok_ref_struct_plus_raw_ptr",
        "ok_raw_struct_plus_ref",
        "ok_closure_fn",
        "ok_closure_fnmut",
        "ok_closure_fnonce_borrow",
        "ok_float_neg",
        "ok_cell",
        "ok_mu_u8",
        "ok_mu_arr_nz",
        "ok_mu_ref_arg",
        "bad_opt_opt",
        "bad_slice_pair_pat",
        "bad_slice_arr_pat",
        "bad_drop",
        "bad_drop_enum",
        "bad_wrap_drop_enum",
    ] {
        assert!(blk_of(ok).is_empty(), "{ok}: {:?}", blk_of(ok));
    }
    for (b, ns) in [
        ("ty_floats", &["bad_float_add"][..]),
        (
            "ty_union",
            &["bad_union", "bad_mu_raw", "bad_mu_cell", "bad_mu_tuple", "bad_mu_opt", "bad_mu_vec"],
        ),
        ("ty_enum_with_payload_or_uninhabited_or_overaligned", &["bad_drop_zero_enum"]),
        (
            "ty_struct_packed_simd_unsafecell_ref_fields_drop",
            &[
                "bad_refcell",
                "bad_pinned",
                "bad_nested_ref_field",
                "bad_raw_ptr_ptr_field",
                "bad_ref_vec_struct",
                "bad_mut_rec",
                "bad_huge_struct",
                "bad_uninhabited_tuple_arr",
                "bad_uninhabited_tuple_enum",
                "bad_uninhabited_tuple_box",
                "bad_uninhabited_prim_tuple",
                "bad_range_ref_idx",
            ],
        ),
        (
            "tb_mixed_heap_handle_raw_ptr",
            &[
                "bad_vec_ptr",
                "bad_box_ptr",
                "bad_ref_vec_ptr",
                "bad_deep_box_ptr",
                "bad_raw_box",
                "bad_box_box_deref",
                "bad_box_vec_deref",
                "bad_slice_box_pat",
            ],
        ),
        (
            "ty_nested_ref_or_ref_in_pointee",
            &[
                "bad_opt_ref_ref",
                "bad_ref_to_ref_struct",
                "bad_nested_ref",
                "bad_sig_nested_ref",
                "bad_ret_nested_ref",
                "bad_sig_tuple_nested_ref",
                "bad_arr_ref",
                "bad_mut_nested_mut_str_local",
                "bad_mut_nested_slice_local",
                "bad_ref_ref_str",
                "bad_ref_ref_mut_str",
                "bad_ref_ref_slice",
                "bad_ref_ref_float_slice",
                "bad_ref_ref_raw_dyn_slice",
            ],
        ),
        ("ty_ptr_to_ptr", &["bad_ref_raw_float", "bad_ref_raw_dyn", "bad_ref_ref_raw_dyn_slice"]),
        ("ty_param_const_generic", &["bad_generic", "bad_lt_bound"]),
        (
            "ty_closure_or_fnptr",
            &["bad_closure", "bad_closure_borrow_fn", "bad_closure_ret", "bad_closure_nested"],
        ),
        ("ty_dyn_trait_object", &["bad_dyn", "bad_ref_raw_dyn", "bad_ref_ref_raw_dyn_slice"]),
        ("trait_objects_and_vtables", &["bad_dyn", "bad_ref_raw_dyn", "bad_ref_ref_raw_dyn_slice"]),
        ("cast_transmute_and_box_as_raw_ptr", &["bad_raw_str_const_to_mut"]),
    ] {
        for n in ns {
            assert!(has(blk_of(n), b), "{n} missing {b}: {:?}", blk_of(n));
        }
    }
    assert!(
        rep.functions.iter().all(|f| !has(&f.direct_blockers, "ty_nested_refs_ptrs_mixed_body")),
        "composite parent ty_nested_refs_ptrs_mixed_body must never be emitted directly"
    );
    assert!(
        !has(blk_of("bad_eq_str"), "ty_nested_ref_or_ref_in_pointee"),
        "bad_eq_str should admit intra-body &&str: {:?}",
        blk_of("bad_eq_str")
    );
    assert!(
        has(blk_of("bad_eq_str"), "term_call_external_crate"),
        "bad_eq_str should still block on PartialEq<&str>: {:?}",
        blk_of("bad_eq_str")
    );
    for n in [
        "bad_eq_str",
        "bad_raw_str_const_to_mut",
        "bad_ref_ref_str",
        "bad_ref_ref_slice",
        "bad_ref_ref_float_slice",
        "bad_ref_ref_raw_dyn_slice",
    ] {
        assert!(
            !has(blk_of(n), "ty_mut_str_bare_str_nonusize_range"),
            "{n} unexpectedly had B_STR: {:?}",
            blk_of(n)
        );
    }
    let fm = "pub fn f(u: &mut [u32], i: usize, v: Vec<u8>) -> usize { u[i] = 1; v.len() }\n\
              pub fn g(b: Box<u32>, s: &u8) -> u32 { let r = &*b; let _ = *s; *r } pub fn h(b: Box<u32>) { let _ = *b; }\n";
    for fn_r in &x.lib(fm, &[]).functions {
        assert!(!has(&fn_r.direct_blockers, "tb_mixed_heap_handle_raw_ptr"), "{fn_r:?}");
        assert!(!has(&fn_r.direct_blockers, "ty_nested_refs_ptrs_mixed_body"), "{fn_r:?}");
    }
    for (p, b, no) in [
        ("bad_closure::{closure#0}", "ty_closure_or_fnptr", "ty_param_const_generic"),
        ("bad_async::{closure#0}", "std_async_futures_pin_waker", "ty_closure_or_fnptr"),
    ] {
        let f = rep.functions.iter().find(|f| f.def_path.contains(p)).unwrap();
        assert!(
            has(&f.direct_blockers, b)
                && !has(&f.direct_blockers, no)
                && !has(&f.direct_blockers, "ty_param_const_generic")
        );
    }
    assert!(rep.functions.iter().all(|f| !has(&f.direct_blockers, "term_assert_v1_msgs")));
}

#[test]
fn mir_walker_gates_stmts_rvalues_casts_consts_drops_and_unwinds() {
    let x = Ctx::new("walk");
    let src = r#"
use core::mem::{ManuallyDrop, transmute};
pub struct Pair { pub a: u8, pub b: u16 } pub struct Node { pub v: usize, pub next: Option<Box<Node>> }
pub struct WithDrop(pub u8); impl Drop for WithDrop { fn drop(&mut self) {} } pub struct WrapDrop(pub WithDrop);
pub struct WrapMd(pub Box<u8>, pub ManuallyDrop<Box<u8>>); pub struct WrapBox(pub Box<u8>);
pub struct WrapMdCopy(pub Box<u8>, pub ManuallyDrop<u32>);
pub fn ok_md_ops(x: u32) -> u32 { let mut m = ManuallyDrop::new(x); let r: &u32 = &*m; let v = *r; *m = v.wrapping_add(1); ManuallyDrop::into_inner(m) }
pub fn ok_md_box_drop(_m: ManuallyDrop<Box<u8>>) {}
pub fn ok_md_live_copy(_w: WrapMdCopy) {}
#[repr(u8)] #[derive(Copy, Clone)] pub enum Tag { A = 0, B = 1 } pub enum DropPay { A(WithDrop) }
#[repr(u8)] pub enum DropEnum { A = 0 } impl Drop for DropEnum { fn drop(&mut self) {} }
pub union U { pub a: u8, pub b: u16 } #[repr(packed)] pub union PackedU { pub a: u8, pub b: u16 } pub struct WrapUnsize<T: ?Sized>(pub T);
pub trait TrLt<'a> { fn ok_lt_const(&self) -> u8; } impl<'a> TrLt<'a> for u8 { fn ok_lt_const(&self) -> u8 { const { 1u8 } } }
pub fn bad_slice_ci(s: &[u8]) -> u8 { match s { [a, ..] => *a, [] => 0 } } pub fn ok_move_struct(w: WrapBox) -> Box<u8> { w.0 }
pub fn ok_move_tup_nested(t: ((Box<u8>, u8), u8)) -> Box<u8> { t.0.0 }
pub fn bad_move_tup_nested(t: ((Box<u8>, &u8), u8)) -> Box<u8> { t.0.0 }
pub fn bad_tup_opt_bool_vec(t: (Option<bool>, Vec<u8>)) -> (bool, Vec<u8>) { let v = t.1; let b = match t.0 { Some(b) => b, None => false }; (b, v) }
pub fn bad_tup_opt_unit_vec(t: (Option<()>, Vec<u8>)) -> (Option<()>, Vec<u8>) { let v = t.1; let u = match t.0 { Some(x) => Some(x), None => None }; (u, v) }
pub fn bad_tup_opt_veczst_vec(t: (Option<Vec<()>>, Vec<u8>)) -> (Option<Vec<()>>, Vec<u8>) { let v = t.1; let z = match t.0 { Some(x) => Some(x), None => None }; (z, v) }
pub fn bad_tup_opt_bool_drop(mut t: (Option<bool>, Box<u8>)) -> bool { t.1 = Box::new(1); match t.0 { Some(b) => b, None => false } }
pub fn ok_tup_opt_u32_vec(t: (Option<u32>, Vec<u8>)) -> (u32, Vec<u8>) { let v = t.1; let x = match t.0 { Some(x) => x, None => 0 }; (x, v) }
pub fn bad_opt_mem_bool(o: &Option<bool>) -> bool { if let Some(b) = o { *b } else { false } }
pub fn bad_opt_copy_prom(o: Option<bool>) -> bool { let _r = &o; if let Some(b) = o { b } else { false } }
pub fn bad_opt_move_prom(o: Option<Box<u8>>) -> Option<Box<u8>> { { let _r = &o; } if let Some(b) = o { Some(b) } else { None } }
pub static ST: u8 = 7; pub const INDIR_SL: &[u16] = unsafe { core::slice::from_raw_parts(core::ptr::NonNull::dangling().as_ptr(), 0) };
pub fn ok_walk(mut o: Option<u8>, br: &mut Box<u8>, r: &mut [u8; 2], mut a: [u8; 2]) -> usize {
    *br = Box::new(9); let _wb = WrapBox(Box::new(1)); let _p = Pair { a: 1, b: 2 };
    let _sl: &[u8] = r; let [_, _y] = a; a[0] = 3; if let Some(v) = o.take() { v as usize } else { 0 }
}
pub unsafe fn ok_ptr_ops(p: *const u8, addr: usize) -> (u8, *const u16, *const u8, usize) {
    let v = unsafe { *p }; let r = &raw const addr; let _ = r; (v, p as *const u16, addr as *const u8, p as usize)
}
pub fn ok_drop_impl(_w: WrapDrop) {} pub fn ok_drop_enum(_e: DropEnum) {} pub fn ok_md_drop(_m: WrapMd) {}
pub fn ok_mem_drop_user(w: WithDrop) { core::mem::drop(w); }
pub fn bad_box_drop(_b: Box<WithDrop>) {} pub fn bad_vec_md_drop(_v: Vec<ManuallyDrop<Box<u8>>>) {}
pub fn bad_rec_drop(_n: Option<Box<Node>>) {} pub fn bad_proj_drop(mut t: (Box<u8>, u8)) { t.0 = Box::new(2); }
pub fn bad_drop_pay(_b: Box<DropPay>) {} pub fn bad_drop_range(_r: Box<core::ops::Range<WithDrop>>) {} pub fn bad_drop_zarr(_a: Box<[ManuallyDrop<Box<u8>>; 0]>) {}
pub trait Lending<'a> { type Item; }
pub fn bad_drop_lending<'a>(x: <u8 as Lending<'a>>::Item) -> bool where u8: Lending<'a> { { let _y = x; } (1.0_f64 + 2.0_f64) < 4.0_f64 }
pub fn ok_float_cmp(a: f64, b: f64) -> bool { a < b } pub fn bad_float_lit(x: f64) -> f64 { x + 1.0 }
pub fn ok_float_const_cmp() -> bool { 1.0_f64 < 2.0_f64 } pub fn bad_float_const_add() -> f64 { 1.0_f64 + 2.0_f64 }
pub fn bad_float_cast(x: u32) -> f32 { x as f32 }
pub unsafe fn bad_ptr_upgrade(p: *const u8) -> *mut u8 { p as *mut u8 } pub unsafe fn ok_isize_ptr(x: isize) -> *const u8 { x as *const u8 }
pub unsafe fn ok_expose(p: *const u8) -> usize { p as usize } pub unsafe fn bad_transmute(p: *const u8) -> usize { unsafe { transmute(p) } }
pub fn bad_ptr_eq(p: *const u8, q: *const u8) -> bool { p == q } pub fn ok_subslice(s: &[u8]) -> usize { match s { [_, m @ .., _] => m.len(), _ => 0 } }
pub fn ok_place_mention(r: &u8) { let _ = *r; } pub fn bad_place_mention_slice(s: &[u8]) { match *s { _ => () } }
pub fn helper() {} pub fn bad_fn_cast() -> *const () { helper as *const () }
pub fn bad_unsize_wrap(w: &WrapUnsize<[u8; 2]>) -> &WrapUnsize<[u8]> { w } pub fn ok_enum_agg(b: bool) -> Tag { if b { Tag::A } else { Tag::B } }
pub fn ok_clo_agg(x: u8) -> u8 { let _c = move || x; x }
pub fn bad_clo_agg(v: Vec<u8>) -> usize { let _c = move || v; 0 }
pub unsafe fn ok_ptr_rw_copy_swap(s: *const u8, d: *mut u8, o: *mut u8) -> u8 { unsafe { let v = core::ptr::read(s); core::ptr::write(d, v); core::ptr::copy(s, d, 1); core::ptr::swap(d, o); v } }
pub unsafe fn bad_ptr_read_volatile(p: *const u8) -> u8 { unsafe { core::ptr::read_volatile(p) } }
pub unsafe fn ok_union_acc(u: &U) -> u8 { unsafe { u.a } } pub unsafe fn bad_union_acc(u: &PackedU) -> u8 { unsafe { u.a } } pub fn bad_static_const() -> &'static u8 { &ST }
pub fn bad_indirect_ref() -> &'static [u16] { INDIR_SL } pub fn bad_tuple_const() -> &'static (u8, u8) { &(1u8, 2u8) }
pub unsafe fn bad_asm() { unsafe { core::arch::asm!("") } } #[unsafe(naked)] pub unsafe extern "C" fn bad_naked() { core::arch::naked_asm!("ret") }
"#;
    let rep = x.lib(src, &["-Cpanic=abort"]);
    let get = |n: &str| rep.functions.iter().find(|f| f.def_path.ends_with(n)).unwrap();
    let ok = |n| assert!(get(n).direct_blockers.is_empty(), "{n}: {:?}", get(n).direct_blockers);
    [
        "ok_walk",
        "ok_ptr_ops",
        "ok_lt_const",
        "ok_move_struct",
        "ok_move_tup_nested",
        "ok_tup_opt_u32_vec",
        "ok_enum_agg",
        "ok_union_acc",
        "ok_place_mention",
        "ok_ptr_rw_copy_swap",
        "ok_md_ops",
        "ok_md_box_drop",
        "ok_md_live_copy",
        "ok_isize_ptr",
        "ok_expose",
        "ok_subslice",
        "ok_clo_agg",
        "ok_float_cmp",
        "ok_float_const_cmp",
        "ok_drop_impl",
        "ok_drop_enum",
        "ok_md_drop",
        "ok_mem_drop_user",
    ]
    .into_iter()
    .for_each(ok);
    assert!(
        get("ok_ptr_rw_copy_swap")
            .unsafe_ops
            .iter()
            .any(|o| o.construct_id == "term_call_core_scalar_cmp_mem_option"),
        "{:?}",
        get("ok_ptr_rw_copy_swap").unsafe_ops
    );
    assert!(
        !get("bad_ptr_read_volatile").transitive_admissible
            && has(&get("bad_ptr_read_volatile").direct_blockers, "core_ptr_ops_unmodeled")
    );
    let ops = &get("ok_ptr_ops").unsafe_ops;
    let exp = "ty_raw_ptr_single_level rvalue_raw_ptr_address_of_and_fake_meta cast_ptr_to_ptr cast_pointer_with_exposed_provenance cast_pointer_expose_provenance";
    assert!(exp.split_whitespace().all(|c| ops.iter().any(|o| o.construct_id == c)), "{ops:?}");
    let db = "term_drop_user_impl_manually_drop_async";
    let cb = "operand_const_static_fn_vtable_typeid_prov";
    let pb = "proj_subslice_opaquecast_subtype_unwrap_binder";
    for (b, ns) in [
        (db, "bad_box_drop bad_vec_md_drop bad_rec_drop"),
        (db, "bad_proj_drop bad_drop_pay bad_drop_range bad_drop_zarr bad_drop_lending"),
        ("ty_floats", "bad_float_lit bad_float_const_add"),
        (cb, "bad_static_const bad_tuple_const bad_indirect_ref"),
        ("cast_transmute_and_box_as_raw_ptr", "bad_ptr_upgrade bad_transmute"),
        ("cast_fnptr_and_coercions", "bad_fn_cast bad_unsize_wrap"),
        ("cast_float_numeric", "bad_float_cast"),
        (
            pb,
            "bad_slice_ci bad_move_tup_nested bad_tup_opt_bool_vec bad_tup_opt_unit_vec bad_tup_opt_veczst_vec bad_tup_opt_bool_drop bad_opt_mem_bool bad_opt_copy_prom bad_opt_move_prom bad_place_mention_slice",
        ),
        ("rvalue_aggregate_closure_coroutine_rawptr_union_enum", "bad_clo_agg"),
        ("ty_union", "bad_union_acc"),
        ("term_inline_asm", "bad_asm"),
        ("core_ptr_ops_unmodeled", "bad_ptr_eq"),
        ("crate_gate_codegen_attrs", "bad_naked"),
    ] {
        assert!(ns.split_whitespace().all(|n| has(&get(n).direct_blockers, b)), "{b}");
    }
    assert!(!has(&get("ok_float_cmp").direct_blockers, "core_ptr_ops_unmodeled"));
    assert!(!has(&get("bad_float_lit").direct_blockers, cb));
    assert!(!has(&get("ok_float_const_cmp").direct_blockers, cb));
    assert!(!has(&get("bad_float_const_add").direct_blockers, cb));
    assert!(!has(&get("bad_drop_lending").direct_blockers, "crate_tainted_errors_and_mir_phase"));
    assert!(has(&get("bad_drop_lending").direct_blockers, "ty_floats"));
    // Under `-Cpanic=unwind` (default), Rust-ABI cleanup blocks and local user
    // `Drop` impls are admitted (`T2-20c`), while non-Rust ABI (`extern "C"`)
    // functions with cleanup blocks stay blocked on
    // `term_unwind_and_cleanup_blocks`.
    let uw = x.lib(
        "pub fn ok_unwind(b: Box<u8>) -> u8 { *b }\n\
         pub extern \"C\" fn bad_c_unwind(b: Box<u8>) -> u8 { *b }\n",
        &[],
    );
    let ok_uw = uw.functions.iter().find(|f| f.def_path.ends_with("ok_unwind")).unwrap();
    assert!(
        !has(&ok_uw.direct_blockers, "term_unwind_and_cleanup_blocks"),
        "{:?}",
        ok_uw.direct_blockers
    );
    let bad_c_uw = uw.functions.iter().find(|f| f.def_path.ends_with("bad_c_unwind")).unwrap();
    assert!(
        has(&bad_c_uw.direct_blockers, "term_unwind_and_cleanup_blocks"),
        "{:?}",
        bad_c_uw.direct_blockers
    );
    let uw_drop = x.lib(
        "pub struct G(u8); impl Drop for G { fn drop(&mut self) {} } pub fn ok_drop_uw(_g: G) {}\n",
        &[],
    );
    let uw_drop_fn = uw_drop.functions.iter().find(|f| f.def_path.ends_with("ok_drop_uw")).unwrap();
    assert!(!has(&uw_drop_fn.direct_blockers, db), "{:?}", uw_drop_fn.direct_blockers);
    let intr = "#![feature(core_intrinsics)]\n\
        pub unsafe fn off(p: *const u8) -> *const u8 { unsafe { core::intrinsics::offset(p, 1isize) } }\n\
        pub unsafe fn off_u(p: *const u8) -> *const u8 { unsafe { core::intrinsics::offset(p, 1usize) } }\n\
        pub unsafe fn shl_u(x: u32) -> u32 { unsafe { core::intrinsics::unchecked_shl(x, 1u32) } }\n\
        pub unsafe fn shr_u(x: u32) -> u32 { unsafe { core::intrinsics::unchecked_shr(x, 1u8) } }\n\
        pub fn rt_ub() -> bool { core::intrinsics::ub_checks() }\n\
        pub fn rt_ovf() -> bool { core::intrinsics::overflow_checks() }\n\
        pub fn slice_cast_ok(p: *const [u8]) -> *const [u16] { p as *const [u16] }\n\
        pub fn slice_cast_thin_ok(p: *const [u16]) -> *const u8 { p as *const u8 }\n\
        pub fn slice_cast_mut_bad(p: *const [u8]) -> *mut [u16] { p as *mut [u16] }\n\
        pub unsafe fn asm_u(b: bool) { unsafe { core::intrinsics::assume(b) } }\n\
        pub unsafe fn cno_u(src: *const u32, dst: *mut u32, n: usize) {\n\
            unsafe { core::intrinsics::copy_nonoverlapping(src, dst, n) }\n\
        }\n";
    let ir = x.lib(intr, &[]);
    let f = |n: &str| ir.functions.iter().find(|f| f.def_path.ends_with(n)).unwrap();
    assert!(f("off").unsafe_ops.iter().any(|o| o.construct_id == "binop_offset"));
    assert!(f("off_u").unsafe_ops.iter().any(|o| o.construct_id == "binop_offset"));
    assert!(f("asm_u").unsafe_ops.iter().any(|o| o.construct_id == "stmt_intrinsic"));
    assert!(f("cno_u").unsafe_ops.iter().any(|o| o.construct_id == "stmt_intrinsic"));
    for n in [
        "off",
        "off_u",
        "shl_u",
        "shr_u",
        "rt_ub",
        "rt_ovf",
        "slice_cast_ok",
        "slice_cast_thin_ok",
        "asm_u",
        "cno_u",
    ] {
        assert!(f(n).direct_blockers.is_empty(), "{n}: {:?}", f(n).direct_blockers);
    }
    assert!(
        has(&f("slice_cast_mut_bad").direct_blockers, "cast_transmute_and_box_as_raw_ptr"),
        "slice_cast_mut_bad: {:?}",
        f("slice_cast_mut_bad").direct_blockers
    );
    let tm_src = r#"
use core::mem::transmute;
#[repr(C)] pub struct Words { pub lo: u16, pub hi: u16 }
#[repr(u8)] #[derive(Copy, Clone)] pub enum Mode { A = 1, B = 2 }
pub fn ok_tm_int(x: u32) -> i32 { unsafe { transmute(x) } }
pub fn ok_tm_bytes_f32(b: [u8; 4]) -> f32 { unsafe { transmute(b) } }
pub fn ok_tm_usize_f64(x: usize) -> f64 { unsafe { transmute(x) } }
pub fn ok_tm_u8_bool(b: u8) -> bool { unsafe { transmute(b) } }
pub fn ok_tm_u32_char(c: u32) -> char { unsafe { transmute(c) } }
pub fn ok_tm_words_u32(w: Words) -> u32 { unsafe { transmute(w) } }
pub fn ok_tm_enum_u8(m: Mode) -> u8 { unsafe { transmute(m) } }
pub fn ok_tm_raw_ptr(p: *mut [u8]) -> *const str { unsafe { transmute(p) } }
pub fn ok_tm_ref_bytes(r: &u32) -> &[u8; 4] { unsafe { transmute(r) } }
pub fn ok_tm_ref_str(s: &[u8]) -> &str { unsafe { transmute(s) } }
pub fn bad_tm_const_to_mut(p: *const u8) -> *mut u8 { unsafe { transmute(p) } }
pub fn bad_tm_ref_mut(r: &mut u32) -> &mut [u8; 4] { unsafe { transmute(r) } }
pub fn bad_tm_ref_size(r: &u8) -> &u16 { unsafe { transmute(r) } }
pub fn bad_tm_vec(v: Vec<u8>) -> [u8; 24] { unsafe { transmute(v) } }
"#;
    let tm_rep = x.lib(tm_src, &["-Cpanic=abort"]);
    let tm_get = |n: &str| tm_rep.functions.iter().find(|f| f.def_path.ends_with(n)).unwrap();
    for n in [
        "ok_tm_int",
        "ok_tm_bytes_f32",
        "ok_tm_usize_f64",
        "ok_tm_u8_bool",
        "ok_tm_u32_char",
        "ok_tm_words_u32",
        "ok_tm_enum_u8",
        "ok_tm_raw_ptr",
        "ok_tm_ref_bytes",
        "ok_tm_ref_str",
    ] {
        assert!(tm_get(n).direct_blockers.is_empty(), "{n}: {:?}", tm_get(n).direct_blockers);
        assert!(
            tm_get(n)
                .unsafe_ops
                .iter()
                .any(|o| o.construct_id == "cast_transmute_int_float_bits_v2"),
            "{n}: {:?}",
            tm_get(n).unsafe_ops
        );
    }
    for n in ["bad_tm_const_to_mut", "bad_tm_ref_mut", "bad_tm_ref_size", "bad_tm_vec"] {
        assert!(
            has(&tm_get(n).direct_blockers, "cast_transmute_and_box_as_raw_ptr"),
            "{n}: {:?}",
            tm_get(n).direct_blockers
        );
    }
}

#[test]
fn rodata_const_walker_gates_structs_slices_str_zst_and_provenance() {
    let src = r#"
pub struct Pair { pub a: u8, pub b: u16 }
pub struct Big(pub [u8; 20]);
#[repr(C)] pub struct PadProv { pub a: u8, pub b: u128 }
#[repr(C)] struct SrcProv { x: u64, p: &'static u8, y: u128 }
#[repr(C)] pub struct WithPtr { pub p: &'static u8, pub val: u8 }
#[repr(align(4))] pub struct Aligned4(pub [u8; 4]);
#[repr(align(4))] pub struct Aligned8(pub [u8; 8]);
#[repr(packed)] pub struct Packed { pub a: u8, pub b: u16 }
#[repr(u8, align(4))] pub enum OverEnum { A = 1, B = 2 }
#[repr(u8)] pub enum DropConstEnum { A = 1, B = 2 }
impl Drop for DropConstEnum { fn drop(&mut self) {} }
pub enum ZstEnum { One }
pub static mut ST_MUT: u8 = 1;
pub const ARR_BYTES: [u8; 4] = [1, 2, 3, 4];
pub const ARR8: [u8; 8] = [1; 8];
pub const AL4: Aligned4 = Aligned4([1, 2, 3, 4]);
pub const AL8: Aligned8 = Aligned8([1; 8]);
pub const OK_REF_U32: &'static u32 = &42u32;
pub const DANGLING_ZST: *const () = core::ptr::NonNull::<()>::dangling().as_ptr();
pub const BAD_ALLOC_ALIGN: *const u32 = &ARR8 as *const [u8; 8] as *const u32;
pub const BAD_OFF_ALIGN: *const u16 = unsafe { (&AL8.0 as *const u8).add(1) as *const u16 };
pub const BAD_OOB_PTR: *const u32 = unsafe { (&AL4.0 as *const u8).add(4) as *const u32 };
pub const BAD_RAW_SLICE: *const [u32] =
    core::ptr::slice_from_raw_parts((&ARR_BYTES as *const u8) as *const u32, 1);
pub const BAD_INDIR_SLICE: &[u8] =
    unsafe { core::slice::from_raw_parts((&ARR_BYTES as *const u8).add(1), 3) };
pub const BAD_DANGLING_INT: *const u32 = 4 as *const u32;
#[allow(invalid_from_utf8_unchecked)]
pub const BAD_UTF8: &str = unsafe { core::str::from_utf8_unchecked(&[0xff, 0xfe]) };
pub const BAD_PROV_ARR: [PadProv; 1] =
    [unsafe { core::mem::transmute(SrcProv { x: 0, p: &ARR_BYTES[0], y: 0 }) }];
pub const MIXED_VAL_REF: &u8 = &const { WithPtr { p: &ARR_BYTES[0], val: 7 } }.val;
pub const P_PACKED: *const Packed = &const { Packed { a: 1, b: 2 } };
pub const P_ENUM: *const OverEnum = &const { OverEnum::A };
pub const P_DROP_ENUM: *const DropConstEnum = &const { DropConstEnum::A };
pub const WRAP_ST_MUT: Option<*mut u8> = Some(&raw mut ST_MUT);
pub const NESTED_ST_MUT: &&Option<*mut u8> = &&Some(&raw mut ST_MUT);

pub fn ok_rodata() -> (
    &'static str,
    &'static [u8],
    &'static (),
    &'static u32,
    Pair,
    Big,
    [u8; 2],
    ZstEnum,
) {
    (
        "hi",
        &[1u8, 2u8],
        &(),
        OK_REF_U32,
        const { Pair { a: 1, b: 2 } },
        const { Big([7; 20]) },
        const { [3u8, 4u8] },
        const { ZstEnum::One },
    )
}
pub fn ok_dangling_zst() -> *const () { DANGLING_ZST }
pub unsafe fn bad_mut_static() -> *mut u8 { &raw mut ST_MUT }
pub fn bad_wrapped_mut_static() -> Option<*mut u8> { WRAP_ST_MUT }
pub fn bad_nested_wrapped_mut_static() -> &'static &'static Option<*mut u8> { NESTED_ST_MUT }
pub fn bad_alloc_align() -> *const u32 { BAD_ALLOC_ALIGN }
pub fn bad_off_align() -> *const u16 { BAD_OFF_ALIGN }
pub fn bad_oob_ptr() -> *const u32 { BAD_OOB_PTR }
pub fn bad_raw_slice() -> *const [u32] { BAD_RAW_SLICE }
pub fn bad_indir_slice() -> &'static [u8] { BAD_INDIR_SLICE }
pub fn bad_dangling_int() -> *const u32 { BAD_DANGLING_INT }
pub fn bad_utf8(x: &str) -> bool { matches!(x, BAD_UTF8) }
pub fn bad_indir_utf8() -> &'static str { BAD_UTF8 }
pub fn bad_prov_arr() -> [PadProv; 1] { BAD_PROV_ARR }
pub fn bad_prov_offset() -> &'static u8 { MIXED_VAL_REF }
pub fn ok_packed_ptr() -> *const u8 { P_PACKED as *const u8 }
pub fn ok_over_enum_ptr() -> *const u8 { P_ENUM as *const u8 }
pub fn bad_drop_enum_ptr() -> *const u8 { P_DROP_ENUM as *const u8 }
"#;
    let rep = Ctx::new("rodata").lib(src, &["-Cpanic=abort"]);
    let get = |n: &str| rep.functions.iter().find(|f| f.def_path.ends_with(n)).unwrap();
    for n in
        ["ok_rodata", "ok_dangling_zst", "ok_packed_ptr", "ok_over_enum_ptr", "bad_drop_enum_ptr"]
    {
        assert!(get(n).direct_blockers.is_empty(), "{n}: {:?}", get(n).direct_blockers);
    }
    const B: &str = "operand_const_static_fn_vtable_typeid_prov";
    for n in [
        "bad_mut_static",
        "bad_wrapped_mut_static",
        "bad_nested_wrapped_mut_static",
        "bad_alloc_align",
        "bad_off_align",
        "bad_oob_ptr",
        "bad_raw_slice",
        "bad_indir_slice",
        "bad_dangling_int",
        "bad_utf8",
        "bad_indir_utf8",
        "bad_prov_arr",
        "bad_prov_offset",
    ] {
        assert!(has(&get(n).direct_blockers, B), "{n}: {:?}", get(n).direct_blockers);
    }
    for n in ["bad_mut_static", "bad_wrapped_mut_static", "bad_nested_wrapped_mut_static"] {
        assert!(
            get(n).unsafe_ops.iter().any(|o| o.construct_id == "item_statics_and_static_mut"),
            "{n}: {:?}",
            get(n).unsafe_ops
        );
    }
}

#[test]
fn call_gates_intra_core_alloc_panic_and_refused_targets() {
    let src = r#"
use core::mem::{MaybeUninit, replace, size_of, transmute};
use core::ops::{Range, RangeFrom};
use core::ptr::{NonNull, dangling, null, null_mut, slice_from_raw_parts, slice_from_raw_parts_mut};
use core::slice::{from_raw_parts, from_raw_parts_mut};
use core::sync::atomic::AtomicUsize;

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord)] pub enum DerivedOrder { Big, Little }
#[derive(Copy, Clone, PartialEq, PartialOrd)] pub struct Pair { pub a: u8, pub b: u8 }
#[derive(Copy, Clone, PartialEq, PartialOrd)] pub enum Empty {}
pub enum OnlyEmpty { A(Empty) }
#[derive(PartialEq)] pub struct RecNode { pub v: usize, pub next: Option<Box<RecNode>> }
pub struct RecManual { pub v: usize, pub next: Option<Box<RecManual>> }
impl PartialEq for RecManual { fn eq(&self, other: &Self) -> bool { self.v == other.v } }
pub struct NonTriv(pub u8); impl Clone for NonTriv { fn clone(&self) -> Self { Self(self.0) } }
pub trait LocalTr { fn get(&self) -> u8; } impl LocalTr for Pair { fn get(&self) -> u8 { self.a } }
impl LocalTr for u32 { fn get(&self) -> u8 { *self as u8 } }
pub trait AssocTr { type Item; }
pub struct GenWrap<T>(pub T);
impl<T: LocalTr> PartialEq for GenWrap<T> { fn eq(&self, other: &Self) -> bool { self.0.get() == other.0.get() } }
impl<T: LocalTr> PartialOrd for GenWrap<T> { fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> { let (a, b) = (self.0.get(), other.0.get()); if a < b { Some(core::cmp::Ordering::Less) } else if a == b { Some(core::cmp::Ordering::Equal) } else { Some(core::cmp::Ordering::Greater) } } }
impl<T: Clone> Clone for GenWrap<T> { fn clone(&self) -> Self { Self(self.0.clone()) } }
pub trait DynTr { fn ping(&self) -> u8; }
pub fn helper_safe(x: u8) -> u8 { x.wrapping_add(1) } pub unsafe fn helper_unsafe(p: *const u8) -> u8 { unsafe { *p } }
pub fn helper_gen<T>(x: T) -> T { x } pub fn helper_lt<'a>(x: &'a u8) -> &'a u8 { x }
pub fn helper_lt_early<'a: 'b, 'b>(x: &'a u8) -> &'b u8 { x } #[track_caller] pub fn helper_tc(x: u8) -> u8 { x }
unsafe extern "C" { safe fn ext_fn(x: u32) -> u32; fn ext_div() -> !; }
pub fn ok_intra_and_trait(p: Pair, q: Pair) -> (u8, bool) { (helper_safe(p.get()), p != q) }
pub fn ok_partial_ord_and_ref_eq(p: Pair, q: Pair, rp: &Pair, rq: &Pair) -> bool { p < q && p >= q && rp == rq && rp != rq }
pub fn ok_replace_owned(v: &mut Vec<u8>, b: &mut Box<u8>, p: &mut Pair, q: Pair, a: &mut [u8; 2], ob: &mut Option<Box<u8>>, ov: &mut Option<Vec<u8>>) {
    let _ = (replace(v, Vec::new()), replace(b, Box::new(1)), replace(p, q), replace(a, [1, 2]), replace(ob, Some(Box::new(2))), replace(ov, Some(Vec::new())));
}
pub fn ok_try_opt_and_res(o: Option<u8>, r: Result<u8, u16>) -> Result<u8, u16> {
    let x = o.ok_or(1u16)?; let y = r?; Ok(x.wrapping_add(y))
}
pub fn ok_try_res_only(r: Result<u8, u16>) -> Result<u8, u16> { let y = r?; Ok(y) }
pub fn ok_try_opt_only(o: Option<u8>) -> Option<u8> { let y = o?; Some(y) }
pub fn bad_try_res_from(r: Result<u8, u8>) -> Result<u8, u16> { let y = r?; Ok(y) }
pub fn ok_core_and_alloc(mut s: &[u8], o: Option<u8>, a: &mut u8, r1: &u8, r2: &u8, mut z: usize) -> usize {
    let (h, _) = s.split_at(1); let _g = unsafe { s.get_unchecked(z..1) }; let _sl = &h[z..];
    let _ = (replace(a, 2), size_of::<u32>(), size_of::<Option<u8>>(), size_of::<RangeFrom<usize>>());
    let mut v = Vec::new(); v.push(1u8); v.resize(2, 0u8); let _b2 = Box::new(3u8).clone();
    let _sc = (z.clone(), true.clone(), 'a'.clone(), (-1i16).clone());
    let _peq = [1u8, 2] == [1u8, 2] && z != 2 && () == () && r1 == r2; let d: u32 = Default::default();
    let u = unsafe { 4usize.wrapping_add(1).unchecked_mul(2) }; let us = unsafe { 5usize.unchecked_sub(1) };
    let ov = if o.is_some() { o.unwrap() } else { 0 };
    z += v.len() + u + us + (d as usize) + (core::cmp::min(ov, 2) as usize); z
}
pub unsafe fn ok_ptr_add(p: *const u8) -> *const u8 { unsafe { p.add(1) } }
pub unsafe fn ok_ptr_arith_checked(p: *const u32, q: *mut [u8], s: *const str) -> (*const u32, *mut [u8], *const str) {
    unsafe { (p.offset(1).sub(1).byte_offset(4).byte_sub(4), q.byte_add(1), s.byte_offset(0)) }
}
pub fn ok_ptr_arith_wrapping(p: *const u32, q: *mut [u8], s: *const str) -> (*const u32, *mut [u8], *const str) {
    (
        p.wrapping_offset(1).wrapping_add(1).wrapping_sub(2).wrapping_byte_offset(4).wrapping_byte_sub(4),
        q.wrapping_byte_add(1),
        s.wrapping_byte_offset(0),
    )
}
pub fn ok_panic_abort(x: u8) -> u8 { assert!(x != 0); x }
pub unsafe fn bad_unsafe_call(p: *const u8) -> u8 { unsafe { helper_unsafe(p) } }
pub fn ok_gen_mono_call(x: u8) -> u8 { helper_gen(x) }
pub fn bad_open_gen_call<T>(x: T) -> T { helper_gen(x) }
pub fn bad_alias_gen_call<T: AssocTr>(x: T::Item) -> T::Item { helper_gen(x) }
pub fn ok_gen_wrap_calls(a: GenWrap<u32>, b: GenWrap<u32>, ra: &GenWrap<u32>, rb: &GenWrap<u32>, bw: &Box<GenWrap<u32>>) -> (bool, Box<GenWrap<u32>>) {
    (a != b && a < b && ra == rb && ra != rb, bw.clone())
}
pub fn bad_open_gen_wrap_ne<T: LocalTr>(a: GenWrap<T>, b: GenWrap<T>) -> bool { a != b }
pub fn ok_lt_late_call(r: &u8) -> u8 { *helper_lt(r) }
pub fn ok_lt_early_call(r: &u8) -> u8 { *helper_lt_early(r) }
pub fn ok_unwrap_and_get_idx(o: Option<Box<u8>>, s: &[Option<u8>], z: usize) -> (u8, Option<u8>) { (*o.unwrap(), unsafe { *s.get_unchecked(z) }) }
pub fn ok_box_non_triv_clone(b: &Box<NonTriv>) -> Box<NonTriv> { b.clone() }
pub fn ok_rec_manual_partial_eq_ne(a: &RecManual, b: &RecManual) -> bool { *a != *b }
pub fn ok_rec_ref_partial_eq_ne(a: &RecManual, b: &RecManual) -> bool { a == b && a != b }
pub fn ok_be_ne_bytes_and_str_as_bytes(x: u32, y: i16, s: &str) -> (u32, i16, usize) {
    (u32::from_be_bytes(x.to_be_bytes()), i16::from_ne_bytes(y.to_ne_bytes()), s.as_bytes().len())
}
pub fn ok_int_from_widen(x: u8, y: i16) -> (usize, i64) { (usize::from(x), i64::from(y)) }
pub fn ok_array_copy_clone(a: &[u8; 4]) -> [u8; 4] { a.clone() }
pub fn ok_str_trim_end_matches_char(s: &str) -> &str { s.trim_end_matches('\0') }
pub fn ok_range_inclusive_new(a: usize, b: usize) -> core::ops::RangeInclusive<usize> { a..=b }
pub fn bad_trim_end_matches_str(s: &str) -> &str { s.trim_end_matches("ab") }
pub fn ok_size_of_val_refs(s: &str, sl: &[u8], pl: &[Pair], p: &Pair, b: &Box<u8>) -> usize {
    core::mem::size_of_val(s)
        + core::mem::size_of_val(sl)
        + core::mem::size_of_val(pl)
        + core::mem::size_of_val(p)
        + core::mem::size_of_val(b)
}
pub fn ok_ptr_cast(p_sl: *const [u8], p_mut: *mut u32) -> (*const u8, *mut u8) {
    (p_sl.cast::<u8>(), p_mut.cast::<u8>())
}
pub fn ok_ptr_null_and_slice_from_raw_parts(
    p_c: *const u8,
    p_m: *mut u32,
    n: usize,
) -> (*const u8, *mut u32, *const [u8], *mut [u32]) {
    (null(), null_mut(), slice_from_raw_parts(p_c, n), slice_from_raw_parts_mut(p_m, n))
}
pub unsafe fn ok_zeroed_and_usize_unchecked_sub(a: usize, b: usize) -> (u32, Pair, usize) {
    let z0: u32 = unsafe { core::mem::zeroed() };
    let z1: Pair = unsafe { core::mem::zeroed() };
    (z0, z1, unsafe { a.unchecked_sub(b) })
}
pub unsafe fn ok_usize_unchecked_sub_only(a: usize, b: usize) -> usize { unsafe { a.unchecked_sub(b) } }
pub unsafe fn ok_zeroed_only() -> Pair { unsafe { core::mem::zeroed() } }
pub unsafe fn bad_zeroed_vec() -> Vec<u8> { unsafe { core::mem::zeroed() } }
pub unsafe fn bad_zeroed_opt_box() -> Option<Box<u8>> { unsafe { core::mem::zeroed() } }
pub unsafe fn bad_zeroed_tuple() -> (u8, u16) { unsafe { core::mem::zeroed() } }
pub fn bad_size_of_val_range(r: &RangeFrom<usize>) -> usize { core::mem::size_of_val(r) }
pub fn bad_size_of_val_ptr(p: &*const u8) -> usize { core::mem::size_of_val(p) }
pub fn ok_ptr_cast_str(p: *const str) -> *const u8 { p.cast::<u8>() }
pub fn ok_raw_slice_len(a: *const [u8], b: *mut [u32]) -> usize { a.len() + b.len() }
pub fn bad_unit_clone() { ().clone() }
pub fn bad_opt_box_is_some(o: Option<Box<u8>>) -> bool { o.is_some() }
pub fn bad_opt_vec_take(mut o: Option<Vec<u8>>) -> Option<Vec<u8>> { o.take() }
pub fn bad_replace_non_owned(r: &mut &'static u8, t: &mut (u8, u8)) { let _ = (replace(r, &1u8), replace(t, (1, 2))); }
pub fn bad_slice_struct_ops(s: &[Pair], z: usize) -> (bool, &[Pair]) { (s.is_empty(), &s[z..]) }
pub fn bad_get_unchecked_bool_range(s: &[bool], z: usize) -> &[bool] { unsafe { s.get_unchecked(z..1) } }
pub fn bad_rec_partial_eq_ne(a: &RecNode, b: &RecNode) -> bool { *a != *b }
pub fn ok_tc_call(x: u8) -> u8 { helper_tc(x) }
pub fn bad_ext_tc_call(o: Option<u8>) -> u8 { o.expect("x") }
pub fn bad_fnptr_call(f: fn(u8) -> u8, x: u8) -> u8 { f(x) }
pub struct NonCopyCall(pub u8);
pub fn ok_closure_fn_call(x: u8, y: u8) -> u8 { let c = move |a: u8| a.wrapping_add(y); c(x) }
pub fn ok_closure_fnmut_call(x: u8, mut y: u8) -> u8 { let mut c = move |a: u8| { y = y.wrapping_add(a); y }; c(x) }
pub fn ok_closure_fnonce_call(x: u8) -> u8 { let s = NonCopyCall(x); let c = move || { let t = s; t.0 }; c() }
pub fn ok_closure_fnonce_borrow_call(x: u8, y: u8) -> u8 { let s = NonCopyCall(x); let c = || { let t = s; t.0.wrapping_add(y) }; c() }
pub fn bad_closure_call(v: Vec<u8>) -> usize { let c = move || v.len(); c() }
pub fn bad_closure_borrow_fn_call(x: u8, y: u8) -> u8 { let c = |a: u8| a.wrapping_add(y); c(x) }
pub fn bad_dyn_fn_call(f: &dyn Fn(u8) -> u8, x: u8) -> u8 { f(x) }
pub fn bad_dyn_call(d: &dyn DynTr) -> u8 { d.ping() }
pub fn bad_ext_ffi(x: u32) -> u32 { ext_fn(x) }
pub unsafe fn bad_ext_div() -> ! { unsafe { ext_div() } }
pub fn ok_unreachable_unchecked(x: u8) -> u8 { if x > 3 { unsafe { core::hint::unreachable_unchecked() } } x }
pub unsafe fn bad_transmute(p: *const u8) -> usize { unsafe { transmute(p) } }
pub unsafe fn bad_from_raw(p: *const Vec<u8>) -> &'static [Vec<u8>] { unsafe { from_raw_parts(p, 1) } }
pub unsafe fn bad_from_raw_mut(p: *mut Vec<u8>) -> &'static mut [Vec<u8>] { unsafe { from_raw_parts_mut(p, 1) } }
pub fn bad_slice_as_ptr(s: &[Vec<u8>]) -> *const Vec<u8> { s.as_ptr() } pub fn bad_slice_as_mut_ptr(s: &mut [Vec<u8>]) -> *mut Vec<u8> { s.as_mut_ptr() }
pub unsafe fn ok_slice_from_raw_u8(p: *const u8) -> &'static [u8] { unsafe { from_raw_parts(p, 1) } }
pub unsafe fn ok_slice_from_raw_mut_u8(p: *mut u8) -> &'static mut [u8] { unsafe { from_raw_parts_mut(p, 1) } }
pub fn ok_slice_as_ptr_u8(s: &[u8]) -> *const u8 { s.as_ptr() }
pub fn ok_slice_as_mut_ptr_u8(s: &mut [u8]) -> *mut u8 { s.as_mut_ptr() }
pub unsafe trait ZcSplitByteSlice: Sized {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self);
}
unsafe impl ZcSplitByteSlice for &mut [u8] {
    #[inline]
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        let l_ptr = self.as_mut_ptr();
        let r_ptr = unsafe { l_ptr.add(mid) };
        let l_len = mid;
        let r_len = unsafe { self.len().unchecked_sub(mid) };
        unsafe { (from_raw_parts_mut(l_ptr, l_len), from_raw_parts_mut(r_ptr, r_len)) }
    }
}
#[inline(always)]
pub(crate) unsafe fn ok_zc_copy_unchecked(src: &[u8], dst: &mut [u8]) {
    debug_assert!(src.len() <= dst.len());
    unsafe { core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len()); }
}
pub unsafe fn ok_ptr_unaligned_and_predicates(src: *const u32, dst: *mut u32) -> (bool, bool) {
    if !src.is_null() && dst.is_aligned() {
        let v = unsafe { core::ptr::read_unaligned(src) };
        unsafe { core::ptr::write_unaligned(dst, v) };
    }
    (src.is_null(), dst.is_aligned())
}
pub fn bad_slice_as_ptr_range(s: &[u8]) -> Range<*const u8> { s.as_ptr_range() } pub fn bad_nonnull_as_ptr(p: NonNull<u8>) -> *mut u8 { p.as_ptr() }
pub fn ok_maybe_uninit_as_ptr(m: &MaybeUninit<u8>) -> *const u8 { m.as_ptr() } pub fn bad_vec_as_ptr(v: &Vec<u8>) -> *const u8 { v.as_ptr() }
pub fn bad_ptr_dangling() -> *const u8 { dangling() } pub fn bad_atomic() -> AtomicUsize { AtomicUsize::new(0) }
pub fn bad_atomic_as_ptr(a: &AtomicUsize) -> *mut usize { a.as_ptr() } pub fn bad_local_trait_gen<T: LocalTr>(x: &T) -> u8 { x.get() }
pub fn bad_panic_fmt(x: u8) -> ! { panic!("x={x}") } pub fn bad_size_of_opt_ptr() -> usize { size_of::<Option<*const u8>>() }
pub fn bad_size_of_range() -> usize { size_of::<Range<usize>>() } pub fn bad_non_triv_resize() -> usize { let mut v = Vec::new(); v.resize(1, NonTriv(0)); v.len() }
pub fn ok_int_ord_cmp(a: &i16, b: &i16) -> core::cmp::Ordering { core::cmp::Ord::cmp(a, b) }
pub fn ok_num_rotate(a: u8, b: i16, c: u128, d: usize, e: isize, s: u32) -> (u8, i16, u128, usize, isize) { (a.rotate_left(s), b.rotate_right(s), c.rotate_left(5), d.rotate_right(s), e.rotate_left(s)) }
pub fn ok_num_sat_endian_bits(a: u16, b: i32, c: u128, d: isize) -> (u16, i32, u128, isize, u32) { (a.saturating_sub(1).swap_bytes().to_be(), i32::from_be(b.saturating_mul(-1).reverse_bits()), u128::from_le(c.to_le()), d.saturating_sub(1), c.count_zeros()) }
pub fn ok_int_ord_min_max_clamp(a: i32, b: i32, lo: i32, hi: i32) -> (i32, i32, i32) {
    (a.min(b), a.max(b), a.clamp(lo, hi))
}
pub fn ok_mem_swap_owned(x: &mut u32, y: &mut u32, v1: &mut Vec<u8>, v2: &mut Vec<u8>, b1: &mut Box<u8>, b2: &mut Box<u8>) {
    core::mem::swap(x, y);
    core::mem::swap(v1, v2);
    core::mem::swap(b1, b2);
}
pub fn bad_char_ord_cmp(a: &char, b: &char) -> core::cmp::Ordering { core::cmp::Ord::cmp(a, b) }
pub fn bad_char_ord_min(a: char, b: char) -> char { a.min(b) }
pub fn bad_bool_ord_clamp(a: bool, lo: bool, hi: bool) -> bool { a.clamp(lo, hi) }
pub fn bad_swap_ref(x: &mut &'static u8, y: &mut &'static u8) { core::mem::swap(x, y); }
#[derive(core::fmt::Debug)] pub enum FmtEmpty {}
#[derive(core::fmt::Debug)] pub struct FmtUnit;
#[derive(core::fmt::Debug)] pub enum FmtOrder { A, B }
pub fn ok_fmt_write_str(f: &mut core::fmt::Formatter<'_>, s: &str) -> core::fmt::Result { f.write_str(s) }
pub fn bad_fmt_shared(_f: &core::fmt::Formatter<'_>) {}
pub fn bad_fmt_opt(_f: Option<&mut core::fmt::Formatter<'_>>) {}
pub fn bad_fmt_pad(f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { f.pad("x") }
pub fn bad_empty_ne(a: Empty, b: Empty) -> bool { a != b } pub fn bad_empty_ref_eq(a: &Empty, b: &Empty) -> bool { a == b }
pub fn bad_empty_ref_ne(a: &Empty, b: &Empty) -> bool { a != b } pub fn bad_empty_lt(a: Empty, b: Empty) -> bool { a < b }
pub fn bad_empty_opt_is_none(o: &Option<Empty>) -> bool { o.is_none() }
pub fn ok_replace_uninhabited_res(a: &mut Option<Result<Empty, Empty>>, b: Option<Result<Empty, Empty>>) -> Option<Result<Empty, Empty>> { replace(a, b) }
pub fn bad_replace_uninhabited_range(a: &mut Option<Range<Empty>>, b: Option<Range<Empty>>) -> Option<Range<Empty>> { replace(a, b) }
pub fn ok_maybe_uninit_ops(x: u8) -> u8 {
    let mut m = MaybeUninit::<u8>::uninit();
    let r = m.write(x);
    *r = r.wrapping_add(1);
    let z = MaybeUninit::<u32>::zeroed();
    let n = MaybeUninit::new(x);
    let a = unsafe { m.assume_init_read() };
    let b = unsafe { *m.assume_init_ref() };
    let c = unsafe { *m.assume_init_mut() };
    let _p = m.as_mut_ptr();
    let _q = m.as_ptr();
    let d = unsafe { n.assume_init() };
    let e = unsafe { z.assume_init() } as u8;
    a.wrapping_add(b).wrapping_add(c).wrapping_add(d).wrapping_add(e)
}
pub fn bad_maybe_uninit_assume_init_drop(m: &mut MaybeUninit<u8>) { unsafe { m.assume_init_drop() } }
pub fn bad_maybe_uninit_ref_new(r: &'static u8) -> u8 { let m = MaybeUninit::new(r); unsafe { *m.assume_init() } }
pub fn ok_replace_uninhabited_enum(a: &mut Option<OnlyEmpty>, b: Option<OnlyEmpty>) -> Option<OnlyEmpty> { replace(a, b) }
"#;
    let x = Ctx::new("calls");
    let rep = x.lib(src, &["-Cpanic=abort"]);
    let get = |n: &str| rep.functions.iter().find(|f| f.def_path.ends_with(n)).unwrap();
    for n in "ok_intra_and_trait ok_partial_ord_and_ref_eq ok_replace_owned ok_core_and_alloc ok_ptr_add ok_ptr_arith_checked ok_ptr_arith_wrapping ok_panic_abort ok_gen_mono_call ok_gen_wrap_calls ok_lt_late_call ok_lt_early_call ok_unwrap_and_get_idx ok_box_non_triv_clone ok_rec_manual_partial_eq_ne ok_rec_ref_partial_eq_ne ok_be_ne_bytes_and_str_as_bytes ok_int_from_widen ok_array_copy_clone ok_str_trim_end_matches_char ok_range_inclusive_new ok_size_of_val_refs ok_ptr_cast ok_ptr_cast_str ok_raw_slice_len ok_ptr_null_and_slice_from_raw_parts ok_zeroed_and_usize_unchecked_sub ok_usize_unchecked_sub_only ok_zeroed_only ok_int_ord_cmp ok_num_rotate ok_num_sat_endian_bits ok_int_ord_min_max_clamp ok_mem_swap_owned ok_unreachable_unchecked ok_fmt_write_str ok_tc_call ok_slice_from_raw_u8 ok_slice_from_raw_mut_u8 ok_slice_as_ptr_u8 ok_slice_as_mut_ptr_u8 ok_maybe_uninit_as_ptr ok_maybe_uninit_ops ok_zc_copy_unchecked ok_ptr_unaligned_and_predicates ok_closure_fn_call ok_closure_fnmut_call ok_closure_fnonce_call ok_closure_fnonce_borrow_call ok_replace_uninhabited_enum ok_replace_uninhabited_res bad_unsafe_call bad_fnptr_call".split_whitespace() {
        assert!(get(n).direct_blockers.is_empty(), "{n}: {:?}", get(n).direct_blockers);
    }
    assert!(
        !get("bad_trim_end_matches_str").direct_blockers.is_empty(),
        "{:?}",
        get("bad_trim_end_matches_str")
    );
    assert!(get("bad_unsafe_call").transitive_admissible, "{:?}", get("bad_unsafe_call"));
    assert!(
        get("bad_unsafe_call").unsafe_ops.iter().any(|o| {
            o.construct_id == "term_call_intra_unsafe_fn_callee"
                && o.op_class_id == anneal_corpus_scan::UnsafeOpClass::FfiExternUnsafeFn
                && o.modeled_or_assumed == anneal_corpus_scan::UnsafeSupportKind::AssumedContract
        }),
        "{:?}",
        get("bad_unsafe_call").unsafe_ops
    );
    assert!(get("bad_fnptr_call").transitive_admissible, "{:?}", get("bad_fnptr_call"));
    let gen_wrap_callees = &get("ok_gen_wrap_calls").intra_crate_callees;
    assert!(
        gen_wrap_callees.iter().any(|c| c.contains("GenWrap") && c.ends_with("::eq"))
            && gen_wrap_callees
                .iter()
                .any(|c| c.contains("GenWrap") && c.ends_with("::partial_cmp"))
            && gen_wrap_callees.iter().any(|c| c.contains("GenWrap") && c.ends_with("::clone")),
        "{gen_wrap_callees:?}"
    );
    let zc_split = rep
        .functions
        .iter()
        .find(|f| {
            f.def_path.contains("ZcSplitByteSlice") && f.def_path.ends_with("::split_at_unchecked")
        })
        .expect("missing ZcSplitByteSlice::split_at_unchecked");
    assert!(zc_split.direct_blockers.is_empty() && zc_split.direct_admissible, "{zc_split:?}");
    assert!(get("ok_zc_copy_unchecked").direct_admissible);
    for n in [
        "ok_closure_fn_call",
        "ok_closure_fnmut_call",
        "ok_closure_fnonce_call",
        "ok_closure_fnonce_borrow_call",
    ] {
        assert!(get(n).transitive_admissible, "{n}: {:?}", get(n).transitive_blockers);
        assert!(
            get(n).intra_crate_callees.iter().any(|c| c.contains("{closure#")),
            "{n} missing closure callee: {:?}",
            get(n).intra_crate_callees
        );
    }
    for ty_name in ["FmtEmpty", "FmtUnit", "FmtOrder"] {
        let dbg_fn = rep
            .functions
            .iter()
            .find(|f| f.def_path.contains(ty_name) && f.def_path.ends_with("::fmt"))
            .unwrap_or_else(|| panic!("missing {ty_name}::fmt"));
        assert!(dbg_fn.direct_admissible, "{ty_name}::fmt: {dbg_fn:?}");
    }
    for bad_fmt in ["bad_fmt_shared", "bad_fmt_opt", "bad_fmt_pad"] {
        assert!(!get(bad_fmt).direct_admissible, "{bad_fmt} must be blocked");
    }
    let derived_ord = rep
        .functions
        .iter()
        .find(|f| f.def_path.contains("DerivedOrder") && f.def_path.ends_with("::cmp"))
        .unwrap_or_else(|| {
            let paths: Vec<_> = rep.functions.iter().map(|f| f.def_path.as_str()).collect();
            panic!("missing DerivedOrder::cmp in {paths:?}")
        });
    assert!(derived_ord.direct_admissible, "{derived_ord:?}");
    assert!(get("ok_rec_ref_partial_eq_ne").transitive_admissible);
    let ord_callees = &get("ok_partial_ord_and_ref_eq").intra_crate_callees;
    assert!(
        ord_callees.iter().any(|c| c.contains("Pair") && c.ends_with("::partial_cmp"))
            && ord_callees.iter().any(|c| c.contains("Pair") && c.ends_with("::eq")),
        "{ord_callees:?}"
    );
    assert!(!has(&get("ok_try_res_only").direct_blockers, "term_call_external_crate"));
    assert!(!has(&get("ok_try_opt_only").direct_blockers, "term_call_external_crate"));
    assert!(has(&get("bad_try_res_from").direct_blockers, "term_call_external_crate"));
    assert!(get("ok_box_non_triv_clone").transitive_admissible);
    assert!(
        get("ok_box_non_triv_clone")
            .intra_crate_callees
            .iter()
            .any(|c| c.contains("NonTriv") && c.ends_with("::clone"))
    );
    assert!(get("ok_rec_manual_partial_eq_ne").transitive_admissible);
    assert!(
        get("ok_rec_manual_partial_eq_ne")
            .intra_crate_callees
            .iter()
            .any(|c| c.contains("RecManual") && c.ends_with("::eq"))
    );
    assert!(get("bad_rec_partial_eq_ne").direct_blockers.is_empty());
    assert!(
        get("bad_rec_partial_eq_ne")
            .intra_crate_callees
            .iter()
            .any(|c| c.contains("RecNode") && c.ends_with("::eq"))
    );
    assert!(has(&get("bad_rec_partial_eq_ne").transitive_blockers, "term_call_external_crate"));
    assert!(!get("bad_rec_partial_eq_ne").transitive_admissible);
    let intra = &get("ok_intra_and_trait").intra_crate_callees;
    assert!(
        intra.contains(&"helper_safe".into())
            && intra.iter().any(|c| c.contains("Pair as LocalTr>::get"))
            && intra.iter().any(|c| c.contains("Pair") && c.ends_with("::eq"))
    );
    let uop = |n: &str, id: &str| get(n).unsafe_ops.iter().any(|o| o.construct_id == id);
    let uop_modeled = |n: &str, id: &str| {
        get(n).unsafe_ops.iter().any(|o| {
            o.construct_id == id
                && o.op_class_id == anneal_corpus_scan::UnsafeOpClass::RawPtrDeref
                && o.modeled_or_assumed == anneal_corpus_scan::UnsafeSupportKind::Modeled
        })
    };
    assert!(
        uop("ok_core_and_alloc", "term_call_core_slice_ops")
            && uop_modeled("ok_core_and_alloc", "term_call_core_scalar_cmp_mem_option")
            && uop_modeled("ok_ptr_add", "term_call_core_scalar_cmp_mem_option")
            && uop_modeled("ok_ptr_arith_checked", "term_call_core_scalar_cmp_mem_option")
            && uop_modeled("ok_usize_unchecked_sub_only", "term_call_core_scalar_cmp_mem_option")
            && uop_modeled("ok_zeroed_only", "term_call_core_scalar_cmp_mem_option")
            && get("ok_size_of_val_refs").unsafe_ops.is_empty()
            && get("ok_ptr_cast").unsafe_ops.is_empty()
            && get("ok_ptr_null_and_slice_from_raw_parts").unsafe_ops.is_empty()
            && get("ok_ptr_arith_wrapping").unsafe_ops.is_empty()
    );
    assert!(uop("ok_unreachable_unchecked", "term_goto_return_unreachable"));
    let (sb, eb) = ("core_slice_as_ptr_from_raw_parts", "term_call_external_crate");
    for (b, ns) in [
        (
            "term_call_generic_callee",
            "bad_open_gen_call bad_alias_gen_call bad_open_gen_wrap_ne bad_local_trait_gen",
        ),
        ("term_call_track_caller", "bad_ext_tc_call"),
        ("term_call_closure_or_fnptr", "bad_closure_call bad_closure_borrow_fn_call"),
        ("term_call_dyn_trait", "bad_dyn_call bad_dyn_fn_call"),
        ("term_call_extern_ffi", "bad_ext_ffi"),
        ("term_call_diverging_other_unsupported", "bad_ext_div bad_panic_fmt"),
        ("cast_transmute_and_box_as_raw_ptr", "bad_transmute"),
        (sb, "bad_from_raw bad_from_raw_mut bad_slice_as_ptr bad_slice_as_mut_ptr"),
        ("core_ptr_ops_unmodeled", "bad_ptr_dangling bad_nonnull_as_ptr"),
        ("std_atomics_and_threads", "bad_atomic bad_atomic_as_ptr"),
        (
            eb,
            "bad_size_of_opt_ptr bad_size_of_range bad_non_triv_resize bad_char_ord_cmp bad_char_ord_min bad_bool_ord_clamp bad_swap_ref",
        ),
        (
            eb,
            "bad_zeroed_vec bad_zeroed_opt_box bad_zeroed_tuple bad_size_of_val_range bad_size_of_val_ptr",
        ),
        (eb, "bad_opt_box_is_some bad_opt_vec_take bad_replace_non_owned"),
        (eb, "bad_slice_struct_ops bad_get_unchecked_bool_range bad_unit_clone"),
        (
            eb,
            "bad_slice_as_ptr_range bad_vec_as_ptr bad_maybe_uninit_assume_init_drop bad_maybe_uninit_ref_new",
        ),
        (eb, "bad_empty_ne bad_empty_ref_eq bad_empty_ref_ne bad_empty_lt"),
        (eb, "bad_empty_opt_is_none bad_replace_uninhabited_range"),
    ] {
        assert!(ns.split_whitespace().all(|n| has(&get(n).direct_blockers, b)), "{b}");
    }
    for n in [
        "bad_empty_ne",
        "bad_empty_ref_eq",
        "bad_empty_ref_ne",
        "bad_empty_lt",
        "bad_empty_opt_is_none",
        "bad_replace_uninhabited_range",
    ] {
        assert!(!get(n).transitive_admissible, "{n}: {:?}", get(n));
    }
    assert!("bad_atomic bad_atomic_as_ptr bad_nonnull_as_ptr ok_maybe_uninit_as_ptr bad_slice_as_ptr_range bad_vec_as_ptr ok_slice_from_raw_u8 ok_slice_from_raw_mut_u8 ok_slice_as_ptr_u8 ok_slice_as_mut_ptr_u8".split_whitespace().all(|n| !has(&get(n).direct_blockers, sb)));
    assert!(
        uop("ok_slice_from_raw_u8", "term_call_core_slice_ops")
            && uop("ok_slice_from_raw_mut_u8", "term_call_core_slice_ops")
            && get("ok_slice_as_ptr_u8").unsafe_ops.is_empty()
            && get("ok_slice_as_mut_ptr_u8").unsafe_ops.is_empty()
    );
    assert!(
        !has(&get("bad_atomic").direct_blockers, eb)
            && !has(&get("bad_atomic_as_ptr").direct_blockers, eb)
            && !has(&get("ok_ptr_cast_str").direct_blockers, "ty_mut_str_bare_str_nonusize_range")
    );
    assert!(
        !has(&get("bad_local_trait_gen").transitive_blockers, "term_call_intra_unresolved_callee")
            && get("bad_local_trait_gen").intra_crate_callees.is_empty()
    );
    let rs = x.lib(
        "#![feature(slice_ptr_get)] pub fn r(p: *const [u8]) -> *const u8 { p.as_ptr() }\n",
        &[],
    );
    let rb = &rs.functions[0].direct_blockers;
    assert!(has(rb, "core_ptr_ops_unmodeled") && !has(rb, sb));
    let uw = x.lib(
        "pub fn p_lit(x: u8) -> u8 { assert!(x != 0); x }\n\
         pub fn p_fmt(x: u8) -> u8 { assert!(x != 0, \"x={x}\"); x }\n",
        &[],
    );
    let p_lit = uw.functions.iter().find(|f| f.def_path.ends_with("p_lit")).unwrap();
    let p_fmt = uw.functions.iter().find(|f| f.def_path.ends_with("p_fmt")).unwrap();
    assert!(!has(&p_lit.direct_blockers, "term_call_diverging_other_unsupported"));
    assert!(has(&p_fmt.direct_blockers, "term_call_diverging_other_unsupported"));
    let xtrait = x.lib(
        "#![feature(fn_traits, unboxed_closures)]\n\
         pub fn ok_fn_via_fnmut(x: u8, y: u8) -> u8 {\n\
             let mut f = move |a: u8| a.wrapping_add(y);\n\
             core::ops::FnMut::call_mut(&mut f, (x,))\n\
         }\n\
         pub fn ok_fn_via_fnonce(x: u8, y: u8) -> u8 {\n\
             let f = move |a: u8| a.wrapping_add(y);\n\
             core::ops::FnOnce::call_once(f, (x,))\n\
         }\n\
         pub fn ok_fnmut_via_fnonce(x: u8, mut y: u8) -> u8 {\n\
             let f = move |a: u8| { y = y.wrapping_add(a); y };\n\
             core::ops::FnOnce::call_once(f, (x,))\n\
         }\n\
         pub fn bad_drop_once_shim(v: Vec<u8>) -> usize {\n\
             let f = move || v.len();\n\
             core::ops::FnOnce::call_once(f, ())\n\
         }\n",
        &["-Cpanic=abort"],
    );
    let xget = |n: &str| xtrait.functions.iter().find(|f| f.def_path.ends_with(n)).unwrap();
    for n in ["ok_fn_via_fnmut", "ok_fn_via_fnonce", "ok_fnmut_via_fnonce"] {
        assert!(xget(n).direct_blockers.is_empty(), "{n}: {:?}", xget(n));
        assert_eq!(xget(n).transitive_blockers, ["crate_gate_feature_flags"], "{n}: {:?}", xget(n));
        assert!(
            xget(n).intra_crate_callees.iter().any(|c| c.contains("{closure#")),
            "{n}: {:?}",
            xget(n).intra_crate_callees
        );
    }
    assert!(has(&xget("bad_drop_once_shim").direct_blockers, "term_call_closure_or_fnptr"));
}

#[test]
fn reborrow_opaque_cast_and_unsafe_binder_classification() {
    let x = Ctx::new("reborrow_binder");
    let reb_src = r#"
#![feature(reborrow)]
use core::marker::{CoerceShared, Reborrow};
pub struct MutWrap<'a>(pub &'a mut u32);
#[derive(Copy, Clone)]
pub struct ShrWrap<'a>(pub &'a u32);
impl Reborrow for MutWrap<'_> {}
impl<'a> CoerceShared<ShrWrap<'a>> for MutWrap<'a> {}
pub struct MutSlice<'a>(pub &'a mut [u8]);
#[derive(Copy, Clone)]
pub struct ShrSlice<'a>(pub &'a [u8]);
impl Reborrow for MutSlice<'_> {}
impl<'a> CoerceShared<ShrSlice<'a>> for MutSlice<'a> {}
pub fn direct_reborrow(mut x: u32) -> u32 {
    let m = MutWrap(&mut x);
    let m2: MutWrap<'_> = m;
    *m2.0 = 7;
    let s: ShrWrap<'_> = m;
    *s.0
}
pub fn reborrow_slice(s: &mut [u8]) -> usize {
    let m = MutSlice(s);
    let a: ShrSlice<'_> = m;
    let b: ShrSlice<'_> = m;
    a.0.len() + b.0.len()
}
"#;
    let (rep, rc) = x.scan(reb_src, true, &[LIB, "-Cpanic=abort"], &[]);
    assert_eq!(rc, 0);
    let rep = rep.unwrap();
    for name in ["direct_reborrow", "reborrow_slice"] {
        let f = rep
            .functions
            .iter()
            .find(|f| f.def_path == name || f.def_path.ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing fn {name}"));
        assert!(f.direct_blockers.is_empty(), "{name}: {:?}", f.direct_blockers);
    }

    // TAIT `OpaqueCast` projections are eliminated by `PostAnalysisNormalize`
    // before runtime MIR, so the normalized body carries no projection blocker.
    let tait_src = r#"
#![feature(type_alias_impl_trait)]
pub type MyOpaque = impl Copy;
#[define_opaque(MyOpaque)]
pub fn tait_erased(x: u32) -> u32 {
    let v: MyOpaque = (x, 1u32);
    let (a, b): (u32, u32) = v;
    a + b
}
"#;
    let (rep, rc) = x.scan(tait_src, true, &[LIB, "-Cpanic=abort"], &[]);
    assert_eq!(rc, 0);
    let rep = rep.unwrap();
    let f = rep.functions.iter().find(|f| f.def_path.ends_with("tait_erased")).unwrap();
    assert!(
        !has(&f.direct_blockers, "proj_subslice_opaquecast_subtype_unwrap_binder"),
        "tait_erased unexpectedly hit projection blocker: {:?}",
        f.direct_blockers
    );

    // `#![feature(unsafe_binders)]` (`WrapUnsafeBinder` / `UnwrapUnsafeBinder`)
    // remains fail-closed under both the rvalue and projection blockers.
    let ub_src = r#"
#![feature(unsafe_binders)]
use core::unsafe_binder::{unwrap_binder, wrap_binder};
pub fn binder_roundtrip(x: u32) -> u32 {
    let b: unsafe<'a> u32 = unsafe { wrap_binder!(x) };
    unsafe { unwrap_binder!(b) }
}
"#;
    let (rep, rc) = x.scan(ub_src, true, &[LIB, "-Cpanic=abort"], &[]);
    assert_eq!(rc, 0);
    let rep = rep.unwrap();
    let f = rep.functions.iter().find(|f| f.def_path.ends_with("binder_roundtrip")).unwrap();
    assert!(
        has(&f.direct_blockers, "rvalue_len_copy_for_deref_wrap_binder_reborrow_shallow_box"),
        "binder_roundtrip missing rvalue blocker: {:?}",
        f.direct_blockers
    );
    assert!(
        has(&f.direct_blockers, "proj_subslice_opaquecast_subtype_unwrap_binder"),
        "binder_roundtrip missing projection blocker: {:?}",
        f.direct_blockers
    );
}

#[test]
fn cell_ref_and_ref_mut_map_split_admitted_under_abort() {
    let x = Ctx::new("cell_map_split");
    let src = r#"
use core::cell::{Ref, RefMut};
pub fn ok_ref_split<'a>(r: Ref<'a, [u8]>, mid: usize) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, |s| s.split_at(mid))
}
pub fn ok_ref_mut_split<'a>(
    r: RefMut<'a, [u8]>,
    mid: usize,
) -> (RefMut<'a, [u8]>, RefMut<'a, [u8]>) {
    RefMut::map_split(r, |s| s.split_at_mut(mid))
}
pub fn bad_ref_map<'a>(r: Ref<'a, [u8]>, mid: usize) -> Ref<'a, [u8]> {
    Ref::map(r, |s| &s[..mid])
}
"#;
    let (rep, rc) = x.scan(src, true, &[LIB, "-Cpanic=abort"], &[]);
    assert_eq!(rc, 0);
    let rep = rep.unwrap();
    for name in ["ok_ref_split", "ok_ref_mut_split"] {
        let f = rep
            .functions
            .iter()
            .find(|f| f.def_path == name || f.def_path.ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing fn {name}"));
        assert!(f.direct_blockers.is_empty(), "{name}: {:?}", f.direct_blockers);
    }
    let bad = rep.functions.iter().find(|f| f.def_path.ends_with("bad_ref_map")).unwrap();
    assert!(
        has(&bad.direct_blockers, "term_call_external_crate"),
        "bad_ref_map must stay blocked: {:?}",
        bad.direct_blockers
    );
}

#[test]
fn reconcile_unsafe_fn_fnptr_option_and_generic_enums() {
    let x = Ctx::new("reconcile");
    let src = r#"
use core::cell::{Cell, UnsafeCell};
use core::marker::PhantomPinned;
use core::num::NonZero;

pub struct PlainPair { pub a: u8, pub b: u16 }
pub struct ImplHost;
impl ImplHost {
    pub unsafe fn read_ptr(p: *const u8) -> u8 { unsafe { *p } }
}
pub unsafe fn free_unsafe(p: *const u8) -> u8 { unsafe { *p } }
pub unsafe fn self_rec_unsafe(n: u32, p: *const u8) -> u8 {
    if n == 0 { unsafe { *p } } else { unsafe { self_rec_unsafe(n - 1, p) } }
}
pub fn ok_call_free_and_inherent_unsafe(p: *const u8) -> u8 {
    let a = unsafe { free_unsafe(p) };
    let b = unsafe { ImplHost::read_ptr(p) };
    a.wrapping_add(b)
}

pub trait UnsafeMethodTr { unsafe fn get(&self) -> u8; }
impl UnsafeMethodTr for u8 { unsafe fn get(&self) -> u8 { *self } }
pub unsafe trait UnsafeTr { fn val(&self) -> u8; }
unsafe impl UnsafeTr for u8 { fn val(&self) -> u8 { *self } }
pub fn bad_unsafe_trait_method_call(v: &u8) -> u8 { unsafe { <u8 as UnsafeMethodTr>::get(v) } }
pub fn bad_unsafe_trait_call(v: &u8) -> u8 { <u8 as UnsafeTr>::val(v) }
pub fn bad_unsafe_vtable_call(d: &dyn UnsafeMethodTr) -> u8 { unsafe { d.get() } }

fn inc(x: u8) -> u8 { x.wrapping_add(1) }
pub extern "C" fn c_inc(x: u8) -> u8 { x.wrapping_add(1) }
const INC_FN: fn(u8) -> u8 = inc;

pub fn ok_fnptr_reify_and_call(x: u8) -> u8 {
    let f: fn(u8) -> u8 = inc;
    f(x)
}
pub fn ok_fnptr_unsafe_widen_and_call(x: u8) -> u8 {
    let f: fn(u8) -> u8 = inc;
    let uf: unsafe fn(u8) -> u8 = f;
    unsafe { uf(x) }
}
pub fn ok_fnptr_const_call(x: u8) -> u8 { INC_FN(x) }
pub fn ok_fnptr_c_abi_call(f: extern "C" fn(u8) -> u8, x: u8) -> u8 { f(x) }
pub fn bad_fnptr_c_unwind_call(f: extern "C-unwind" fn(u8) -> u8, x: u8) -> u8 { f(x) }
pub fn bad_fnptr_variadic_call(f: unsafe extern "C" fn(u8, ...) -> u8, x: u8) -> u8 {
    unsafe { f(x) }
}
pub fn bad_fnptr_diverging_call(f: fn() -> !) -> ! { f() }
pub fn bad_closure_fn_ptr_coercion() -> fn(u8) -> u8 { |x| x }

pub struct OptAllOwned {
    pub a: Option<usize>,
    pub b: Option<bool>,
    pub c: Option<()>,
    pub d: Option<PlainPair>,
    pub e: Option<(u8, u16)>,
    pub f: Option<NonZero<u32>>,
    pub g: Option<char>,
    pub h: Option<f64>,
    pub i: Option<[u8; 4]>,
    pub j: Option<Option<u8>>,
    pub k: Option<fn(u8) -> u8>,
}
pub struct RawPtrWithOpt { pub p: *const u8, pub len: Option<usize> }
pub struct BadOptRefField<'a>(pub Option<&'a u8>);

pub fn ok_opt_all_owned_by_val(s: OptAllOwned) -> OptAllOwned { s }
pub fn ok_opt_struct_field_place(s: &OptAllOwned) -> usize {
    match s.a { Some(n) => n, None => 0 }
}
pub fn ok_opt_pair_field_place(s: &OptAllOwned) -> u8 {
    match &s.d { Some(p) => p.a, None => 0 }
}
pub fn ok_opt_raw_ptr_struct_field(w: &RawPtrWithOpt) -> usize {
    match w.len { Some(n) => n, None => 0 }
}
pub fn bad_opt_ref_struct_field<'a>(s: BadOptRefField<'a>) -> BadOptRefField<'a> { s }

pub enum GenEnum<T> { Some(T), None }
pub enum ConstEnum<const N: usize> { Buf([u8; N]), Empty }
pub enum BoolConstEnum<const F: bool> { A(u8), B }
pub enum CellEnum { A(Cell<u8>), B }
pub enum UnsafeCellEnum { A(UnsafeCell<u16>), B }
pub enum LtEnum<'a> { A(&'a u8), B }
pub enum LtMutEnum<'a> { A(&'a mut u8), B }
pub enum PinnedEnum { A(PhantomPinned), B }

pub fn ok_gen_enum(e: GenEnum<u32>) -> u32 {
    match e { GenEnum::Some(v) => v, GenEnum::None => 0 }
}
pub fn ok_gen_enum_construct(v: u32) -> GenEnum<u32> { GenEnum::Some(v) }
pub fn ok_const_enum(e: ConstEnum<4>) -> u8 {
    match e { ConstEnum::Buf(a) => a[0], ConstEnum::Empty => 0 }
}
pub fn ok_const_enum_construct(a: [u8; 4]) -> ConstEnum<4> { ConstEnum::Buf(a) }
pub fn ok_bool_const_enum(e: BoolConstEnum<true>) -> u8 {
    match e { BoolConstEnum::A(v) => v, BoolConstEnum::B => 0 }
}
pub fn ok_cell_enum(e: CellEnum) -> CellEnum { e }
pub fn ok_unsafe_cell_enum(e: UnsafeCellEnum) -> UnsafeCellEnum { e }
pub fn bad_open_gen_enum<T>(e: GenEnum<T>) -> GenEnum<T> { e }
pub fn ok_lt_enum<'a>(e: LtEnum<'a>) -> LtEnum<'a> { e }
pub fn bad_lt_mut_enum<'a>(e: LtMutEnum<'a>) -> LtMutEnum<'a> { e }
pub fn bad_pinned_enum(e: PinnedEnum) -> PinnedEnum { e }
"#;
    let rep = x.lib(src, &["-Cpanic=abort"]);
    assert!(!has(&rep.unit_level_blockers, CTFE_B), "{:?}", rep.unit_level_blockers);
    let get = |name: &str| {
        rep.functions
            .iter()
            .find(|f| f.def_path == name || f.def_path.ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing fn {name}"))
    };

    for ok in [
        "ok_call_free_and_inherent_unsafe",
        "self_rec_unsafe",
        "ok_fnptr_reify_and_call",
        "ok_fnptr_unsafe_widen_and_call",
        "ok_fnptr_const_call",
        "ok_fnptr_c_abi_call",
        "ok_opt_all_owned_by_val",
        "ok_opt_struct_field_place",
        "ok_opt_pair_field_place",
        "ok_opt_raw_ptr_struct_field",
        "ok_gen_enum",
        "ok_gen_enum_construct",
        "ok_const_enum",
        "ok_const_enum_construct",
        "ok_bool_const_enum",
        "ok_cell_enum",
        "ok_unsafe_cell_enum",
        "ok_lt_enum",
    ] {
        let f = get(ok);
        assert!(f.direct_blockers.is_empty(), "{ok} direct: {:?}", f.direct_blockers);
        assert!(f.transitive_admissible, "{ok} transitive: {:?}", f.transitive_blockers);
    }

    // Intra-crate `unsafe fn` calls keep `AssumedContract` unsafe-op
    // accounting.
    for ucaller in ["ok_call_free_and_inherent_unsafe", "ok_fnptr_unsafe_widen_and_call"] {
        assert!(
            get(ucaller).unsafe_ops.iter().any(|o| {
                o.construct_id == "term_call_intra_unsafe_fn_callee"
                    && o.op_class_id == anneal_corpus_scan::UnsafeOpClass::FfiExternUnsafeFn
                    && o.modeled_or_assumed
                        == anneal_corpus_scan::UnsafeSupportKind::AssumedContract
            }),
            "{ucaller} unsafe_ops: {:?}",
            get(ucaller).unsafe_ops
        );
    }

    for (name, blocker) in [
        ("bad_unsafe_trait_method_call", "item_unsafe_trait_or_impl"),
        ("bad_unsafe_trait_call", "item_unsafe_trait_or_impl"),
        ("bad_unsafe_vtable_call", "item_unsafe_trait_or_impl"),
        ("bad_unsafe_vtable_call", "term_call_dyn_trait"),
        ("bad_unsafe_vtable_call", "trait_objects_and_vtables"),
        ("bad_fnptr_c_unwind_call", "term_call_closure_or_fnptr"),
        ("bad_fnptr_variadic_call", "term_call_closure_or_fnptr"),
        ("bad_fnptr_diverging_call", "term_call_diverging_other_unsupported"),
        ("bad_closure_fn_ptr_coercion", "cast_fnptr_and_coercions"),
        ("bad_opt_ref_struct_field", "ty_enum_with_payload_or_uninhabited_or_overaligned"),
        ("bad_open_gen_enum", "ty_param_const_generic"),
        ("bad_open_gen_enum", "ty_enum_with_payload_or_uninhabited_or_overaligned"),
        ("bad_lt_mut_enum", "ty_enum_with_payload_or_uninhabited_or_overaligned"),
        ("bad_pinned_enum", "ty_enum_with_payload_or_uninhabited_or_overaligned"),
    ] {
        assert!(
            has(&get(name).direct_blockers, blocker),
            "{name} missing {blocker}: {:?}",
            get(name).direct_blockers
        );
    }
}

#[test]
fn decomposed_b_mixed_and_core_ptr_diagnostics() {
    let x = Ctx::new("decomp");
    let src = r#"
pub struct PlainPair { pub a: u8, pub b: u16 }
pub struct FlatRawPtr { pub p: *const u8, pub len: usize }
pub struct FlatRawPtrNestedData {
    pub p: *mut u16,
    pub meta: PlainPair,
    pub opt: Option<usize>,
}
pub struct NestedRawPtr(pub FlatRawPtr);
pub struct StructWithRef<'a>(pub &'a u8);

pub fn ok_ref_flat_tb_struct(s: &FlatRawPtr) -> usize { s.len }
pub fn ok_mut_ref_flat_tb_struct(s: &mut FlatRawPtrNestedData) -> usize {
    match s.opt { Some(n) => n, None => 0 }
}
pub fn ok_raw_ptr_flat_tb_struct(p: *const FlatRawPtr) -> *const FlatRawPtr { p }

pub fn bad_tb_mixed_vec_ptr(v: Vec<u8>, p: *const u8) -> (usize, *const u8) { (v.len(), p) }
pub fn bad_tb_mixed_box_tb_ref(b: Box<u8>, s: &FlatRawPtr) -> usize { (*b as usize) + s.len }

pub fn bad_ref_nested_raw_ptr_struct(s: &NestedRawPtr) -> usize { s.0.len }
pub fn bad_mut_ref_nested_raw_ptr_struct(s: &mut NestedRawPtr) -> usize { s.0.len }
pub fn bad_slice_of_raw_ptr_struct(s: &[FlatRawPtr]) -> usize { s.len() }

pub fn bad_mut_mut_ref<'a>(r: &'a mut &'a mut u8) -> u8 { **r }
pub fn bad_mut_ref_to_ref_struct<'a>(r: &'a mut StructWithRef<'a>) -> u8 { *r.0 }
pub fn bad_opt_mut_ref_in_pointee<'a>(r: &'a Option<&'a mut u8>) -> bool { r.is_none() }

pub fn bad_mut_ref_to_raw_ptr(r: &mut *const u8) -> *const u8 { *r }
pub fn bad_raw_ptr_to_raw_ptr(p: *mut *const u8) -> *mut *const u8 { p }
pub fn bad_opt_raw_ptr_in_pointee(r: &Option<*const u8>) -> bool { r.is_none() }

pub unsafe fn ok_ptr_read_opt_usize(p: *const Option<usize>) -> Option<usize> {
    unsafe { core::ptr::read(p) }
}
pub unsafe fn ok_ptr_read_opt_pair(p: *const Option<PlainPair>) -> Option<PlainPair> {
    unsafe { core::ptr::read(p) }
}
pub fn ok_ptr_null_pair() -> *const PlainPair { core::ptr::null() }
pub fn ok_ptr_slice_from_raw_u8(p: *const u8, n: usize) -> *const [u8] {
    core::ptr::slice_from_raw_parts(p, n)
}
pub unsafe fn ok_ptr_write_bytes_u8(p: *mut u8, n: usize) {
    unsafe { core::ptr::write_bytes(p, 0, n) }
}

pub unsafe fn bad_ptr_missing_read_volatile(p: *const u8) -> u8 {
    unsafe { core::ptr::read_volatile(p) }
}
pub fn bad_ptr_missing_dangling() -> *const u8 { core::ptr::dangling() }

pub unsafe fn bad_ptr_read_box(p: *const Box<u8>) -> Box<u8> { unsafe { core::ptr::read(p) } }
pub unsafe fn bad_ptr_read_ref<'a>(p: *const &'a u8) -> &'a u8 { unsafe { core::ptr::read(p) } }
pub unsafe fn bad_ptr_read_raw_struct(p: *const FlatRawPtr) -> FlatRawPtr {
    unsafe { core::ptr::read(p) }
}
pub fn bad_ptr_null_ptr() -> *const *const u8 { core::ptr::null() }
pub unsafe fn bad_ptr_add_ptr_to_ptr(p: *const *const u8) -> *const *const u8 {
    unsafe { p.add(1) }
}
pub fn bad_ptr_slice_from_raw_pair(p: *const PlainPair, n: usize) -> *const [PlainPair] {
    core::ptr::slice_from_raw_parts(p, n)
}
"#;
    let rep = x.lib(src, &["-Cpanic=abort"]);
    let get = |name: &str| {
        rep.functions
            .iter()
            .find(|f| f.def_path == name || f.def_path.ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing fn {name}"))
    };

    assert!(
        rep.functions.iter().all(|f| !has(&f.direct_blockers, "ty_nested_refs_ptrs_mixed_body")),
        "composite parent ty_nested_refs_ptrs_mixed_body must never be emitted directly"
    );

    for ok in [
        "ok_ref_flat_tb_struct",
        "ok_mut_ref_flat_tb_struct",
        "ok_raw_ptr_flat_tb_struct",
        "ok_ptr_read_opt_usize",
        "ok_ptr_read_opt_pair",
        "ok_ptr_null_pair",
        "ok_ptr_slice_from_raw_u8",
        "ok_ptr_write_bytes_u8",
    ] {
        let f = get(ok);
        assert!(f.direct_blockers.is_empty(), "{ok}: {:?}", f.direct_blockers);
        assert!(f.transitive_admissible, "{ok}: {:?}", f.transitive_blockers);
    }

    let b_heap = "tb_mixed_heap_handle_raw_ptr";
    let b_raw_st = "ty_ref_to_raw_ptr_struct";
    let b_ref = "ty_nested_ref_or_ref_in_pointee";
    let b_p2p = "ty_ptr_to_ptr";
    let all_four = [b_heap, b_raw_st, b_ref, b_p2p];

    for (want, names) in [
        (b_heap, &["bad_tb_mixed_vec_ptr", "bad_tb_mixed_box_tb_ref"][..]),
        (
            b_raw_st,
            &[
                "bad_ref_nested_raw_ptr_struct",
                "bad_mut_ref_nested_raw_ptr_struct",
                "bad_slice_of_raw_ptr_struct",
            ],
        ),
        (b_ref, &["bad_mut_mut_ref", "bad_mut_ref_to_ref_struct", "bad_opt_mut_ref_in_pointee"]),
        (
            b_p2p,
            &["bad_mut_ref_to_raw_ptr", "bad_raw_ptr_to_raw_ptr", "bad_opt_raw_ptr_in_pointee"],
        ),
    ] {
        for n in names {
            let blks = &get(n).direct_blockers;
            assert!(has(blks, want), "{n} missing {want}: {blks:?}");
            for other in all_four {
                if other != want {
                    assert!(!has(blks, other), "{n} unexpectedly emitted {other}: {blks:?}");
                }
            }
        }
    }

    for n in ["bad_ptr_missing_read_volatile", "bad_ptr_missing_dangling"] {
        let blks = &get(n).direct_blockers;
        assert!(has(blks, "core_ptr_ops_unmodeled"), "{n}: {blks:?}");
        assert!(!has(blks, "core_ptr_unsupported_pointee"), "{n}: {blks:?}");
    }

    for n in [
        "bad_ptr_read_box",
        "bad_ptr_read_ref",
        "bad_ptr_read_raw_struct",
        "bad_ptr_null_ptr",
        "bad_ptr_add_ptr_to_ptr",
        "bad_ptr_slice_from_raw_pair",
    ] {
        let blks = &get(n).direct_blockers;
        assert!(has(blks, "core_ptr_unsupported_pointee"), "{n}: {blks:?}");
        assert!(!has(blks, "core_ptr_ops_unmodeled"), "{n}: {blks:?}");
    }
}
