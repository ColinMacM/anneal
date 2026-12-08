-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import TrustedBoundary.Types

/-!
# `TrustedBoundary.Preflight`

Phase 1 syntactic header/source preflight and Phase 1b `spec-preflight` for
`TrustedBoundary`.
-/

open Lean

namespace TrustedBoundary

/-! ## Phase 1: syntactic header and source preflight -/

/-- Lists the module header syntax kinds permitted in source files.
`moduleTk`, `public`, and `all` are permitted syntactically so `inspectSource`,
`inspectHeader`, and `validateTargetImports` can enforce role-scoped module and
import-modifier policies (`meta` remains excluded at the syntax-kind level). -/
def allowedHeaderKinds : List Name := [
  ``Parser.Module.header, ``Parser.Module.moduleTk, ``Parser.Module.prelude,
  ``Parser.Module.import, ``Parser.Module.public, ``Parser.Module.all]

/-- Lists the top-level command syntax kinds permitted in source files.
Commands such as `#eval`, `#check`, `macro`, `syntax`, `elab`, `notation`,
`infix`, `initialize`, `set_option`, and `axiom` are excluded. -/
def allowedCommandKinds : List Name := [
  ``Parser.Command.declaration, ``Parser.Command.namespace,
  ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.universe,
  ``Parser.Command.variable, ``Parser.Command.open, ``Parser.Command.export,
  ``Parser.Command.mutual, ``Parser.Command.in, ``Parser.Command.attribute,
  ``Parser.Command.moduleDoc]

/-- Lists the declaration syntax kinds permitted inside
`Parser.Command.declaration`. The `axiom`, `example`, and `coinductive` kinds
are excluded. -/
def allowedDeclarationKinds : List Name := [
  ``Parser.Command.abbrev, ``Parser.Command.definition,
  ``Parser.Command.theorem, ``Parser.Command.opaque,
  ``Parser.Command.instance, ``Parser.Command.inductive,
  ``Parser.Command.classInductive, ``Parser.Command.structure]

/-- Lists the command and declaration structural sub-node kinds permitted in
source files. The list excludes `unsafe`, `partial`, `meta`, `nonrec`,
`openScoped`, `derivingClass`, `computedFields`, and termination or fixpoint
clauses (`terminationBy`, `decreasingBy`, `partialFixpoint`,
`coinductiveFixpoint`, and `inductiveFixpoint`). -/
def allowedCommandSyntaxKinds : List Name := [
  ``Parser.Command.declModifiers, ``Parser.Command.declId,
  ``Parser.Command.declSig, ``Parser.Command.optDeclSig,
  ``Parser.Command.declValSimple, ``Parser.Command.declValEqns,
  ``Parser.Command.whereStructInst, ``Parser.Command.docComment,
  ``Parser.Command.private, ``Parser.Command.protected,
  ``Parser.Command.public, ``Parser.Command.noncomputable,
  ``Parser.Command.openSimple,
  ``Parser.Command.sectionHeader, ``Parser.Command.eraseAttr,
  ``Parser.Command.ctor, ``Parser.Command.optDeriving,
  ``Parser.Command.optDefDeriving, ``Parser.Command.classTk,
  ``Parser.Command.structureTk, ``Parser.Command.extends,
  ``Parser.Command.structCtor, ``Parser.Command.structFields,
  ``Parser.Command.structSimpleBinder, ``Parser.Command.structExplicitBinder,
  ``Parser.Command.structImplicitBinder, ``Parser.Command.structInstBinder,
  ``Parser.Command.structParent, ``Parser.Termination.suffix,
  ``Lean.binderIdent, ``Lean.explicitBinders,
  ``Lean.bracketedExplicitBinders, ``Lean.unbracketedExplicitBinders]

/-- Lists the pure term, binder, pattern-matching, structure-instance, literal,
and attribute-application syntax kinds permitted in both `Trusted` and `theory/`
modules. The list excludes `byTactic` (permitted only in `theory/`), `sorry`,
`unsafe`, `byElab`, `includeStr`, `set_option`, `scoped` and `local` attribute
kinds, `do` notation, string interpolation, quotations, and reflection macros
(`decl_name%`, `with_decl_name%`, and `private_decl%`). -/
def allowedTermSyntaxKinds : List Name := [
  ``Parser.Term.anonymousCtor, ``Parser.Term.app, ``Parser.Term.arrow,
  ``Parser.Term.attrInstance, ``Parser.Term.attrKind,
  ``Parser.Term.attributes, ``Parser.Term.basicFun,
  ``Parser.Term.binderDefault, ``Parser.Term.cdot, ``Parser.Term.dotIdent,
  ``Parser.Term.explicit, ``Parser.Term.explicitBinder,
  ``Parser.Term.forall, ``Parser.Term.fromTerm, ``Parser.Term.fun,
  ``Parser.Term.have, `Lean.Parser.Term.haveDecl, `Lean.Parser.Term.haveId,
  `Lean.Parser.Term.haveIdDecl, `Lean.Parser.Term.haveIdLhs, ``Parser.Term.hole,
  ``Parser.Term.hygienicLParen, ``Parser.Term.implicitBinder,
  ``Parser.Term.instBinder, ``Parser.Term.let, ``Parser.Term.letConfig,
  ``Parser.Term.letDecl, ``Parser.Term.letId, ``Parser.Term.letIdDecl,
  ``Parser.Term.letPatDecl, ``Parser.Term.match, ``Parser.Term.matchAlt,
  ``Parser.Term.matchAlts, ``Parser.Term.matchAltsWhereDecls,
  ``Parser.Term.matchDiscr, ``Parser.Term.namedArgument,
  ``Parser.Term.nomatch, ``Parser.Term.optEllipsis, ``Parser.Term.paren,
  ``Parser.Term.proj, ``Parser.Term.prop, ``Parser.Term.show,
  ``Parser.Term.sort, ``Parser.Term.strictImplicitBinder,
  ``Parser.Term.structInst, ``Parser.Term.structInstField,
  ``Parser.Term.structInstFieldDef, ``Parser.Term.structInstFieldEqns,
  ``Parser.Term.structInstFields, ``Parser.Term.structInstLVal,
  ``Parser.Term.subst, ``Parser.Term.syntheticHole, ``Parser.Term.tuple,
  ``Parser.Term.type, ``Parser.Term.typeAscription, ``Parser.Term.typeSpec,
  ``Parser.Attr.simple, ``Parser.Attr.instance, `Lean.Parser.Attr.simp,
  `fieldIdx, `group, `hygieneInfo, `num, `str, `char, `scientific]

/-- Lists the standard `Init.*` notation syntax kinds admitted from the
authenticated foundation parser environment. -/
def allowedNotationSyntaxKinds : List Name := [
  `term!_, `termIfThenElse, `termDepIfThenElse, `«term[_]»,
  `«term_&&_», `«term_||_», `«term_+_», `«term_-_», `«term_*_»,
  `«term_::_», `«term_++_», `«term_<_», `«term_≤_», `«term_>_»,
  `«term_≥_», `«term_==_», `«term_!=_», `«term_=_», `«term_≠_»,
  `«term__[_]_?», `«term_×_», `«term_↔_», `«term_∈_», `«term_∧_»,
  `«term_∨_», `«term¬_», `«term∃_,_», `«term‹_›», `Lean.cdot, `Lean.cdotTk]

/-- Lists the tactic syntax kinds permitted only in `SourceRole.theory`
(`theory/` and `correspondence/`) modules. `Trusted` modules are tactic-free
(`byTactic` is excluded from `allowedTrustedSyntaxKinds`). Even in `theory/`,
the list excludes effectful or trust-bypassing tactics (`native_decide`,
`decide!`, `bv_decide`, `rfl'`, `sorry`, `run_tac`, `sleep`, `dbg_trace`,
`unhygienic`, and `grind`) and tactic configuration items such as `+native` and
`+kernel`, which parse as `Parser.Tactic.configItem`. -/
def allowedTheoryTacticKinds : List Name := [
  ``Parser.Term.byTactic, ``Parser.Term.binderTactic,
  `Lean.Parser.Tactic.apply, `Lean.Parser.Tactic.cases,
  `Lean.Parser.Tactic.change, `Lean.Parser.Tactic.constructor,
  `Lean.Parser.Tactic.decide, `Lean.Parser.Tactic.dsimp,
  `Lean.Parser.Tactic.elimTarget, `Lean.Parser.Tactic.exact,
  `Lean.Parser.Tactic.first, `Lean.Parser.Tactic.induction,
  `Lean.Parser.Tactic.inductionAlt, `Lean.Parser.Tactic.inductionAltLHS,
  `Lean.Parser.Tactic.inductionAlts, `Lean.Parser.Tactic.injection,
  `Lean.Parser.Tactic.intro, `Lean.Parser.Tactic.left,
  `Lean.Parser.Tactic.location, `Lean.Parser.Tactic.locationHyp,
  `Lean.Parser.Tactic.optConfig, `Lean.Parser.Tactic.paren,
  `Lean.Parser.Tactic.refine, `Lean.Parser.Tactic.revert,
  `Lean.Parser.Tactic.right, `Lean.Parser.Tactic.rwRule,
  `Lean.Parser.Tactic.rwRuleSeq, `Lean.Parser.Tactic.rwSeq,
  `Lean.Parser.Tactic.simp, `Lean.Parser.Tactic.simpLemma,
  `Lean.Parser.Tactic.subst, `Lean.Parser.Tactic.tacticHave__,
  `Lean.Parser.Tactic.tacticLet__, `Lean.Parser.Tactic.«tacticNomatch_,,»,
  `Lean.Parser.Tactic.tacticRepeat_, `Lean.Parser.Tactic.tacticRfl,
  `Lean.Parser.Tactic.tacticSeq, `Lean.Parser.Tactic.tacticSeq1Indented,
  `Lean.Parser.Tactic.«tactic_<;>_», `Lean.Parser.Tactic.unfold,
  `tacticFunext___]

/-- Defines the syntax node kinds permitted in `SourceRole.trusted` (`trusted/`)
modules: pure declarations, types, and term-mode proofs only. -/
def allowedTrustedSyntaxKinds : NameSet :=
  .ofList <|
    allowedHeaderKinds ++
    allowedCommandKinds ++
    allowedDeclarationKinds ++
    allowedCommandSyntaxKinds ++
    allowedTermSyntaxKinds ++
    allowedNotationSyntaxKinds

/-- Defines the syntax node kinds permitted in `SourceRole.theory` (`theory/`
and `correspondence/`) modules (`allowedTrustedSyntaxKinds` extended with
`allowedTheoryTacticKinds`). -/
def allowedTheorySyntaxKinds : NameSet :=
  allowedTrustedSyntaxKinds ++ .ofList allowedTheoryTacticKinds

namespace SourceRole

/-- Return the closed `SyntaxNodeKind` allowlist for a repository source
module's role. -/
def allowedSyntaxKinds : SourceRole → NameSet
  | .trusted _ => allowedTrustedSyntaxKinds
  | .theory => allowedTheorySyntaxKinds

/-- Render the optional `"trustTier"` JSON wire value for a source module. -/
def renderTier? : SourceRole → Option String
  | .trusted tier => some tier.render
  | .theory => none

end SourceRole

/-- Lists the attributes permitted on declarations. Compiler-override and
metaprogramming attributes (such as `extern`, `implemented_by`, `csimp`, `init`,
`macro`, and `elab_as_elim`) are excluded. `expose` controls Lean 4 `module`
interface visibility only and introduces no compiler override or side effect. -/
def allowedAttributeNames : List Name :=
  [`simp, `instance, `reducible, `semireducible, `irreducible, `expose]

/-- Return `true` iff `moduleName` belongs to the bundled `Anneal` theory
namespace (`Anneal` or `Anneal.*`). -/
def isAnnealModuleName (moduleName : Name) : Bool :=
  moduleName == `Anneal || moduleName.getRoot == `Anneal

/-- Lists foundation modules whose internal definitions a `theory/` module may
open via `import all` in Lean 4 `module` mode.

Confined strictly to `Init.Data.Nat.Bitwise.Basic` because Lean's foundation
keeps `Nat.bitwise`, `Nat.land`, `Nat.lor`, and `Nat.xor` unexposed in `module`
mode; `Anneal.NatBitwise` opens that single module to prove public unfolding
bridges while keeping `Trusted` and all other imports closed. -/
def allowedTheoryImportAllModules : List Name :=
  [`Init.Data.Nat.Bitwise.Basic]

/-- Constants that a `theory/` declaration may make locally semireducible
with `attribute [local semireducible] _root_.<c> in <decl>`
(`matchLocalSemireducibleIn?`). The list is closed and holds resolved global
names.

`Nat.bitwise` is `@[irreducible]` in Lean's foundation. Its generated unfolding
lemma (`Nat.bitwise.eq_def`) goes through `WellFounded.Nat.fix_eq`, which uses
`funext` and therefore `Quot.sound`. An axiom-free proof of the unfolding can
instead use `WellFounded.Nat.fix` with a pointwise congruence argument, but it
has to see that `Nat.bitwise f n m` is definitionally
`Nat.bitwise._unary f ⟨n, m⟩`, which the elaborator refuses for an
irreducible constant. Lean accepts a reducibility override on an imported
constant only as a `local` attribute.

Why this exception cannot weaken any guarantee:
- Reducibility is an elaborator hint. The kernel ignores it and checks every
  declaration by full definitional unfolding, so a reducibility override can
  make an elaboration succeed or fail but cannot make the kernel accept a term
  it would otherwise reject.
- A `local` attribute is not exported to the `.olean`: it applies only to the
  single declaration after `in`, and nothing downstream sees it.
- Pass 1 replays every compiled declaration through the kernel and checks its
  axioms, independently of how it was elaborated.
- Only `semireducible`, only `local`, and only one allowlisted constant are
  admitted. Other attributes stay banned because they can change what a
  *statement* means rather than only how it elaborates: `local instance`
  changes which instance a statement's typeclass arguments resolve to, and
  `local simp`, `scoped` attributes, or `local notation` change what later
  syntax denotes. A reducibility change cannot alter the elaborated statement
  of the declaration it is attached to without the kernel rechecking it.

The constant must be spelled `_root_.<c>`, which resolves to exactly `<c>`
whatever namespaces are open or current. As defense in depth, no `theory/`
module may declare a constant whose name ends with an allowlisted name: the
preflight checks declaration names, constructors, structure fields, and
parent projections (`declaresLocalSemireducibleShadow`), and Pass 1 checks
every compiled constant (`validateRepoConstant`). Even a successful
shadowing trick would only make some other constant locally semireducible in
one declaration, which by the argument above is harmless.

Only Pass 1 enables the exception (`"allowLocalSemireducible"` on the
`"preflight"` request), and only for theory-role sources, so `Trusted`
modules and Pass 2 `correspondence/` sources never get it. -/
def localSemireducibleAllowlist : List Name := [`Nat.bitwise]

/-- Match the arguments `args` of a `Parser.Command.in` node against exactly
`attribute [local semireducible] _root_.<c> in <decl>`, where `<c>` is in
`localSemireducibleAllowlist` and `<decl>` is a `theorem` or `def` declaration
with no `@[...]` attributes (other modifiers that the ordinary checks admit,
such as a doc comment or `private`, are allowed). Returns `(c, decl)` on a
match.

Everything else is rejected by the ordinary checks: more than one attribute or
identifier, any attribute other than `semireducible`, the `scoped` kind, an
unqualified or relatively qualified identifier, a chained `in`, and every
other declaration kind. -/
def matchLocalSemireducibleIn? (args : Array Syntax) :
    Option (Name × Syntax) := do
  guard (args.size == 3)
  let lhs := args[0]!
  guard (lhs.isOfKind ``Parser.Command.attribute && lhs.getArgs.size == 5)
  let items := lhs[2].getArgs
  guard (items.size == 1)
  let inst := items[0]!
  guard (inst.isOfKind ``Parser.Term.attrInstance && inst.getArgs.size == 2)
  let kind := inst[0]
  guard (kind.isOfKind ``Parser.Term.attrKind && kind.getArgs.size == 1)
  let kindOpt := kind[0]
  guard (kindOpt.isOfKind nullKind && kindOpt.getArgs.size == 1 &&
    kindOpt[0].isOfKind ``Parser.Term.local)
  let attr := inst[1]
  guard (attr.isOfKind ``Parser.Attr.simple && attr.getArgs.size == 2 &&
    attr[0].isIdent && attr[0].getId == `semireducible &&
    attr[1].isOfKind nullKind && attr[1].getArgs.isEmpty)
  let ids := lhs[4].getArgs
  guard (ids.size == 1 && ids[0]!.isIdent)
  let raw := ids[0]!.getId
  guard (!raw.hasMacroScopes && raw != rootNamespace &&
    rootNamespace.isPrefixOf raw)
  let c := raw.replacePrefix rootNamespace .anonymous
  guard (localSemireducibleAllowlist.contains c)
  let decl := args[2]!
  guard (decl.isOfKind ``Parser.Command.declaration && decl.getArgs.size == 2)
  guard ([``Parser.Command.theorem, ``Parser.Command.definition].contains
    decl[1].getKind)
  -- No `@[instance]`, `@[simp]`, or other attributes on the declaration.
  guard (decl[0].isOfKind ``Parser.Command.declModifiers &&
    decl[0].getArgs.size > 1 && decl[0][1].isNone)
  return (c, decl)

/-- Term, tactic, and macro syntax kinds carrying elaboration/compile-time
I/O or debug side effects, rejected explicitly in both Pass-1 `"preflight"`
and `"spec-preflight"`. -/
def forbiddenPureTermKinds : NameSet := .ofList [
  ``Lean.includeStr,
  `Lean.Parser.Term.dbgTrace, `Lean.Parser.Term.idbg,
  `Lean.Parser.Term.doDbgTrace, `Lean.Parser.Term.doIdbg,
  `Lean.Parser.Tactic.dbgTrace, `termPrintln!__]

/-- Pure-signature debug, pointer-identity/reference-count inspection,
dynamic-library loading, and file-embedding identifiers rejected explicitly in
both Pass-1 `"preflight"` and `"spec-preflight"`, closing `Init/Util.lean`'s
`lean_dbg_*` and `lean_ptr_addr`/`lean_is_exclusive_obj` externs (`withPtrAddr`,
`withPtrEq`, `withPtrEqDecEq`), `Lean.LoadDynlib` / `loadDynlib` / `loadPlugin`,
and `includeStr`. -/
def forbiddenPureIdentifiers : List Name := [
  `dbgTrace, `dbgTraceVal, `dbgTraceIfShared,
  `dbgStackTrace, `dbgStackTraceIf, `dbgSleep,
  `lean_dbg_trace, `lean_dbg_trace_if_shared,
  `lean_dbg_stack_trace, `lean_dbg_sleep,
  `withPtrAddr, `withPtrEq, `withPtrEqDecEq,
  `ptrAddrUnsafe, `withPtrAddrUnsafe, `withPtrEqUnsafe,
  `ptrEq, `ptrEqList, `isExclusiveUnsafe,
  `lean_ptr_addr, `lean_is_exclusive_obj,
  `loadDynlib, `loadPlugin,
  `lean_load_dynlib, `lean_load_plugin,
  `lean_dynlib_load, `lean_dynlib_get, `lean_dynlib_symbol_run_as_init,
  `includeStr]

/-- Exact `System.Platform` declarations admitted in target specifications. -/
def allowedSystemPlatformDecls : List Name := [
  `System.Platform.numBits,
  `System.Platform.getNumBits,
  `System.Platform.numBits_eq]

/-- Root namespaces forbidden in pure source preflight and specifications (`IO`,
`BaseIO`, `EIO`, `EST`, `ST`, `Task`, `System`, `Lake`, plus `Lean` in
specifications). -/
def forbiddenPureRootNamespaces : List Name := [
  `Lake, `IO, `BaseIO, `EIO, `EST, `ST, `Task, `System]

/-- Sub-namespaces exposing filesystem, system, UV event-loop, dynamic
library loading, or metaprogramming/syntax construction primitives beneath
otherwise-admitted roots (`Init`, `Std`, `Lean`). -/
def forbiddenSysUvPrefixes : List Name := [
  `Init.System, `Init.Dynamic, `Dynamic, `TypeName, `TypeNameData,
  `Std.Internal.UV, `Internal.UV, `Std.Async, `Std.Http, `Std.Sync,
  `Std.Net, `Std.Time,
  `Lean.LoadDynlib, `Lean.loadDynlib, `Lean.loadPlugin, `Lean.Dynlib,
  `Dynlib,
  `Lean.Syntax, `Lean.TSyntax, `Lean.TSyntaxArray, `Lean.SourceInfo,
  `Lean.SyntaxNodeKind, `Lean.mkAtom, `Lean.mkIdent, `Lean.mkNode,
  `Lean.mkCIdent, `Lean.mkCIdentFrom, `Lean.mkNullNode,
  `Lean.Name, `Lean.NameMap, `Lean.NameSet,
  `Lean.Macro, `Lean.Elab, `Lean.Meta, `Lean.Core, `Lean.Parser,
  `Lean.Environment, `Lean.Compiler, `Lean.Internal,
  `Lean.ConstantInfo, `Lean.Expr, `Lean.Level, `Lean.Exception, `Lean.Eval,
  `Lean.MonadEnv, `Lean.EnvExtension, `Lean.SimplePersistentEnvExtension,
  `Lean.PersistentEnvExtension, `Lean.ScopedEnvExtension,
  `Lean.AttributeImpl, `Lean.registerBuiltinAttribute]

/-- Strip all leading `_root_` prefixes from `n`. -/
partial def stripLeadingRootPrefix (n : Name) : Name :=
  if n == rootNamespace then .anonymous
  else if rootNamespace.isPrefixOf n then
    stripLeadingRootPrefix (n.replacePrefix rootNamespace .anonymous)
  else n

/-- Strip one leading `_private.<module>.<idx>` prefix (for any `Nat` index,
matching `CanonicalArena::parts_without_private` in `ndjson_comparator.rs`). -/
def stripOnePrivatePrefix (n : Name) : Name :=
  let rec go : Name → Option Name
    | .anonymous => none
    | .num p idx =>
      match go p with
      | some rest => some (.num rest idx)
      | none =>
        if p.getRoot == privateHeader then some .anonymous
        else none
    | .str p seg =>
      match go p with
      | some rest => some (.str rest seg)
      | none => none
  (go n).getD n

/-- Iteratively strip arbitrary leading `_root_` and `_private.<module>.<idx>`
prefixes from `n` until reaching a fixpoint (matching
`CanonicalArena::user_parts` in `ndjson_comparator.rs`). -/
partial def stripRootAndPrivatePrefixes (n : Name) : Name :=
  let s := stripLeadingRootPrefix n
  let p := stripOnePrivatePrefix (privateToUserName s)
  if p == s then s
  else stripRootAndPrivatePrefixes p

/-- Return `true` when any string component of `id` contains `'!'` (blocking
panicking partial helpers such as `head!`, `get!`, `getElem!`, `back!`,
`getLast!`, `tail!`, `get!Internal`, etc.). -/
def hasBangComponent (id : Name) : Bool :=
  id.components.any fun
    | .str .anonymous seg => seg.contains '!'
    | _ => false

/-- Runtime panic primitives and panicking helpers rejected in repository
source preflight (`"preflight"` and `"correspondence-preflight"`) and compiled
repository `.olean` audits (`"audit"` and `"correspondence-audit"`). Kept
separate from `forbiddenPureIdentifiers` because
`isForbiddenSpecTransitiveConst` walks `Init`/`Std` foundation helpers
transitively, where `deriving Repr` in target specifications legitimately
reaches `Init.Data.String` internals referencing `panicWithPosWithDecl`. -/
def forbiddenRepoPanicIdentifiers : List Name := [
  `panic, `panicCore, `panicWithPos, `panicWithPosWithDecl,
  `outOfBounds, `mkPanicMessage, `mkPanicMessageWithDecl,
  `String.Pos.sliceOrPanic, `String.Slice.Pos.sliceOrPanic]

/-- Return `true` when `n` (ignoring `_root_` and `_private` prefixes) names a
panic primitive in `forbiddenRepoPanicIdentifiers`, a `.sliceOrPanic` helper,
or any `'!'`-containing helper (`hasBangComponent`, such as `GetElem?.getElem!`,
`List.head!`, or `Option.get!`). -/
def isForbiddenRepoPanicRef (n : Name) : Bool :=
  let u := stripRootAndPrivatePrefixes n
  forbiddenRepoPanicIdentifiers.contains u ||
    hasBangComponent u ||
    u.components.any fun
      | .str .anonymous seg => seg == "sliceOrPanic"
      | _ => false

/-- Return `true` when `n` contains any empty `Name.str _ ""` component. -/
def hasEmptyStrComponent : Name → Bool
  | .anonymous => false
  | .str p s => s.isEmpty || hasEmptyStrComponent p
  | .num p _ => hasEmptyStrComponent p

/-- Return `true` when normalized constant or alias name `u` (after
`stripRootAndPrivatePrefixes`) is empty, embeds an empty `Name.str` component,
retains a malformed `_private` prefix without a numeric module separator, or
embeds a non-leading `_root_` component. -/
def hasMalformedRootOrPrivate (u : Name) : Bool :=
  u.isAnonymous || hasEmptyStrComponent u || isPrivateName u ||
    u.getRoot == privateHeader || u.components.any (· == rootNamespace)

/-- Return `true` when `n` (ignoring `_root_` and `_private` prefixes) names
`autoParam` (matching `CanonicalArena::is_auto_param_const`). -/
def isAutoParamConst (n : Name) : Bool :=
  stripRootAndPrivatePrefixes n == ``autoParam

/-- Return `true` when `n` (ignoring `_root_`) matches or is nested beneath a
forbidden I/O, `Init.System.*`, `Std.Internal.UV.*`, `Lean.LoadDynlib`, or
effectful root namespace. -/
def isForbiddenPureNamespace (n : Name) (banLeanRoot : Bool := false) : Bool :=
  let u := stripLeadingRootPrefix n
  let r := u.getRoot
  forbiddenPureRootNamespaces.contains r ||
    (banLeanRoot && r == `Lean) ||
    forbiddenSysUvPrefixes.any fun pre => u == pre || pre.isPrefixOf u

/-- Return `true` when imported module `m` belongs to `Lean.*`, `Lake.*`,
`Init.System.*`, `Init.Meta.*`, `Init.Dynamic.*`, `Std`, `Std.Internal`,
`Std.Async.*`, `Std.Http.*`, `Std.Sync.*`, `Std.Net.*`, `Std.Time.*`, or
`Std.Internal.UV.*`. -/
def isForbiddenPureImport (m : Name) : Bool :=
  let r := m.getRoot
  r == `Lean || r == `Lake ||
    m == `Init.System || (`Init.System).isPrefixOf m ||
    m == `Std.Internal.UV || (`Std.Internal.UV).isPrefixOf m ||
    m == `Init.Meta || (`Init.Meta).isPrefixOf m ||
    m == `Std || m == `Std.Internal ||
    m == `Std.Async || (`Std.Async).isPrefixOf m ||
    m == `Std.Http || (`Std.Http).isPrefixOf m ||
    m == `Std.Sync || (`Std.Sync).isPrefixOf m ||
    m == `Init.Dynamic || (`Init.Dynamic).isPrefixOf m ||
    m == `Std.Net || (`Std.Net).isPrefixOf m ||
    m == `Std.Time || (`Std.Time).isPrefixOf m

/-- Return `true` when a transitive sysroot library module `m` exposes `Lean.*`,
`Lake.*`, `Std` umbrella, `Std.Internal` umbrella, `Std.Internal.UV.*`,
`Std.Async.*`, `Std.Http.*`, `Std.Sync.*`, `Std.Net.*`, or `Std.Time.*`.
(`Init.System.*`, `Init.Meta.*`, and `Init.Dynamic.*` are excluded from this
transitive check because `Init` and `Init.Data.*` / `Std.Data.*` reach them
via pure helpers, whereas `isForbiddenPureImport` blocks direct imports and
`forbiddenSysUvPrefixes` blocks references.) -/
def isForbiddenTransitiveLibrary (m : Name) : Bool :=
  !(m == `Init.System || (`Init.System).isPrefixOf m ||
    m == `Init.Dynamic || (`Init.Dynamic).isPrefixOf m ||
    m == `Init.Meta || (`Init.Meta).isPrefixOf m) &&
    isForbiddenPureImport m

/-- Top-level namespaces reserved for the Lean kernel and standard library.
Non-sysroot modules cannot declare definitions or arbitrary theorems under
these roots because Lean's C++ kernel accelerates primitives such as `Nat.gcd`,
`Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, and
`String.ofList` by name; shadowing an unimported kernel-accelerated name can
prove `False` with zero axioms or trigger ill-typed kernel WHNF reduction. -/
def reservedKernelRoots : List Name :=
  [`Nat, `String, `Char, `Bool, `Int, `Int8, `Int16, `Int32, `Int64, `ISize,
   `UInt8, `UInt16, `UInt32, `UInt64, `USize, `BitVec, `Float, `Float32,
   `ByteArray, `Subarray, `Array, `List, `Option, `Sum, `Prod, `Fin, `Subtype,
   `Eq, `HEq, `Quot, `Classical, `Lean, `Init, `Std, `Lake, `LeanExport,
   `LeanIR, `System, `IO, `Task, `Thunk, `Unit, `PUnit, `Empty, `PEmpty, `True,
   `False, `And, `Or, `Not, `Iff, `Exists, `Sigma, `PSigma, `Decidable,
   `Nonempty, `Ordering, `Rat, `Except, `EStateM, `StateM,
   `Expected, `Captured, `Proof, `IncorrectnessCheck, `IncorrectnessExpected,
   `SpecPreflight, `TrustedBoundary]

/-- Target verification and refutation root namespaces that no Anneal
repository module (`trusted/`, `theory/`, or `correspondence/`) may declare
constants or export aliases under. -/
def reservedRepoTargetDeclRoots : List Name :=
  [`Expected, `Captured, `Proof, `IncorrectnessCheck, `IncorrectnessExpected,
   `Spec, `Specs, `SpecPreflight, `TrustedBoundary]

/-- Kernel-accelerated constant names in Lean's C++ reducer (`reduce_nat` and
`reduce_string`). Even a `theorem` with one of these names triggers kernel WHNF
reduction, so non-sysroot modules may never declare them in any form. -/
def kernelAcceleratedNames : List Name :=
  [`Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd,
   `Nat.mod, `Nat.div, `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor,
   `Nat.shiftLeft, `Nat.shiftRight, `String.ofList]

/-- Return `true` if `id` is a non-anonymous user-written identifier with
non-empty string components, no macro scopes, and no `_root_` namespace
escape. -/
def isValidSourceIdent (id : Name) : Bool :=
  !id.isAnonymous &&
    !id.hasMacroScopes && id.eraseMacroScopes == id &&
    !id.toString.isEmpty &&
    id.components.all fun
      | .str .anonymous seg => !seg.isEmpty && seg != "_root_"
      | _ => false

/-- Return `true` iff `moduleName` belongs to the `Trusted` root namespace
(`Trusted` or `Trusted.*`). -/
def isTrustedModuleName (moduleName : Name) : Bool :=
  moduleName == `Trusted || moduleName.getRoot == `Trusted

/-- Shared prefix classifier (seam S2): returns `true` iff `(role, modName)`
belongs to the session-shared replayable prefix (checked `.library` modules,
bundled `Trusted.*` `.source .model` modules, or bundled `Anneal.*`
`.source .proof` modules). Foundation modules reside in the session base
environment and are not replayed. -/
def isPrefixModule (role : TargetOrigin) (modName : Name) : Bool :=
  match role with
  | .library => true
  | .source .model => isTrustedModuleName modName
  | .source .proof => isAnnealModuleName modName
  | .foundation | .source _ => false

/-- Determine the `SourceRole` of `moduleName` from its name and the
`-- anneal-trust-tier: <tier>` directive in `text`. Every `Trusted` module must
declare a single valid `TrustTier`, and non-`Trusted` (`theory/` and
`correspondence/`) modules may not declare one. -/
def extractSourceRole (moduleName : Name) (text : String) : IO SourceRole := do
  let isTrustedModule := isTrustedModuleName moduleName
  let directives := (text.splitOn "\n").filterMap fun rawLine =>
    (rawLine.trimAscii.toString.dropPrefix? "-- anneal-trust-tier:").map
      (·.trimAscii.toString)
  match isTrustedModule, directives with
  | false, [] => pure .theory
  | false, _ :: _ =>
    fail (s!"trust tier directive is only allowed in Trusted modules " ++
      s!"({moduleName})")
  | true, [] =>
    fail ("missing `-- anneal-trust-tier: vetted` or " ++
      s!"`-- anneal-trust-tier: candidate:<feature>` in {moduleName}")
  | true, [rawTier] =>
    match TrustTier.parse? rawTier with
    | some tier => pure (.trusted tier)
    | none => fail s!"invalid trust tier {rawTier} in {moduleName}"
  | true, _ :: _ :: _ =>
    fail s!"multiple trust tier directives in {moduleName}"

/-- Return `true` if `k` is a command permitted inside a `mutual` block or on
the RHS of an `in` command (any command in `allowedCommandKinds` except scope
and `mutual` commands). -/
def isAllowedNestedCommand (k : SyntaxNodeKind) : Bool :=
  allowedCommandKinds.contains k &&
    ![``Parser.Command.namespace, ``Parser.Command.section,
      ``Parser.Command.end, ``Parser.Command.mutual].contains k

/-- Validate a `Parser.Command.sectionHeader` arity-independently: permit only
empty modifier slots, `public`, and `@[expose]`, rejecting `noncomputable`,
`meta`, and any unknown modifier. -/
def validateSectionHeader (args : Array Syntax) : IO Unit := do
  for child in args do
    let ok := child.isOfKind nullKind &&
      (child.getArgs.isEmpty ||
        (child.getArgs.size == 1 &&
          match child.getArgs[0]! with
          | .atom _ "public" => true
          | _ => false) ||
        (child.getArgs.size == 3 &&
          match child.getArgs[0]!, child.getArgs[1]!, child.getArgs[2]! with
          | .atom _ "@[", .atom _ "expose", .atom _ "]" => true
          | _, _, _ => false))
    unless ok do
      fail "section/namespace modifiers are unsupported"

/-- Enforce per-node structural invariants on a `Syntax.node` whose kind `k` has
already been admitted by `allowedKinds`:

- `Parser.Module.header`: an explicit `prelude` child (`args[1]`) is mandatory
  (omitting `prelude` produces an empty `null` node rather than a distinct
  `SyntaxNodeKind`).
- `Parser.Command.sectionHeader`: `section` and `namespace` headers may carry
  only `public` and `@[expose]` visibility modifiers (`noncomputable section`,
  `meta section`, etc. remain rejected).
- `Parser.Command.declaration`: the inner declaration body (`args[1]`) must be
  one of `allowedDeclarationKinds`.
- `Parser.Command.mutual`: every element inside `mutual ... end` (`args[1]`)
  must satisfy `isAllowedNestedCommand`.
- `Parser.Command.in`: only `open` and `variable` may appear on the LHS
  (`args[0]`), and the RHS (`args[2]`) must satisfy `isAllowedNestedCommand`.
- `Parser.Attr.simple`, `Parser.Attr.instance`, `Parser.Attr.simp`, and
  `Parser.Command.eraseAttr`: attribute names must belong to
  `allowedAttributeNames` and carry no arguments or priority overrides. -/
def inspectNodeKind (k : SyntaxNodeKind) (args : Array Syntax)
    (requirePrelude : Bool := true) : IO Unit := do
  if k == ``Parser.Module.header then
    if requirePrelude then
      unless !(args[1]?.map Syntax.getArgs |>.getD #[]).isEmpty do
        fail "explicit prelude is required"
  else if k == ``Parser.Command.sectionHeader then
    validateSectionHeader args
  else if k == ``Parser.Command.declaration then
    let declKind := args[1]?.map Syntax.getKind |>.getD .anonymous
    unless allowedDeclarationKinds.contains declKind do
      fail s!"unsupported declaration kind {declKind}"
  else if k == ``Parser.Command.mutual then
    unless args.size == 3 &&
        args[1]!.getArgs.all (isAllowedNestedCommand ·.getKind) do
      fail "unsupported mutual-block shape"
  else if k == ``Parser.Command.in then
    unless args.size == 3 do fail "unsupported command-wrapper shape"
    unless [``Parser.Command.open, ``Parser.Command.variable].contains
        args[0]!.getKind do
      fail ("only `open` and `variable` commands are permitted on the " ++
        "LHS of `in`")
    unless isAllowedNestedCommand args[2]!.getKind do
      fail s!"unsupported command inside `in`: {args[2]!.getKind}"
  else if k == ``Parser.Attr.simple then
    let attrName := args[0]?.map Syntax.getId |>.getD .anonymous
    unless allowedAttributeNames.contains attrName do
      fail s!"unsupported attribute {attrName}"
    unless (args[1]?.map Syntax.getArgs |>.getD #[]).isEmpty do
      fail s!"unsupported arguments on attribute {attrName}"
  else if k == ``Parser.Attr.instance || k == `Lean.Parser.Attr.simp then
    unless (args.extract 1 args.size).all (·.getArgs.isEmpty) do
      fail s!"unsupported arguments on attribute {k}"
  else if k == ``Parser.Command.eraseAttr then
    let attrName := args[1]?.map Syntax.getId |>.getD .anonymous
    unless allowedAttributeNames.contains attrName do
      fail s!"unsupported attribute removal {attrName}"

/-- Enumerate every namespace or qualified target that `id` could resolve to
under *any* sub-environment of `parserEnv` given lexical namespace `currNs` and
conservative `openDecls`:
- every non-empty prefix `p` of `currNs` with `id` appended (`p ++ id`),
- the root candidate `id.replacePrefix rootNamespace .anonymous`,
- every `ns ++ id` for each `OpenDecl.simple ns _` in `openDecls`, and
- every alias expansion `target` (or `target ++ suffix`) for each
  `OpenDecl.explicit aliasId target` in `openDecls` (conservatively tracking
  `export` and `open renaming` aliases alongside open namespaces).

Checking every candidate—instead of stopping at the innermost existing
namespace in the union `parserEnv` as `resolveNamespaceUsingScope?` does—closes
decoy-namespace shadowing when an unimported module declares a namespace with
the same suffix as a real scoped namespace. -/
def candidateOpenNamespaces (currNs : Name) (openDecls : List OpenDecl)
    (id : Name) : List Name :=
  let rec scopeCandidates : Name → List Name
    | .anonymous => [id.replacePrefix rootNamespace .anonymous]
    | ns@(.str p _) => (ns ++ id) :: scopeCandidates p
    | _ => []
  let baseCands := scopeCandidates currNs
  let simpleCands := openDecls.filterMap fun
    | OpenDecl.simple ns _ => some (ns ++ id)
    | _ => none
  let expandExplicit (inputs : List Name) : List Name :=
    openDecls.foldl (init := inputs) fun acc od =>
      match od with
      | OpenDecl.explicit aliasId target =>
        let hits := inputs.filterMap fun cand =>
          if cand == aliasId then some target
          else if aliasId.isPrefixOf cand then
            some (target ++ cand.replacePrefix aliasId .anonymous)
          else none
        acc ++ hits
      | _ => acc
  let rec expandFixpoint : Nat → List Name → List Name
    | 0, cur => cur
    | fuel + 1, cur =>
      let next := (expandExplicit cur).eraseDups
      if next.length == cur.length then cur
      else expandFixpoint fuel next
  expandFixpoint (openDecls.length + 1) (baseCands ++ simpleCands).eraseDups

/-- Extend `openDecls` conservatively across an admitted `Parser.Command.open`
(`openSimple`) or `Parser.Command.export` node so `Parser.Command.in` and
`Parser.Command.mutual` inspect their scoped commands under the opened
namespaces and exported aliases without elaborating or running parser
callbacks. -/
def extendOpenDeclsForOpenCmd (currNs : Name) (openDecls : List OpenDecl)
    (openStx : Syntax) : List OpenDecl :=
  if openStx.isOfKind ``Parser.Command.open then
    let openDecl := openStx[1]
    if !openDecl.isOfKind ``Parser.Command.openSimple then
      openDecls
    else
      openDecl[0].getArgs.foldl (init := openDecls) fun ods idStx =>
        let id := idStx.getId
        let hasOpenDecl (ns : Name) : Bool :=
          ods.any fun
            | OpenDecl.simple existing _ => existing == ns
            | _ => false
        let cands := candidateOpenNamespaces currNs ods id
        let ods' := cands.foldl (init := ods) fun acc ns =>
          if hasOpenDecl ns then acc else OpenDecl.simple ns [] :: acc
        let stripped := id.replacePrefix rootNamespace .anonymous
        if hasOpenDecl stripped then ods'
        else OpenDecl.simple stripped [] :: ods'
  else if openStx.isOfKind ``Parser.Command.export &&
      openStx.getArgs.size == 5 then
    let nsId := openStx[1].getId
    let itemIds := openStx[3].getArgs.map Syntax.getId
    (candidateOpenNamespaces currNs openDecls nsId).foldl
      (init := openDecls) fun acc ns =>
        itemIds.foldl (init := acc) fun ods itemId =>
          OpenDecl.explicit itemId (ns ++ itemId) :: ods
  else
    openDecls

/-- Collect `OpenDecl.explicit` aliases introduced by `export` commands within
`stx` (including nested `Command.in` and `Command.mutual` wrappers) under
`(currNs, openDecls)` for repository-source scope tracking. Because Lean 4's
`export` mutates the enclosing environment rather than the temporary `in` /
`mutual` scope, these aliases persist after the wrapper closes. -/
partial def collectRepoExportDecls (currNs : Name) (openDecls : List OpenDecl)
    (stx : Syntax) : List OpenDecl :=
  let k := stx.getKind
  if k == ``Parser.Command.export && stx.getArgs.size == 5 then
    let nsId := stx[1].getId
    let itemIds := stx[3].getArgs.map Syntax.getId
    Id.run do
      let mut added : List OpenDecl := []
      for ns in candidateOpenNamespaces currNs openDecls nsId do
        for itemId in itemIds do
          added := OpenDecl.explicit itemId (ns ++ itemId) :: added
      return added
  else if k == ``Parser.Command.in && stx.getArgs.size >= 3 then
    let innerOpen := extendOpenDeclsForOpenCmd currNs openDecls stx[0]
    collectRepoExportDecls currNs innerOpen stx[2]
  else if k == ``Parser.Command.mutual && stx.getArgs.size >= 2 then
    Id.run do
      let mut ods := openDecls
      let mut added : List OpenDecl := []
      for child in stx[1].getArgs do
        let childExports := collectRepoExportDecls currNs ods child
        added := childExports ++ added
        ods := extendOpenDeclsForOpenCmd currNs ods child
        ods := childExports ++ ods
      return added
  else
    []

/-- Validate `export ns (id1 ...)` in repository preflight (`"preflight"` and
`"correspondence-preflight"`), rejecting forbidden namespaces, resolved
qualified items `ns ++ itemId`, and forbidden/reserved created alias names
`currNs ++ itemId` under `banLeanRoot := true`. -/
def validateRepoExport (currNs : Name) (openDecls : List OpenDecl)
    (args : Array Syntax) (isTrusted : Bool := false) : IO Unit := do
  unless args.size == 5 do
    fail "unsupported export shape"
  let nsId := args[1]!.getId
  unless isValidSourceIdent nsId do
    fail s!"invalid export namespace {nsId}"
  let itemIds := args[3]!.getArgs.map Syntax.getId
  if itemIds.isEmpty then
    fail "empty export item list"
  for itemId in itemIds do
    unless isValidSourceIdent itemId do
      fail s!"invalid export item {itemId}"
    if forbiddenPureIdentifiers.contains itemId ||
        isForbiddenRepoPanicRef itemId || itemId == `autoParam ||
        itemId == `optParam then
      fail s!"disallowed export item {itemId}"
  for ns in candidateOpenNamespaces currNs openDecls nsId do
    if isForbiddenPureNamespace ns (banLeanRoot := true) then
      fail s!"cannot export from forbidden namespace {ns}"
    for itemId in itemIds do
      let full := ns ++ itemId
      if forbiddenPureIdentifiers.contains full ||
          isForbiddenRepoPanicRef full || full == `autoParam ||
          full == `optParam ||
          isForbiddenPureNamespace full (banLeanRoot := true) then
        fail s!"disallowed export item {full}"
  for itemId in itemIds do
    let aliasName := (currNs ++ itemId).replacePrefix rootNamespace .anonymous
    let aliasRoot := aliasName.getRoot
    if !isTrusted && aliasRoot == `Trusted then
      fail (s!"non-Trusted module cannot export alias {aliasName} in " ++
        "Trusted namespace")
    if kernelAcceleratedNames.contains aliasName ||
        reservedKernelRoots.contains aliasRoot ||
        reservedRepoTargetDeclRoots.contains aliasRoot then
      fail (s!"cannot export alias {aliasName} in reserved kernel " ++
        s!"namespace {aliasRoot}")
    if forbiddenPureIdentifiers.contains aliasName ||
        isForbiddenRepoPanicRef aliasName ||
        aliasName == `autoParam || aliasName == `optParam ||
        isForbiddenPureNamespace aliasName (banLeanRoot := true) then
      fail s!"disallowed export alias {aliasName}"

/-- Exact pure `Init.*` `while`-loop and domain-theory constants
(`Init.Control.Do` and `Init.Internal.Order.{Basic,While}`) that non-`Trusted`
repository proofs (`theory/` and `correspondence/`) may name in surface command
syntax; compiled `.olean` audit independently verifies `isAllowedRepoLeanHelper`
(`Init.*` origin, non-`unsafe`, non-`opaque`, non-`autoParam`, pure type). -/
def allowedRepoSurfaceLeanDecls : List Name := [
  `Lean.Loop,
  `Lean.Loop.mk,
  `Lean.Loop.forIn_eq_of_monadTail,
  `Lean.Order.MonadTail,
  `Lean.Order.instCCPOPi,
  `Lean.Order.FlatOrder.instCCPO,
  `Lean.Order.FlatOrder.rel.refl]

/-- Reject `val` if `cand` matches `forbiddenPureIdentifiers`,
`isForbiddenRepoPanicRef` (outside an exact record-field or dotted-constructor
slot `allowedFieldOrCtor?`—compiled `.olean` audit still checks every resolved
constant unconditionally via `isForbiddenRepoMetaConst`), `autoParam`,
`optParam`, or `isForbiddenPureNamespace (banLeanRoot := true)` (outside
`allowedRepoSurfaceLeanDecls` when `allowRepoSurfaceLean` is `true`). -/
def checkPureIdentRef (val cand : Name)
    (allowRepoSurfaceLean : Bool := false)
    (allowedFieldOrCtor? : Option Name := none) : IO Unit := do
  let u := stripLeadingRootPrefix cand
  let panicBlocked :=
    isForbiddenRepoPanicRef u && allowedFieldOrCtor? != some val
  if forbiddenPureIdentifiers.contains u || panicBlocked ||
      u == `autoParam || u == `optParam ||
      (isForbiddenPureNamespace u (banLeanRoot := true) &&
        !(allowRepoSurfaceLean && allowedRepoSurfaceLeanDecls.contains u)) then
    fail s!"disallowed reference {val}"

/-- Apply `checkPureIdentRef` across every identifier node in `s` (used by
`applyCommandScope` on `open` and `namespace` arguments after
`rejectScopedNamespace` runs so scoped-extension diagnostics stay first). -/
partial def checkSyntaxPureRefs (currNs : Name) (openDecls : List OpenDecl)
    (s : Syntax) : IO Unit := do
  match s with
  | .ident _ _ val _ =>
    checkPureIdentRef val val
    for cand in candidateOpenNamespaces currNs openDecls val do
      checkPureIdentRef val cand
  | .node _ _ args =>
    for child in args do
      checkSyntaxPureRefs currNs openDecls child
  | _ => pure ()

/-- Recursively validate syntax tree `s` in a single top-down pass against the
closed `allowedKinds` allowlist during `"preflight"` (with `requirePrelude :=
true`) or `"headers"` (with `requirePrelude := false`). Pattern-matching
exhaustively on `Syntax` rejects recovery placeholders (`.missing`), validates
every identifier with `isValidSourceIdent`, and requires every non-`null`
`Syntax.node` kind to belong to `allowedKinds` and satisfy `inspectNodeKind`. -/
partial def inspectSyntax (allowedKinds : NameSet) (s : Syntax)
    (requirePrelude : Bool := true)
    (currNs : Name := .anonymous) (openDecls : List OpenDecl := [])
    (checkPureRefs : Bool := true) (isTrusted : Bool := false)
    (allowLocalSemireducible : Bool := false)
    (allowedFieldOrCtor? : Option Name := none) :
    IO Unit := do
  match s with
  | .missing => fail "unexpected missing syntax node"
  | .atom _ _ => pure ()
  | .ident _ _ val _ =>
    unless isValidSourceIdent val do
      fail s!"invalid identifier {val}"
    if checkPureRefs then
      let allowLean := requirePrelude && !isTrusted
      checkPureIdentRef val val allowLean allowedFieldOrCtor?
      for cand in candidateOpenNamespaces currNs openDecls val do
        checkPureIdentRef val cand allowLean allowedFieldOrCtor?
  | .node _ k args =>
    -- The one admitted `local` attribute (see `localSemireducibleAllowlist`).
    -- `allowLocalSemireducible` is set only for top-level commands of
    -- `theory/` modules, and the recursive calls below never set it, so the
    -- pattern cannot appear inside a chained `in` or a `mutual` block.
    if allowLocalSemireducible && k == ``Parser.Command.in then
      if let some (_, decl) := matchLocalSemireducibleIn? args then
        inspectSyntax allowedKinds decl requirePrelude currNs openDecls
          checkPureRefs isTrusted
        return
    if forbiddenPureTermKinds.contains k then
      fail s!"disallowed syntax {k}"
    unless k == nullKind || allowedKinds.contains k do
      fail s!"unsupported syntax kind {k}"
    inspectNodeKind k args requirePrelude
    if k == hygieneInfoKind then
      unless args.size == 1 && args[0]!.isIdent &&
          args[0]!.getId.isAnonymous && !args[0]!.getId.hasMacroScopes do
        fail "invalid hygieneInfo syntax node"
      return
    if k == ``Parser.Command.in && checkPureRefs then
      inspectSyntax allowedKinds args[0]! requirePrelude currNs openDecls
        checkPureRefs isTrusted
      inspectSyntax allowedKinds args[1]! requirePrelude currNs openDecls
        checkPureRefs isTrusted
      let nextOpen := extendOpenDeclsForOpenCmd currNs openDecls args[0]!
      inspectSyntax allowedKinds args[2]! requirePrelude currNs nextOpen
        checkPureRefs isTrusted
    else if k == ``Parser.Command.mutual && checkPureRefs then
      inspectSyntax allowedKinds args[0]! requirePrelude currNs openDecls
        checkPureRefs isTrusted
      let mut mutOpen := openDecls
      for child in args[1]!.getArgs do
        inspectSyntax allowedKinds child requirePrelude currNs mutOpen
          checkPureRefs isTrusted
        let childExports := collectRepoExportDecls currNs mutOpen child
        mutOpen := extendOpenDeclsForOpenCmd currNs mutOpen child
        mutOpen := childExports ++ mutOpen
      inspectSyntax allowedKinds args[2]! requirePrelude currNs openDecls
        checkPureRefs isTrusted
    else if (k == ``Parser.Command.open || k == ``Parser.Command.namespace) &&
        requirePrelude then
      -- `applyCommandScope` validates `open` and `namespace` targets via
      -- `rejectScopedNamespace` first, then enforces `checkSyntaxPureRefs`.
      for child in args do
        inspectSyntax allowedKinds child requirePrelude currNs openDecls false
          isTrusted
    else if k == ``Parser.Command.export && checkPureRefs then
      validateRepoExport currNs openDecls args isTrusted
      for child in args do
        inspectSyntax allowedKinds child requirePrelude currNs openDecls
          checkPureRefs isTrusted
    else if k == ``Parser.Term.structInstField && args.size == 2 &&
        !args[1]!.isNone &&
        args[0]!.isOfKind ``Parser.Term.structInstLVal &&
        args[0]!.getArgs.size == 2 then
      let lval := args[0]!
      unless allowedKinds.contains ``Parser.Term.structInstLVal do
        fail s!"unsupported syntax kind {``Parser.Term.structInstLVal}"
      inspectNodeKind ``Parser.Term.structInstLVal lval.getArgs requirePrelude
      inspectSyntax allowedKinds lval[0] requirePrelude currNs openDecls
        checkPureRefs isTrusted (allowedFieldOrCtor? := some `panic)
      inspectSyntax allowedKinds lval[1] requirePrelude currNs openDecls
        checkPureRefs isTrusted
      inspectSyntax allowedKinds args[1]! requirePrelude currNs openDecls
        checkPureRefs isTrusted
    else if k == ``Parser.Term.proj && args.size == 3 then
      inspectSyntax allowedKinds args[0]! requirePrelude currNs openDecls
        checkPureRefs isTrusted
      inspectSyntax allowedKinds args[1]! requirePrelude currNs openDecls
        checkPureRefs isTrusted
      inspectSyntax allowedKinds args[2]! requirePrelude currNs openDecls
        checkPureRefs isTrusted (allowedFieldOrCtor? := some `panic)
    else if k == ``Parser.Term.dotIdent && args.size == 2 then
      inspectSyntax allowedKinds args[0]! requirePrelude currNs openDecls
        checkPureRefs isTrusted
      inspectSyntax allowedKinds args[1]! requirePrelude currNs openDecls
        checkPureRefs isTrusted (allowedFieldOrCtor? := some `outOfBounds)
    else
      for child in args do
        inspectSyntax allowedKinds child requirePrelude currNs openDecls
          checkPureRefs isTrusted

/-- Collect every namespace that registers at least one scoped entry in any
registered `ScopedEnvExtension` of `env` (including
`Lean.Parser.parserExtension` scoped syntax/notations,
`Lean.Elab.macroAttribute` scoped macros, scoped elaborators, scoped
attributes, scoped instances, and any custom vendor `ScopedEnvExtension`). -/
def collectScopedExtensionNamespaces (env : Environment) : IO NameSet := do
  let exts ← scopedEnvExtensionsRef.get
  let mut acc : NameSet := {}
  for ext in exts do
    for (ns, _) in (ext.ext.getState env).scopedEntries.map do
      acc := acc.insert ns
  return acc

/-- Collect every non-empty strict prefix of every namespace in
`scopedNamespaces`. Retaining prefixes alongside existing namespaces in
`openDecls` ensures multi-step relative `open` chains (such as `open Miri`
followed by `open ScopedSyntax`) cannot evade `scopedNamespaces` even when a
decoy namespace exists in the union `parserEnv`. -/
def collectScopedNamespacePrefixes (scopedNamespaces : NameSet) : NameSet :=
  let rec insertPrefixes (acc : NameSet) : Name → NameSet
    | .anonymous => acc
    | ns@(.str p _) => insertPrefixes (acc.insert ns) p
    | _ => acc
  scopedNamespaces.foldl (init := {}) fun acc ns =>
    match ns with
    | .str p _ => insertPrefixes acc p
    | _ => acc

/-- Lexical scope frame tracked by `parseAndInspectCommands`, mirroring Lean's
`Elab.Command.Scope` (`header`, `currNamespace`, `openDecls`) so
`Parser.parseCommand` sees the same lexical namespace and `open` context as
compilation while preflight rejects activating any namespace in
`scopedNamespaces`. -/
structure ParseScope where
  header : String
  currNamespace : Name
  openDecls : List OpenDecl
  deriving Inhabited

/-- Record `export` aliases created in namespace `exportNs` onto every frame
of `scopes` under their absolute exported name `exportNs ++ aliasId` so
`export` aliases survive `section ... end`, `namespace ... end` (including
nested partial closes followed by reopening or `open`), `... in ...`, and
`mutual ... end`. -/
def persistExportsAcrossScopes (exportNs : Name) (exported : List OpenDecl)
    (scopes : List ParseScope) : List ParseScope :=
  if exported.isEmpty then scopes
  else
    let qualified := exported.map fun
      | OpenDecl.explicit aliasId target =>
        OpenDecl.explicit (exportNs ++ aliasId) target
      | other => other
    scopes.map fun s =>
      { s with openDecls := qualified ++ s.openDecls }

/-- Compose the names of up to the innermost `n` scopes in `ss`, truncating at
an unnamed scope, matching `Lean.Elab.Command.nameOfScopes`. -/
def nameOfParseScopes : List ParseScope → Nat → Name
  | _, 0 => .anonymous
  | [], _ => .anonymous
  | s :: ss, n + 1 =>
    if s.header == "" then .anonymous
    else .str (nameOfParseScopes ss n) s.header

/-- Reject `ns` if it registers any scoped entry in `scopedNamespaces` or
belongs to a forbidden I/O, `Init.System.*`, `Std.Internal.UV.*`, or
`Lean.LoadDynlib` namespace. Scoped-extension rejection runs first so existing
diagnostics for `open Lean.PostprocessTraces` stay intact. -/
def rejectScopedNamespace (scopedNamespaces : NameSet) (how : String)
    (ns : Name) : IO Unit := do
  if scopedNamespaces.contains ns then
    fail s!"cannot {how} namespace {ns} with scoped syntax or extensions"
  if isForbiddenPureNamespace ns (banLeanRoot := true) then
    fail s!"cannot {how} forbidden namespace {ns}"

/-- Push each component of `header` as a lexical `namespace` or `section` scope
onto `(parserEnv, scopes)`, rejecting any newly entered namespace present in
`scopedNamespaces` and registering namespaces in `parserEnv` (matching
`Lean.Elab.Command.addScopes`). -/
def pushParseScopes (scopedNamespaces : NameSet) (isNewNamespace : Bool)
    (header : Name) (parserEnv : Environment) (scopes : List ParseScope) :
    IO (Environment × List ParseScope) := do
  match header with
  | .anonymous => return (parserEnv, scopes)
  | .str p seg =>
    let (parserEnv, scopes) ←
      pushParseScopes scopedNamespaces isNewNamespace p parserEnv scopes
    let top := scopes.head!
    let newNs := if isNewNamespace then Name.mkStr top.currNamespace seg
      else top.currNamespace
    if isNewNamespace then
      rejectScopedNamespace scopedNamespaces "enter" newNs
    let parserEnv := parserEnv.registerNamespace newNs
    let parserEnv := Parser.parserExtension.pushScope parserEnv
    let newScope : ParseScope :=
      { top with header := seg, currNamespace := newNs }
    return (parserEnv, newScope :: scopes)
  | _ => fail s!"invalid scope name {header}"

/-- Check that every namespace prefix opened by `expandNamespacedDeclaration`
for declaration identifier `id` (excluding `_root_`-prefixed names, matching
`Lean.Elab.Command.expandDeclNamespace?`) is absent from `scopedNamespaces`,
and register each prefix namespace in `parserEnv`. -/
def checkDeclNamespacePrefixes (scopedNamespaces : NameSet) (currNs : Name)
    (id : Name) (parserEnv : Environment) : IO Environment := do
  if (`_root_).isPrefixOf id then
    return parserEnv
  let rec walkPrefix (ns : Name) (env : Environment) :
      IO (Name × Environment) := do
    match ns with
    | .anonymous => return (currNs, env)
    | .str p seg =>
      let (base, env) ← walkPrefix p env
      let full := Name.mkStr base seg
      rejectScopedNamespace scopedNamespaces "declare in" full
      return (full, env.registerNamespace full)
    | _ => fail s!"invalid declaration namespace {id}"
  match id with
  | .str .anonymous _ => return parserEnv
  | .str pre _ =>
    let (_, env) ← walkPrefix pre parserEnv
    return env
  | _ => return parserEnv

/-- Extract the user-supplied declaration identifier from an allowlisted
`Parser.Command.declaration` syntax node, if present. -/
def declarationIdent? (stx : Syntax) : Option Name :=
  let decl := stx[1]
  if decl.getKind == ``Parser.Command.instance then
    if decl[3].isNone then none else some decl[3][0][0].getId
  else
    some decl[1][0].getId

/-- Whether `n` ends with a name in `localSemireducibleAllowlist`, as
`Foo.Nat.bitwise` does. -/
def endsWithLocalSemireducibleName (n : Name) : Bool :=
  localSemireducibleAllowlist.any (·.components.isSuffixOf n.components)

/-- Whether command `stx`, elaborated in namespace `currNs`, declares a
constant whose full name ends with a name in `localSemireducibleAllowlist`,
looking at declaration names, inductive constructors, and structure
constructors, fields, and parent projections, and inside `in` and `mutual`
commands. No `theory/`
module may declare such a constant. -/
partial def declaresLocalSemireducibleShadow (currNs : Name) (stx : Syntax) :
    Bool :=
  let k := stx.getKind
  if k == ``Parser.Command.declaration then
    match declarationIdent? stx with
    | some id =>
      let full := currNs ++ id.replacePrefix rootNamespace .anonymous
      -- Every identifier inside the declaration that could name a
      -- constructor or field becomes `full ++ <ident>`.
      let inner := collectIdents stx[1]
      endsWithLocalSemireducibleName full ||
        endsWithLocalSemireducibleName id ||
        inner.any fun i => endsWithLocalSemireducibleName (full ++ i)
    | none => false
  else if k == ``Parser.Command.in then
    declaresLocalSemireducibleShadow currNs stx[2]
  else if k == ``Parser.Command.mutual then
    stx[1].getArgs.any (declaresLocalSemireducibleShadow currNs)
  else false
where
  /-- Identifiers naming constructors (`ctor`, `structCtor`), structure
  fields (the `struct*Binder` nodes), and parent projections (`structParent`,
  as in `extends p : P`) anywhere inside `s`. -/
  collectIdents (s : Syntax) : Array Name :=
    let here :=
      if [``Parser.Command.ctor, ``Parser.Command.structCtor,
          ``Parser.Command.structSimpleBinder,
          ``Parser.Command.structExplicitBinder,
          ``Parser.Command.structImplicitBinder,
          ``Parser.Command.structInstBinder,
          ``Parser.Command.structParent].contains s.getKind then
        directIdents s
      else #[]
    here ++ s.getArgs.foldl (fun acc c => acc ++ collectIdents c) #[]
  /-- Identifiers among the immediate children of `s` and of their `null`
  groups (where binder and constructor names live). -/
  directIdents (s : Syntax) : Array Name :=
    s.getArgs.foldl (init := #[]) fun acc c =>
      if c.isIdent then acc.push c.getId
      else if c.isOfKind nullKind then
        acc ++ c.getArgs.filterMap fun d =>
          if d.isIdent then some d.getId else none
      else acc

/-- Update lexical scope state `(parserEnv, scopes)` for a validated command
`stx`, rejecting any `open`, `open ... in`, `mutual` preamble, `namespace`, or
multi-component declaration whose entered namespace or candidate `open`
resolution belongs to `scopedNamespaces`. -/
partial def applyCommandScope (scopedNamespaces scopedPrefixes : NameSet)
    (parserEnv : Environment) (scopes : List ParseScope) (stx : Syntax) :
    IO (Environment × List ParseScope) := do
  let k := stx.getKind
  if k == ``Parser.Command.namespace then
    let top := scopes.head!
    let (nextEnv, nextScopes) ←
      pushParseScopes scopedNamespaces true stx[1].getId parserEnv scopes
    checkSyntaxPureRefs top.currNamespace top.openDecls stx[1]
    return (nextEnv, nextScopes)
  else if k == ``Parser.Command.section then
    if stx[2].isNone then
      let top := scopes.head!
      let parserEnv := Parser.parserExtension.pushScope parserEnv
      return (parserEnv, { top with header := "" } :: scopes)
    else
      pushParseScopes scopedNamespaces false stx[2][0].getId parserEnv scopes
  else if k == ``Parser.Command.end then
    let header? := if stx[1].isNone then none else some stx[1][0].getId
    let endSize := match header? with
      | none => 1
      | some n => n.getNumParts
    if scopes.length <= 1 then
      fail "unexpected `end` command with no active scope"
    match header? with
    | none =>
      if scopes.head!.header != "" then
        fail s!"missing scope name `{scopes.head!.header}` after `end`"
    | some header =>
      if endSize >= scopes.length then
        fail s!"`end {header}` closes more scopes than are open"
      let expected := nameOfParseScopes scopes endSize
      if expected != header then
        fail s!"mismatched `end {header}` (expected `{expected}`)"
    let mut env := parserEnv
    for _ in [:endSize] do
      env := Parser.parserExtension.popScope env
    return (env, scopes.drop endSize)
  else if k == ``Parser.Command.open then
    let top := scopes.head!
    let mut openDecls := top.openDecls
    let openDecl := stx[1]
    unless openDecl.isOfKind ``Parser.Command.openSimple do
      fail s!"unsupported open command {openDecl.getKind}"
    let hasOpenDecl (ods : List OpenDecl) (ns : Name) : Bool :=
      ods.any fun
        | OpenDecl.simple existing _ => existing == ns
        | _ => false
    for idStx in openDecl[0].getArgs do
      let id := idStx.getId
      let candidates :=
        candidateOpenNamespaces top.currNamespace openDecls id
      let mut added := false
      for ns in candidates do
        rejectScopedNamespace scopedNamespaces "open" ns
        if parserEnv.isNamespace ns || scopedPrefixes.contains ns then
          if !hasOpenDecl openDecls ns then
            openDecls := OpenDecl.simple ns [] :: openDecls
          added := true
      if !added then
        let stripped := id.replacePrefix rootNamespace .anonymous
        rejectScopedNamespace scopedNamespaces "open" stripped
        if !hasOpenDecl openDecls stripped then
          openDecls := OpenDecl.simple stripped [] :: openDecls
    checkSyntaxPureRefs top.currNamespace top.openDecls stx[1]
    return (parserEnv, { top with openDecls := openDecls } :: scopes.tail!)
  else if k == ``Parser.Command.export then
    let top := scopes.head!
    let nsId := stx[1].getId
    let itemIds := stx[3].getArgs.map Syntax.getId
    for itemId in itemIds do
      let _ ← checkDeclNamespacePrefixes scopedNamespaces top.currNamespace
        itemId parserEnv
    let mut added : List OpenDecl := []
    for ns in candidateOpenNamespaces top.currNamespace top.openDecls nsId do
      for itemId in itemIds do
        added := OpenDecl.explicit itemId (ns ++ itemId) :: added
    return (parserEnv, persistExportsAcrossScopes top.currNamespace added scopes)
  else if k == ``Parser.Command.in then
    let top := scopes.head!
    let tmpEnv := Parser.parserExtension.pushScope parserEnv
    let (tmpEnv, tmpScopes) ←
      applyCommandScope scopedNamespaces scopedPrefixes tmpEnv (top :: scopes)
        stx[0]
    let (tmpEnv, _) ←
      applyCommandScope scopedNamespaces scopedPrefixes tmpEnv tmpScopes stx[2]
    let exported := collectRepoExportDecls top.currNamespace top.openDecls stx
    return (Parser.parserExtension.popScope tmpEnv,
      persistExportsAcrossScopes top.currNamespace exported scopes)
  else if k == ``Parser.Command.mutual then
    let top := scopes.head!
    let mut tmpEnv := Parser.parserExtension.pushScope parserEnv
    let mut tmpScopes := top :: scopes
    for child in stx[1].getArgs do
      (tmpEnv, tmpScopes) ←
        applyCommandScope scopedNamespaces scopedPrefixes tmpEnv tmpScopes child
    let exported := collectRepoExportDecls top.currNamespace top.openDecls stx
    return (Parser.parserExtension.popScope tmpEnv,
      persistExportsAcrossScopes top.currNamespace exported scopes)
  else if k == ``Parser.Command.declaration then
    let currNs := scopes.head!.currNamespace
    let declRoot := match declarationIdent? stx with
      | some id =>
        (currNs ++ id.replacePrefix rootNamespace .anonymous).getRoot
      | none => currNs.getRoot
    if reservedRepoTargetDeclRoots.contains declRoot then
      fail s!"cannot declare in reserved kernel namespace {declRoot}"
    match declarationIdent? stx with
    | some id =>
      let env ← checkDeclNamespacePrefixes scopedNamespaces currNs id parserEnv
      return (env, scopes)
    | none => return (parserEnv, scopes)
  else
    return (parserEnv, scopes)

/-- Parse and validate all commands in `ctx` starting from `state` and
`messages` using the authenticated `parserEnv`, lexical scope stack `scopes`,
`scopedNamespaces`, `scopedPrefixes`, and the role's `allowedKinds`, without
elaborating the inspected commands. -/
partial def parseAndInspectCommands (ctx : Parser.InputContext)
    (scopedNamespaces scopedPrefixes : NameSet) (parserEnv : Environment)
    (scopes : List ParseScope) (moduleName : Name) (allowedKinds : NameSet)
    (state : Parser.ModuleParserState) (messages : MessageLog)
    (isTrusted : Bool := false)
    (allowLocalSemireducible : Bool := false) : IO Unit := do
  let previous := state.pos
  let top := scopes.head!
  let pmctx : Parser.ParserModuleContext := {
    env := parserEnv
    options := {}
    currNamespace := top.currNamespace
    openDecls := top.openDecls
  }
  let (stx, nextState, nextMessages) :=
    Parser.parseCommand ctx pmctx state messages
  if nextMessages.hasErrors || nextState.recovering then
    fail s!"command parser error in {moduleName}"
  if stx.isOfKind ``Parser.Command.eoi then
    return ()
  if nextState.pos <= previous then
    throw <| IO.userError "parser made no progress"
  unless allowedCommandKinds.contains stx.getKind do
    fail s!"unsupported command {stx.getKind}"
  if allowLocalSemireducible &&
      declaresLocalSemireducibleShadow top.currNamespace stx then
    fail (s!"{moduleName} declares a constant whose name could shadow " ++
      "one in `localSemireducibleAllowlist`")
  inspectSyntax allowedKinds stx true top.currNamespace top.openDecls true
    isTrusted (allowLocalSemireducible := allowLocalSemireducible)
  let (nextEnv, nextScopes) ←
    applyCommandScope scopedNamespaces scopedPrefixes parserEnv scopes stx
  parseAndInspectCommands ctx scopedNamespaces scopedPrefixes nextEnv nextScopes
    moduleName allowedKinds nextState nextMessages isTrusted
    allowLocalSemireducible

/-- Parsed header and tier metadata produced by `inspectSource` for one
repository `.lean` source file during `"preflight"` or
`"correspondence-preflight"`. -/
structure InspectedSource where
  moduleName : Name
  imports : Array Import
  isModule : Bool
  role : SourceRole

/-- Render an `InspectedSource` in the JSON wire format expected by
`anneal-audit`. -/
def InspectedSource.renderJson (s : InspectedSource) : Json :=
  Json.mkObj [
    ("module", toJson s.moduleName),
    ("imports", toJson s.imports),
    ("isModule", toJson s.isModule),
    ("trustTier", toJson s.role.renderTier?)]

/-- Enforce module-level trust-tier import isolation across preflighted sources
before compilation: reject duplicate `sources` entries and any source colliding
with `reservedModules` or `baseTiers`, then verify that every `vetted` module
imports `imp` if and only if `imp` belongs to `foundationSet` or another
`vetted` `Trusted` module (rejecting every `candidate:<feature>`,
`.repo .theory`, `.vendorMiri`, `.sysrootFoundation`, or unknown import
uniformly before compilation). -/
def checkPreflightTierImports (inspected : Array InspectedSource)
    (foundationSet : NameSet)
    (baseTiers : Std.HashMap Name TrustTier := {})
    (reservedModules : NameSet := {}) : IO Unit := do
  let mut seen : NameSet := {}
  let mut tiers := baseTiers
  for s in inspected do
    if seen.contains s.moduleName then
      fail s!"duplicate preflight source module {s.moduleName}"
    if reservedModules.contains s.moduleName ||
        baseTiers.contains s.moduleName then
      fail s!"preflight source module {s.moduleName} collides with base module"
    seen := seen.insert s.moduleName
    if let .trusted tier := s.role then
      tiers := tiers.insert s.moduleName tier
  for s in inspected do
    if s.role == .trusted .vetted then
      for imp in s.imports do
        if !foundationSet.contains imp.module then
          match tiers.get? imp.module with
          | some .vetted => pure ()
          | some depTier =>
            fail (s!"vetted module {s.moduleName} cannot import " ++
              s!"{depTier.render} module {imp.module}")
          | none =>
            fail (s!"vetted module {s.moduleName} cannot import " ++
              s!"non-foundation module {imp.module}")

/-- Parse and validate a single repository `.lean` source file during
`"preflight"` or `"correspondence-preflight"`. `allowLocalSemireducible` admits
the `localSemireducibleAllowlist` exception for theory-role sources (never for
`Trusted` modules). Only the Pass 1 `"preflight"` request sets it. -/
def inspectSource (scopedNamespaces scopedPrefixes : NameSet)
    (parserEnv : Environment) (moduleName : Name)
    (path : System.FilePath) (allowLocalSemireducible : Bool := false) :
    IO InspectedSource := do
  let text ← IO.FS.readFile path
  let role ← extractSourceRole moduleName text
  let allowedKinds := role.allowedSyntaxKinds
  let ctx := Parser.mkInputContext text path.toString
  let (header, initial, log) ← Parser.parseHeader ctx
  if log.hasErrors || initial.recovering then
    fail s!"header parser error in {moduleName}"
  inspectSyntax allowedKinds header.raw (checkPureRefs := false)
  let isModule := Elab.HeaderSyntax.isModule header
  let imports := Elab.HeaderSyntax.imports header
  for imp in imports do
    if imp.isMeta then
      fail "import modifiers are unsupported"
    if !imp.isExported && !isModule then
      fail "import modifiers are unsupported"
    if imp.importAll then
      let allowImportAll :=
        isModule && role == .theory && moduleName == `Anneal.NatBitwise &&
          allowedTheoryImportAllModules.contains imp.module
      unless allowImportAll do
        fail "import modifiers are unsupported"
    if isForbiddenPureImport imp.module then
      fail s!"disallowed sysroot import {imp.module} in {moduleName}"
  let rootScope : ParseScope :=
    { header := "", currNamespace := .anonymous, openDecls := [] }
  let allowLocalSemireducible := allowLocalSemireducible && role == .theory
  parseAndInspectCommands ctx scopedNamespaces scopedPrefixes parserEnv
    [rootScope] moduleName allowedKinds initial log (role matches .trusted _)
    allowLocalSemireducible
  return { moduleName, imports, isModule, role }

/-- Validate target module import edges (`"headers"`, `"spec-preflight"`, and
`"target-audit"`):

- Non-module targets (`allowModule = false`) reject `import all` and
  non-exported imports unconditionally.
- Lean 4 `module` targets (`allowModule = true`) allow private
  (non-exported) imports across target roles, and permit `import all`
  strictly when `allowTheoryImportAll = true` (the `Anneal.NatBitwise` bridge
  module) and the imported module is in `allowedTheoryImportAllModules`.
- Every target rejects `Lean.*`/`Lake.*`, `Init.System.*`, and
  `Std.Internal.UV.*` imports, and any `isMeta` edge other than Lean 4's
  synthetic `!hasPrelude` `Init(isMeta = true)` paired with a non-meta
  `Init` edge. -/
def validateTargetImports (context : String) (imports : Array Import)
    (allowModule : Bool := false) (allowTheoryImportAll : Bool := false) :
    IO Unit := do
  let hasNonMetaInit := imports.any fun imp =>
    imp.module == `Init && !imp.isMeta
  for imp in imports do
    if imp.importAll then
      let ok := allowModule && allowTheoryImportAll &&
        allowedTheoryImportAllModules.contains imp.module
      unless ok do
        fail s!"import modifiers are unsupported in {context}"
    if !imp.isExported && !allowModule then
      fail s!"import modifiers are unsupported in {context}"
    if imp.isMeta then
      unless imp.module == `Init && hasNonMetaInit do
        fail s!"meta import {imp.module} is unsupported in {context}"
    if isForbiddenPureImport imp.module then
      fail s!"disallowed sysroot import {imp.module} in {context}"

/-- Read and validate a target source header (`"headers"`), admitting Lean 4
`module`-system headers across target modules while keeping `import all`
confined strictly to the bundled `Anneal.NatBitwise` bridge module. -/
def inspectHeader (moduleName : Name) (path : System.FilePath) : IO Json := do
  let text ← IO.FS.readFile path
  let ctx := Parser.mkInputContext text path.toString
  let (header, state, messages) ← Parser.parseHeader ctx
  if messages.hasErrors || state.recovering then
    fail s!"header parser error in {moduleName}"
  let isModule := Elab.HeaderSyntax.isModule header
  inspectSyntax (.ofList allowedHeaderKinds) header.raw
    (requirePrelude := false) (checkPureRefs := false)
  let imports := Elab.HeaderSyntax.imports header
  validateTargetImports moduleName.toString imports
    (allowModule := isModule)
    (allowTheoryImportAll := moduleName == `Anneal.NatBitwise)
  return Json.mkObj [
    ("module", toJson moduleName),
    ("imports", toJson imports),
    ("isModule", toJson isModule)]

/-- Parse only the import header of a pinned `vendor/lean-miri` source file
(`"vendor-headers"`) for parallel cold DAG scheduling in `anneal-audit`.
Unlike target `"headers"`, vendored Lean `module`-system sources may carry
`module`, `public`/`meta` import modifiers, or `Lean.*` imports that are
validated separately by `UPSTREAM_PIN.json` and Pass 2
`"correspondence-audit"`. -/
def inspectVendorHeader (moduleName : Name) (path : System.FilePath) :
    IO Json := do
  let text ← IO.FS.readFile path
  let ctx := Parser.mkInputContext text path.toString
  let (header, state, messages) ← Parser.parseHeader ctx
  if messages.hasErrors || state.recovering then
    fail s!"header parser error in {moduleName}"
  let imports := Elab.HeaderSyntax.imports header
  return Json.mkObj [
    ("module", toJson moduleName),
    ("imports", toJson imports)]

/-! ## Phase 1b: Specification syntactic preflight (`"spec-preflight"`) -/

/-- Closed 14-command allowlist permitted in `TargetRole::Specification`
modules. -/
def allowedSpecCommandKinds : List Name := [
  ``Parser.Command.declaration, ``Parser.Command.namespace,
  ``Parser.Command.section, ``Parser.Command.end,
  ``Parser.Command.universe, ``Parser.Command.variable,
  ``Parser.Command.open, ``Parser.Command.export,
  ``Parser.Command.mutual, ``Parser.Command.in,
  ``Parser.Command.attribute, ``Parser.Command.deriving,
  ``Parser.Command.set_option, ``Parser.Command.moduleDoc]

/-- Commands allowed on the left-hand side of `Command.in` inside a target
specification. -/
def allowedSpecInLhsKinds : List Name := [
  ``Parser.Command.open, ``Parser.Command.variable,
  ``Parser.Command.universe, ``Parser.Command.set_option,
  ``Parser.Command.attribute]

/-- Return `true` when `k` is allowed inside a `mutual` block or on the RHS of
`Command.in` inside a specification (the 14-command allowlist minus scoping and
nested `mutual`). -/
def isAllowedSpecNestedCommand (k : SyntaxNodeKind) : Bool :=
  allowedSpecCommandKinds.contains k &&
    ![``Parser.Command.namespace, ``Parser.Command.section,
      ``Parser.Command.end, ``Parser.Command.mutual].contains k

/-- Closed 7-declaration allowlist permitted inside `Parser.Command.declaration`
in specifications (`opaque`, `axiom`, `example`, and `coinductive` excluded). -/
def allowedSpecDeclarationKinds : List Name := [
  ``Parser.Command.definition, ``Parser.Command.abbrev,
  ``Parser.Command.theorem, ``Parser.Command.structure,
  ``Parser.Command.inductive, ``Parser.Command.classInductive,
  ``Parser.Command.instance]

/-- Non-empty modifier kinds permitted inside `Parser.Command.declModifiers`
in specifications (arity-independent fail-closed check). -/
def allowedSpecDeclModifierKinds : List Name := [
  ``Parser.Command.docComment, ``Parser.Term.attributes,
  ``Parser.Command.private, ``Parser.Command.protected,
  ``Parser.Command.noncomputable]

/-- Return `true` iff modifier kind `k` is allowed inside
`Parser.Command.declModifiers` for a specification (`isModule` additionally
permits `Parser.Command.public`). -/
def isAllowedSpecDeclModifierKind (isModule : Bool) (k : Name) : Bool :=
  allowedSpecDeclModifierKinds.contains k ||
    (isModule && k == ``Parser.Command.public)

/-- Modifier and fixpoint kinds unconditionally rejected anywhere in a
specification AST (`Parser.Term.scoped` closes `scoped instance` as well as
`@[scoped ...]`; `Parser.Command.public` is rejected in non-`module`
specifications by `inspectSpecSyntax` and declaration modifier checks). -/
def forbiddenSpecModifierKinds : List Name := [
  ``Parser.Command.meta, ``Parser.Command.unsafe,
  ``Parser.Command.partial,
  ``Parser.Term.unsafe, ``Parser.Term.scoped,
  `Lean.Parser.Termination.partialFixpoint,
  `Lean.Parser.Termination.coinductiveFixpoint,
  `Lean.Parser.Termination.inductiveFixpoint]

/-- Root namespaces forbidden in specification lexical scopes and references
(except `System.Platform.{numBits, getNumBits, numBits_eq}`). -/
def forbiddenSpecRootNamespaces : List Name :=
  `Lean :: forbiddenPureRootNamespaces

/-- Top-level namespaces reserved for the Lean kernel, standard library,
bundled model, and proof modules (`forbiddenSpecRootNamespaces` plus `Trusted`,
`Anneal`, `Proof`, and every `reservedKernelRoots` root, including `Init` and
`Std`). Target specifications may reference standard types (`Nat`, `String`,
etc.) in terms, but may never open `namespace <Root>` or declare constants
beneath them. -/
def forbiddenSpecDeclRootNamespaces : List Name :=
  forbiddenSpecRootNamespaces ++ [
    `Trusted, `Anneal, `Proof, `Expected, `Captured,
    `IncorrectnessCheck, `IncorrectnessExpected,
    `SpecPreflight, `TrustedBoundary, `Init, `Std,
    `Nat, `String, `Char, `Bool, `Int, `Int8, `Int16, `Int32, `Int64, `ISize,
    `UInt8, `UInt16, `UInt32, `UInt64, `USize, `BitVec, `Float, `Float32,
    `ByteArray, `Subarray, `Array, `List, `Option, `Sum, `Prod, `Fin, `Subtype,
    `Eq, `HEq, `Quot, `Classical, `LeanExport, `LeanIR, `Thunk, `Unit, `PUnit,
    `Empty, `PEmpty, `True, `False, `And, `Or, `Not, `Iff, `Exists, `Sigma,
    `PSigma, `Decidable, `Nonempty, `Ordering, `Rat, `Except, `EStateM, `StateM,
    `Specs]

/-- Identifier components forbidden anywhere in specification references,
dot-projections, `open`, and `export` declarations (`autoParam` evaluates a
stored `Lean.Syntax` tactic script during elaboration, bypassing syntactic
tactic inspection; `panic*`/`outOfBounds`/`sliceOrPanic` carry runtime panic
side effects; `repeatM` implements partial unbounded `while`/`repeat`
loops). -/
def forbiddenSpecIdentifierComponents : List String := [
  "autoParam", "panic", "panicCore", "panicWithPos", "panicWithPosWithDecl",
  "outOfBounds", "repeatM", "sliceOrPanic", "sorryAx"]

/-- Root-level and extern identifiers forbidden in specifications (`autoParam`
evaluates a stored `Lean.Syntax` tactic script during elaboration, bypassing
syntactic tactic inspection; `panic*` constants carry runtime panic side
effects; `sorryAx` directly constructs an unproven term; and
`forbiddenPureIdentifiers` covers debug, dynamic-library, and `includeStr`
externs). -/
def forbiddenSpecIdentifiers : List Name :=
  [`autoParam, `optParam, `sorryAx,
   `panic, `panicCore, `panicWithPos, `panicWithPosWithDecl] ++
    forbiddenPureIdentifiers

/-- Simple attributes permitted inside `@[...]` in target specifications. -/
def allowedSpecSimpleAttrs : List Name := [
  `reducible, `semireducible, `irreducible, `inline, `match_pattern]

/-- Attribute names permitted in `attribute [-attr]` inside specifications. -/
def allowedSpecEraseAttrs : List Name := [
  `simp, `instance, `ext, `specialize,
  `reducible, `semireducible, `irreducible, `inline, `match_pattern]

/-- Typeclasses permitted in `deriving` clauses and `deriving instance` commands
inside target specifications. -/
def allowedSpecDerivingClasses : List Name := [
  `BEq, `DecidableEq, `Repr, `Inhabited, `Ord, `Hashable, `Nonempty]

/-- Pure non-tactic parser categories in `Init`/`Std`. Every other category
registered in `Parser.parserExtension` (including `tactic`, `conv`, `grind*`,
`sym_*`, `m*Pat`, `vcgenDischarge`, `stx`, `rawStx`, and future solver
categories) is treated as tactic-like and gated by `allowedSpecTacticKinds`. -/
def nonTacticSpecCategories : List Name := [
  `attr, `binderPred, `command, `doElem, `level, `prec, `prio,
  `structInstFieldDecl, `term]

/-- Pure `Init` specification, proof, and termination tactics permitted inside
`TargetRole::Specification` modules. Excludes `bv_decide`, `bv_check`,
`native_decide`, `decide_cbv`, `cbv`, `grind`, `rfl'`, `sorry`, `admit`,
`run_tac`, `sleep`, `dbg_trace`, `Tactic.{open,set_option}`, `conv`, `sym`,
`mvcgen`, and interactive suggestion tactics. -/
def allowedSpecTacticKinds : NameSet :=
  .ofList <| allowedTheoryTacticKinds ++ [
    `Lean.cdot, `Lean.calcTactic,
    `Lean.Parser.Tactic.tacticSeqBracketed,
    `Lean.Parser.Tactic.nestedTactic,
    `Lean.Parser.Tactic.focus, `Lean.Parser.Tactic.case,
    `Lean.Parser.Tactic.case', `Lean.Parser.Tactic.caseArg,
    `Lean.Parser.Tactic.«tacticNext_=>_»,
    `Lean.Parser.Tactic.allGoals, `Lean.Parser.Tactic.anyGoals,
    `Lean.Parser.Tactic.skip, `Lean.Parser.Tactic.done,
    `Lean.Parser.Tactic.tacticTry_, `Lean.Parser.Tactic.tacticIterate____,
    `Lean.Parser.Tactic.repeat', `Lean.Parser.Tactic.repeat1',
    `Lean.Parser.Tactic.tacIfThenElse, `Lean.Parser.Tactic.tacDepIfThenElse,
    `Lean.Parser.Tactic.rotateLeft, `Lean.Parser.Tactic.rotateRight,
    `Lean.Parser.Tactic.assumption, `Lean.Parser.Tactic.contradiction,
    `Lean.Parser.Tactic.tacticTrivial, `Lean.Parser.Tactic.tacticExfalso,
    `Lean.Parser.Tactic.tacticNofun, `Lean.Parser.Tactic.eqRefl,
    `Lean.Parser.Tactic.acRfl, `Lean.Parser.Tactic.applyRfl,
    `Lean.Parser.Tactic.symm, `Lean.Parser.Tactic.congr,
    `Lean.Parser.Tactic.split, `Lean.Parser.Tactic.clear,
    `Lean.Parser.Tactic.clearValue, `Lean.Parser.Tactic.generalize,
    `Lean.Parser.Tactic.rename, `Lean.Parser.Tactic.renameI,
    `Lean.Parser.Tactic.replace, `Lean.Parser.Tactic.specialize,
    `Lean.Parser.Tactic.intros, `Lean.Parser.Tactic.introMatch,
    `Lean.Parser.Tactic.injections, `Lean.Parser.Tactic.substEqs,
    `Lean.Parser.Tactic.substVars, `Lean.Parser.Tactic.delta,
    `Lean.Parser.Tactic.rewriteSeq, `Lean.Parser.Tactic.tacticErw___,
    `Lean.Parser.Tactic.tacticRwa__, `Lean.Parser.Tactic.show,
    `Lean.Parser.Tactic.tacticSuffices_, `Lean.Parser.Tactic.«tacticExists_,,»,
    `Lean.Parser.Tactic.tacticAnd_intros, `Lean.Parser.Tactic.tacticHave',
    `Lean.Parser.Tactic.tacticHaveI__, `Lean.Parser.Tactic.tacticLet'__,
    `Lean.Parser.Tactic.tacticLetI__, `Lean.Parser.Tactic.letToHave,
    `Lean.Parser.Tactic.tacticInfer_instance, `Lean.Parser.Tactic.refine',
    `Lean.Parser.Tactic.falseOrByContra, `Lean.Parser.Tactic.classical,
    `Lean.Parser.Tactic.match, `«tacticBy_cases_:_»,
    `Lean.Parser.Tactic.simpAll, `Lean.Parser.Tactic.simpArith,
    `Lean.Parser.Tactic.simpAllArith, `Lean.Parser.Tactic.simpa,
    `Lean.Parser.Tactic.simpaArgsRest, `Lean.Parser.Tactic.tacticSimpa!_,
    `Lean.Parser.Tactic.tacticSimpa!__1, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.locationType,
    `Lean.Parser.Tactic.locationWildcard, `Lean.Parser.Tactic.discharger,
    `Lean.Parser.Tactic.configItem, `Lean.Parser.Tactic.posConfigItem,
    `Lean.Parser.Tactic.negConfigItem,
    `Lean.Parser.Tactic.omega, `Lean.Parser.Tactic.tacticBv_omega,
    `tacticDecreasing_tactic, `tacticDecreasing_trivial,
    `tacticDecreasing_trivial_pre_omega, `tacticDecreasing_with_,
    `tacticSimp_wf, `tacticClean_wf,
    `tacticGet_elem_tactic, `tacticGet_elem_tactic_trivial,
    `Array.tacticArray_get_dec, `Array.tacticArray_mem_dec,
    `List.tacticSizeOf_list_dec,
    `Lean.Parser.Tactic.funCases, `Lean.Parser.Tactic.funInduction,
    `Lean.Parser.Tactic.rcases, `Lean.Parser.Tactic.rintro,
    `Lean.Parser.Tactic.obtain,
    `Lean.Parser.Tactic.rcasesPatLo, `Lean.Parser.Tactic.rcasesPatMed,
    `Lean.Parser.Tactic.rcasesPat.ignore, `Lean.Parser.Tactic.rcasesPat.paren,
    `Lean.Parser.Tactic.rcasesPat.clear, `Lean.Parser.Tactic.rcasesPat.explicit,
    `Lean.Parser.Tactic.rcasesPat.tuple, `Lean.Parser.Tactic.rcasesPat.one,
    `Lean.Parser.Tactic.rintroPat.one, `Lean.Parser.Tactic.rintroPat.binder]

/-- Term, `doElem`, and declaration-value meta/debug/panic/contract/quotation
syntax kinds rejected anywhere in a target specification.

`Lean.includeStr` and `Lean.byElab` use double-backtick resolution so renames
in `Init` fail inspector compilation. This denylist is an interim guard pending
migration of specification term/`doElem` inspection to a closed allowlist
mirroring Pass 1 (`allowedTrustedSyntaxKinds`). -/
def forbiddenSpecTermKinds : NameSet := .ofList [
  ``Lean.includeStr, ``Lean.byElab,
  ``Parser.Term.sorry, ``Parser.Term.unsafe,
  ``Parser.Term.quotedName, ``Parser.Term.doubleQuotedName,
  ``Parser.Term.binderTactic,
  `Lean.modCast,
  `Lean.Parser.Term.panic, `Lean.Parser.Term.unreachable,
  `Lean.Parser.Term.assert, `Lean.Parser.Term.debugAssert,
  `Lean.Parser.Term.doAssert, `Lean.Parser.Term.doAssertion,
  `Lean.Parser.Term.doDebugAssert,
  `«term__[_]_!»,
  `Lean.Parser.Term.doWhile, `Lean.Parser.Term.doRepeat,
  `Lean.Parser.Term.doRepeatUntil,
  `Lean.Parser.Command.contractDeclVal,
  `Lean.Parser.Command.requiresClause,
  `Lean.Parser.Command.ensuresClause,
  `Lean.Parser.Command.computedFields,
  `Lean.Parser.Command.computedField,
  `«term∎»,
  `Std.DTreeMap.Internal.Impl.«term✓»,
  `Lean.Parser.Term.dbgTrace, `Lean.Parser.Term.idbg,
  `Lean.Parser.Term.doDbgTrace, `Lean.Parser.Term.doIdbg,
  `Lean.Parser.Term.matchExpr, `Lean.Parser.Term.letExpr,
  `Lean.Parser.Term.doMatchExpr, `Lean.Parser.Term.doLetExpr,
  `Lean.Parser.Term.doLetMetaExpr, `Lean.Parser.Term.showTermElabImpl,
  `Lean.Parser.Tactic.showTermElab, `Lean.Parser.Term.declName,
  `Lean.Parser.Term.withDeclName, `Lean.Parser.Term.privateDecl,
  `Lean.Parser.Term.leading_parser, `Lean.Parser.Term.trailing_parser,
  `Lean.Parser.Term.elabToSyntax, `Lean.«termMacro.trace[_]_»,
  `Lean.Parser.Syntax.exact?, `Lean.termEval_prec_, `Lean.termEval_prio_,
  `termPrintln!__, `Lean.Parser.Term.dynamicQuot,
  `Lean.Parser.Term.precheckedQuot,
  `Lean.Parser.Term.logNamedErrorMacro,
  `Lean.Parser.Term.logNamedErrorAtMacro,
  `Lean.Parser.Term.logNamedWarningMacro,
  `Lean.Parser.Term.logNamedWarningAtMacro,
  `Lean.Parser.Term.throwNamedErrorMacro,
  `Lean.Parser.Term.throwNamedErrorAtMacro,
  `Lean.Parser.Term.defaultOrOfNonempty,
  `Lean.Parser.Term.valueOf,
  `Lean.Parser.Term.letMVar,
  `Lean.Parser.Term.waitIfTypeMVar,
  `Lean.Parser.Term.waitIfTypeContainsMVar,
  `Lean.Parser.Term.waitIfContainsMVar,
  `Lean.Parser.Term.waitForExpectedType,
  `Lean.Parser.Term.clear,
  `Lean.Parser.Term.noErrorIfUnused,
  `Lean.Parser.Term.typeOf,
  `Lean.Parser.Term.ensureTypeOf,
  `Lean.Parser.Term.ensureExpectedType,
  `Lean.Parser.Term.noImplicitLambda,
  `Lean.Parser.Term.structInstDefault,
  `Lean.Parser.Term.forInMacro,
  `Lean.Parser.Term.forInMacro']

/-- Return `true` when `k` is a syntax quotation node (`*.quot`/`*.quotSeq`). -/
def isQuotationKind (k : SyntaxNodeKind) : Bool :=
  match k with
  | .str _ "quot" | .str _ "quotSeq" => true
  | _ => false

/-- Return `true` when any component of `id` is `"_unsafe_rec"`. -/
def hasUnsafeRecComponent (id : Name) : Bool :=
  id.components.any fun
    | .str .anonymous seg => seg == "_unsafe_rec"
    | _ => false

/-- Return `true` when any string component of `id` belongs to
`forbiddenSpecIdentifierComponents` (catching bare references, qualified
paths, dot-projections such as `pos.sliceOrPanic`, and `open`/`export`
items). -/
def hasForbiddenSpecIdentComponent (id : Name) : Bool :=
  id.components.any fun
    | .str .anonymous seg => forbiddenSpecIdentifierComponents.contains seg
    | _ => false

/-- Extract `(commandLikeKinds, tacticLikeKinds)` dynamically from
`Parser.parserExtension` on `env`. -/
def collectSpecParserSets (env : Environment) : IO (NameSet × NameSet) := do
  let cats := (Parser.parserExtension.getState env).categories
  let some cmdCat := cats.find? `command
    | throw <| IO.userError "missing command parser category"
  let commandLikeKinds : NameSet :=
    cmdCat.kinds.foldl (init := {}) fun acc k _ => acc.insert k
  let tacticLikeKinds : NameSet :=
    cats.foldl (init := {}) fun acc catName cat =>
      if nonTacticSpecCategories.contains catName then acc
      else cat.kinds.foldl (init := acc) fun inner k _ => inner.insert k
  return (commandLikeKinds, tacticLikeKinds)

/-- Return `true` if `s` is an empty `null` node or a single priority literal
(`num`, `prioHigh`, `prioLow`, `prioDefault`, `prioMid`). -/
def isSpecPrioOpt (s : Syntax) : Bool :=
  if s.isOfKind nullKind && s.getArgs.isEmpty then true
  else if s.isOfKind nullKind && s.getArgs.size == 1 then
    let k := s.getArgs[0]!.getKind
    k == numLitKind ||
      [`prioHigh, `prioLow, `prioDefault, `prioMid].contains k
  else false

/-- Validate a `Parser.Term.attrInstance` node inside a target specification:
permit only empty or `local` `attrKind` (never `scoped`), permit global
`@[expose]` strictly in `module` mode, and dispatch strictly over the allowed
attribute kinds. -/
def validateSpecAttrInstance (args : Array Syntax) (isModule : Bool := false) :
    IO Unit := do
  unless args.size == 2 do
    fail "unsupported attribute instance shape in specification"
  let attrKind := args[0]!
  unless attrKind.isOfKind ``Parser.Term.attrKind &&
      attrKind.getArgs.size == 1 do
    fail "unsupported attribute kind in specification"
  let kindOpt := attrKind.getArgs[0]!
  unless kindOpt.isOfKind nullKind &&
      (kindOpt.getArgs.isEmpty ||
        (kindOpt.getArgs.size == 1 &&
          kindOpt.getArgs[0]!.isOfKind ``Parser.Term.local)) do
    fail "only global or local attributes are allowed in specification"
  let attr := args[1]!
  let ak := attr.getKind
  if ak == ``Parser.Attr.simple then
    let attrName := attr[0].getId
    let ok := allowedSpecSimpleAttrs.contains attrName ||
      (isModule && attrName == `expose && kindOpt.getArgs.isEmpty)
    unless ok do
      fail s!"unsupported attribute {attrName} in specification"
    unless attr[1].isOfKind nullKind && attr[1].getArgs.isEmpty do
      fail s!"unsupported arguments on attribute {attrName} in specification"
  else if ak == `Lean.Parser.Attr.simp then
    let aArgs := attr.getArgs
    unless aArgs.size == 4 do
      fail "unsupported simp attribute shape in specification"
    let okPost := aArgs[1]!.isOfKind nullKind &&
      (aArgs[1]!.getArgs.isEmpty ||
        (aArgs[1]!.getArgs.size == 1 &&
          match aArgs[1]!.getArgs[0]! with
          | .atom _ "↓" | .atom _ "↑" => true
          | _ => false))
    let okInv := aArgs[2]!.isOfKind nullKind &&
      (aArgs[2]!.getArgs.isEmpty ||
        (aArgs[2]!.getArgs.size == 1 &&
          match aArgs[2]!.getArgs[0]! with
          | .atom _ "←" | .atom _ "<-" => true
          | _ => false))
    unless okPost && okInv && isSpecPrioOpt aArgs[3]! do
      fail "unsupported arguments on simp attribute in specification"
  else if ak == ``Parser.Attr.instance then
    unless attr.getArgs.size == 2 && isSpecPrioOpt attr[1] do
      fail "unsupported arguments on instance attribute in specification"
  else if ak == ``Parser.Attr.ext then
    let aArgs := attr.getArgs
    unless aArgs.size >= 1 &&
        (aArgs.extract 1 aArgs.size).all fun c =>
          isSpecPrioOpt c ||
            (c.isOfKind nullKind && c.getArgs.size == 1 &&
              match c.getArgs[0]! with
              | .atom _ "flat" => true
              | _ => false) do
      fail "unsupported arguments on ext attribute in specification"
  else if ak == ``Parser.Attr.specialize then
    unless attr.getArgs.size == 2 && attr[1].isOfKind nullKind &&
        attr[1].getArgs.all fun c =>
          c.isOfKind numLitKind ||
            (c.isIdent && isValidSourceIdent c.getId &&
              !hasUnsafeRecComponent c.getId &&
              !hasBangComponent c.getId &&
              !hasForbiddenSpecIdentComponent c.getId &&
              !forbiddenSpecRootNamespaces.contains c.getId.getRoot) do
      fail "unsupported arguments on specialize attribute in specification"
  else
    fail s!"unsupported attribute kind {ak} in specification"

/-- Validate a `Parser.Command.sectionHeader` arity-independently: in
non-`module` specifications every child must be `null #[]` or
`null #[atom "noncomputable"]`; `module`-mode specifications additionally admit
`public` and `@[expose]`. -/
def validateSpecSectionHeader (args : Array Syntax)
    (isModule : Bool := false) : IO Unit := do
  for child in args do
    let ok := child.isOfKind nullKind &&
      (child.getArgs.isEmpty ||
        (child.getArgs.size == 1 &&
          match child.getArgs[0]! with
          | .atom _ "noncomputable" => true
          | .atom _ "public" => isModule
          | _ => false) ||
        (isModule && child.getArgs.size == 3 &&
          match child.getArgs[0]!, child.getArgs[1]!, child.getArgs[2]! with
          | .atom _ "@[", .atom _ "expose", .atom _ "]" => true
          | _, _, _ => false))
    unless ok do
      fail "unsupported section/namespace modifier in specification"

/-- Validate `Command.set_option` (`args.size == 4`) or `Term.set_option`
(`args.size == 6`) against the closed specification option policy. -/
def validateSpecSetOption (args : Array Syntax) : IO Unit := do
  unless args.size == 4 || args.size == 6 do
    fail "unsupported set_option shape in specification"
  unless args[2]!.isOfKind nullKind && args[2]!.getArgs.isEmpty do
    fail "unsupported set_option shape in specification"
  let optName := args[1]!.getId
  let valStx := args[3]!
  if optName == `maxHeartbeats || optName == `maxRecDepth then
    unless valStx.isOfKind numLitKind do
      fail s!"option {optName} requires a numeric literal in specification"
  else if (`linter).isPrefixOf optName then
    let isBoolLit := match valStx with
      | .atom _ "true" | .atom _ "false" => true
      | .ident _ _ `true _ | .ident _ _ `false _ => true
      | _ => false
    unless isBoolLit do
      fail s!"option {optName} requires a boolean literal in specification"
  else
    fail s!"unsupported option {optName} in specification"

/-- Validate `Lean.Parser.Tactic.decide` config items: admit bare `decide` or
only `+kernel`, `-kernel`, `+revert`, and `-revert` (rejecting `+native`,
`-native`, and `(config := ...)`). -/
def validateSpecDecideTactic (args : Array Syntax) : IO Unit := do
  unless args.size == 2 && args[1]!.isOfKind `Lean.Parser.Tactic.optConfig &&
      args[1]!.getArgs.size == 1 do
    fail "unsupported decide tactic shape in specification"
  for item in args[1]![0].getArgs do
    unless item.isOfKind `Lean.Parser.Tactic.configItem &&
        item.getArgs.size == 1 do
      fail "unsupported decide config item in specification"
    let inner := item[0]
    let ik := inner.getKind
    unless (ik == `Lean.Parser.Tactic.posConfigItem ||
        ik == `Lean.Parser.Tactic.negConfigItem) && inner.getArgs.size == 2 do
      fail "unsupported decide config modifier in specification"
    let opt := inner[1].getId
    unless opt == `kernel || opt == `revert do
      fail s!"unsupported decide config option {opt} in specification"

/-- Reject `ns` if its root belongs to `forbiddenSpecRootNamespaces`. -/
def rejectForbiddenSpecNamespace (how : String) (ns : Name) : IO Unit := do
  if isForbiddenPureNamespace ns (banLeanRoot := true) then
    fail s!"cannot {how} forbidden namespace {ns} in specification"

/-- Reject `ns` whenever `rejectForbiddenSpecNamespace` rejects it (forbidden
pure roots, `Lean`, and `forbiddenSysUvPrefixes` sub-scopes such as
`Init.System` or `Internal.UV`), or when its root belongs to
`forbiddenSpecDeclRootNamespaces`. Both checks strip a leading `_root_`. -/
def rejectForbiddenSpecDeclNamespace (how : String) (ns : Name) : IO Unit := do
  rejectForbiddenSpecNamespace how ns
  let u := stripLeadingRootPrefix ns
  if forbiddenSpecDeclRootNamespaces.contains u.getRoot then
    fail s!"cannot {how} reserved namespace {ns} in specification"

/-- Validate one resolved `(ns, itemId)` reference introduced by `openOnly`,
`openRenaming`, or `export` inside a specification (`full := ns ++ itemId`). -/
def checkSpecQualifiedItem (how : String) (ns itemId : Name) : IO Unit := do
  if ns == `System.Platform then
    let full := ns ++ itemId
    unless allowedSystemPlatformDecls.contains full do
      fail s!"disallowed {how} item {full} in specification"
  else
    rejectForbiddenSpecNamespace how ns
    let full := ns ++ itemId
    if hasUnsafeRecComponent full || hasBangComponent full ||
        hasForbiddenSpecIdentComponent full ||
        forbiddenSpecIdentifiers.contains full ||
        isForbiddenPureNamespace full (banLeanRoot := true) then
      unless allowedSystemPlatformDecls.contains full do
        fail s!"disallowed {how} item {full} in specification"

/-- Validate an alias identifier `rawAlias` created by `export`
(`currNs ++ itemId`) or `open ... renaming fromId -> toId` (`toId`) in a
specification against `rejectForbiddenSpecDeclNamespace` (on every prefix)
and `forbiddenSpecIdentifiers`. -/
def validateSpecAliasTarget (how : String) (rawAlias : Name) : IO Unit := do
  let rec checkPrefixes : Name → IO Unit
    | .anonymous => pure ()
    | n@(.str p _) => do
      checkPrefixes p
      rejectForbiddenSpecDeclNamespace s!"{how} alias" n
    | n => rejectForbiddenSpecDeclNamespace s!"{how} alias" n
  let aliasName := stripLeadingRootPrefix rawAlias
  checkPrefixes aliasName
  if forbiddenSpecIdentifiers.contains aliasName then
    fail s!"disallowed {how} alias {aliasName} in specification"

/-- Validate an `open` declaration node (`openSimple`, `openOnly`, `openHiding`,
`openRenaming`, `openScoped`) against `forbiddenSpecRootNamespaces`, allowing
`open System.Platform (numBits ...)` strictly for `allowedSystemPlatformDecls`,
and return the updated `(parserEnv, openDecls)`. -/
def validateSpecOpenDecl (currNs : Name) (openDecls : List OpenDecl)
    (parserEnv : Environment) (openDecl : Syntax) :
    IO (Environment × List OpenDecl) := do
  let hasSimple (ods : List OpenDecl) (ns : Name) : Bool :=
    ods.any fun
      | OpenDecl.simple existing _ => existing == ns
      | _ => false
  let addSimple (ods : List OpenDecl) (ns : Name) : List OpenDecl :=
    if hasSimple ods ns then ods else OpenDecl.simple ns [] :: ods
  let k := openDecl.getKind
  if k == ``Parser.Command.openSimple then
    let mut env := parserEnv
    let mut ods := openDecls
    for idStx in openDecl[0].getArgs do
      let id := idStx.getId
      unless isValidSourceIdent id && !hasUnsafeRecComponent id do
        fail s!"invalid open identifier {id} in specification"
      let candidates := candidateOpenNamespaces currNs ods id
      let mut added := false
      for ns in candidates do
        rejectForbiddenSpecNamespace "open" ns
        if env.isNamespace ns then
          ods := addSimple ods ns
          env := Parser.parserExtension.activateScoped env ns
          added := true
      if !added then
        let stripped := id.replacePrefix rootNamespace .anonymous
        rejectForbiddenSpecNamespace "open" stripped
        ods := addSimple ods stripped
    return (env, ods)
  else if k == ``Parser.Command.openOnly then
    let nsId := openDecl[0].getId
    unless isValidSourceIdent nsId && !hasUnsafeRecComponent nsId do
      fail s!"invalid open namespace {nsId} in specification"
    let itemIds := openDecl[2].getArgs.map Syntax.getId
    for itemId in itemIds do
      unless isValidSourceIdent itemId && !hasUnsafeRecComponent itemId &&
          !hasBangComponent itemId &&
          !hasForbiddenSpecIdentComponent itemId do
        fail s!"invalid open item {itemId} in specification"
    let candidates := candidateOpenNamespaces currNs openDecls nsId
    let mut ods := openDecls
    for ns in candidates do
      if ns == `System.Platform && itemIds.isEmpty then
        fail "cannot open System.Platform without explicit allowed items"
      else if itemIds.isEmpty then
        rejectForbiddenSpecNamespace "open" ns
      for itemId in itemIds do
        checkSpecQualifiedItem "open" ns itemId
        ods := OpenDecl.explicit itemId (ns ++ itemId) :: ods
    return (parserEnv, ods)
  else if k == ``Parser.Command.openHiding then
    let nsId := openDecl[0].getId
    unless isValidSourceIdent nsId && !hasUnsafeRecComponent nsId do
      fail s!"invalid open namespace {nsId} in specification"
    for idStx in openDecl[2].getArgs do
      let hid := idStx.getId
      unless isValidSourceIdent hid && !hasUnsafeRecComponent hid do
        fail s!"invalid open hiding identifier {hid} in specification"
    let candidates := candidateOpenNamespaces currNs openDecls nsId
    let mut env := parserEnv
    let mut ods := openDecls
    let mut added := false
    for ns in candidates do
      rejectForbiddenSpecNamespace "open" ns
      if env.isNamespace ns then
        ods := addSimple ods ns
        env := Parser.parserExtension.activateScoped env ns
        added := true
    if !added then
      let stripped := nsId.replacePrefix rootNamespace .anonymous
      rejectForbiddenSpecNamespace "open" stripped
      ods := addSimple ods stripped
    return (env, ods)
  else if k == ``Parser.Command.openRenaming then
    let nsId := openDecl[0].getId
    unless isValidSourceIdent nsId && !hasUnsafeRecComponent nsId do
      fail s!"invalid open namespace {nsId} in specification"
    let mut pairs : Array (Name × Name) := #[]
    for itemStx in openDecl[2].getSepArgs do
      unless itemStx.isOfKind ``Parser.Command.openRenamingItem &&
          itemStx.getNumArgs >= 3 &&
          itemStx[0].isIdent && itemStx[2].isIdent do
        fail "invalid open renaming item in specification"
      let fromId := itemStx[0].getId
      let toId := itemStx[2].getId
      unless isValidSourceIdent fromId && !hasUnsafeRecComponent fromId &&
          !hasBangComponent fromId &&
          !hasForbiddenSpecIdentComponent fromId &&
          isValidSourceIdent toId && !hasUnsafeRecComponent toId &&
          !hasBangComponent toId &&
          !hasForbiddenSpecIdentComponent toId do
        fail (s!"invalid open renaming item {fromId} -> {toId} " ++
          "in specification")
      validateSpecAliasTarget "open renaming" toId
      pairs := pairs.push (fromId, toId)
    let candidates := candidateOpenNamespaces currNs openDecls nsId
    let mut ods := openDecls
    let mut added := false
    for ns in candidates do
      if pairs.isEmpty then
        rejectForbiddenSpecNamespace "open" ns
      for (fromId, toId) in pairs do
        checkSpecQualifiedItem "open" ns fromId
        if parserEnv.isNamespace ns then
          ods := OpenDecl.explicit toId (ns ++ fromId) :: ods
          added := true
    if !added then
      let stripped := nsId.replacePrefix rootNamespace .anonymous
      if pairs.isEmpty then
        rejectForbiddenSpecNamespace "open" stripped
      for (fromId, toId) in pairs do
        checkSpecQualifiedItem "open" stripped fromId
        ods := OpenDecl.explicit toId (stripped ++ fromId) :: ods
    return (parserEnv, ods)
  else if k == ``Parser.Command.openScoped then
    let mut env := parserEnv
    for idStx in openDecl[1].getArgs do
      let id := idStx.getId
      unless isValidSourceIdent id && !hasUnsafeRecComponent id do
        fail s!"invalid open scoped identifier {id} in specification"
      let candidates := candidateOpenNamespaces currNs openDecls id
      for ns in candidates do
        rejectForbiddenSpecNamespace "open scoped" ns
        if env.isNamespace ns then
          env := Parser.parserExtension.activateScoped env ns
    return (env, openDecls)
  else
    fail s!"unsupported open form {k} in specification"

/-- Resolve `targetName` through foundation/imported `Lean.aliasExtension`
entries and lexical `OpenDecl.explicit` aliases (both exact matches and
prefix-renamed namespace aliases such as
`open Std renaming Stream -> Bar.S`), returning every reachable target name
starting with `targetName`. -/
def resolveSpecExportTargets (parserEnv : Environment)
    (openDecls : List OpenDecl) (targetName : Name) : List Name :=
  let root := targetName.replacePrefix rootNamespace .anonymous
  Id.run do
    let mut resolvedTargets : List Name := []
    let mut openSeen : NameSet := {}
    let mut openQueue : List Name := [root]
    while !openQueue.isEmpty do
      let cur :: rest := openQueue | break
      openQueue := rest
      if openSeen.contains cur then
        continue
      openSeen := openSeen.insert cur
      resolvedTargets := cur :: resolvedTargets
      for aliasTarget in Lean.getAliases parserEnv cur false do
        let nextName := aliasTarget.replacePrefix rootNamespace .anonymous
        if !openSeen.contains nextName then
          openQueue := nextName :: openQueue
      let u := stripLeadingRootPrefix cur
      for od in openDecls do
        match od with
        | OpenDecl.explicit aliasId resolved =>
          let aliasUser := stripLeadingRootPrefix aliasId
          let next? : Option Name :=
            if aliasUser == u then
              some (resolved.replacePrefix rootNamespace .anonymous)
            else if aliasUser != u && aliasUser.isPrefixOf u then
              let suffix := u.replacePrefix aliasUser .anonymous
              some ((resolved ++ suffix).replacePrefix rootNamespace .anonymous)
            else
              none
          if let some nextName := next? then
            if !openSeen.contains nextName then
              openQueue := nextName :: openQueue
        | _ => pure ()
    return resolvedTargets.reverse

/-- Validate `export ns (id1 ...)` in a specification using the same namespace
and `System.Platform` policy as `openOnly`, plus metadata and transitive
non-theorem dependency validation when the resolved declaration exists in
`parserEnv`. -/
def validateSpecExport (parserEnv : Environment) (currNs : Name)
    (openDecls : List OpenDecl) (args : Array Syntax) : IO Unit := do
  unless args.size == 5 do
    fail "unsupported export shape in specification"
  let nsId := args[1]!.getId
  unless isValidSourceIdent nsId && !hasUnsafeRecComponent nsId do
    fail s!"invalid export namespace {nsId} in specification"
  let itemIds := args[3]!.getArgs.map Syntax.getId
  for itemId in itemIds do
    unless isValidSourceIdent itemId && !hasUnsafeRecComponent itemId &&
        !hasBangComponent itemId &&
        !hasForbiddenSpecIdentComponent itemId do
      fail s!"invalid export item {itemId} in specification"
  let badExportName (banOptParam : Bool) (cand : Name) : Bool :=
    let u := stripRootAndPrivatePrefixes cand
    let idHit := if banOptParam then forbiddenSpecIdentifiers.contains u
      else forbiddenPureIdentifiers.contains u || u == `sorryAx
    hasMalformedRootOrPrivate u ||
      (!(allowedSystemPlatformDecls.contains u) &&
        (isForbiddenPureNamespace u (banLeanRoot := true) || idHit ||
          hasForbiddenSpecIdentComponent u || hasBangComponent u ||
          hasUnsafeRecComponent u || isAutoParamConst u))
  let isAllowedSysPlatTransitive (u : Name) : Bool :=
    u.getRoot == `System &&
      allowedSystemPlatformDecls.any fun ok => u == ok || ok.isPrefixOf u
  let badTransitiveDepConst (cand : Name) : Bool :=
    let u := stripRootAndPrivatePrefixes cand
    hasMalformedRootOrPrivate u ||
      (!isAllowedSysPlatTransitive u &&
        (isForbiddenPureNamespace u (banLeanRoot := true) ||
          forbiddenPureIdentifiers.contains u || u == `repeatM ||
          isAutoParamConst u))
  let exportNss := candidateOpenNamespaces currNs openDecls nsId
  for ns in exportNss do
    if ns == `System.Platform && itemIds.isEmpty then
      fail "cannot export System.Platform without explicit allowed items"
    else if itemIds.isEmpty then
      rejectForbiddenSpecNamespace "export" ns
    for itemId in itemIds do
      checkSpecQualifiedItem "export" ns itemId
  for ns in exportNss do
    for itemId in itemIds do
      let targetName := (ns ++ itemId).replacePrefix rootNamespace .anonymous
      let resolvedTargets :=
        resolveSpecExportTargets parserEnv openDecls targetName
      for resolvedTarget in resolvedTargets do
        -- Syntactic `ns ++ itemId` checks ran in `checkSpecQualifiedItem`;
        -- validate alias-resolved targets here so that guard stays distinct.
        if resolvedTarget != targetName && badExportName true resolvedTarget then
          fail s!"disallowed export target {resolvedTarget} in specification"
        if let some ci := parserEnv.find? resolvedTarget then
          let checkConstMeta (depCi : ConstantInfo) (suffix : String) : IO Unit := do
            let subj :=
              if resolvedTarget == targetName then s!"{targetName}{suffix}"
              else s!"{targetName} (resolving to {resolvedTarget}){suffix}"
            if depCi.isUnsafe then
              fail s!"disallowed unsafe export target {subj} in specification"
            if depCi.isPartial then
              fail s!"disallowed partial export target {subj} in specification"
            let depUser := stripRootAndPrivatePrefixes depCi.name
            if depCi matches .axiomInfo _ &&
                !(depUser == ``propext ||
                  depUser == ``Classical.choice ||
                  depUser == ``Quot.sound) then
              fail s!"disallowed axiom export target {subj} in specification"
            if depCi matches .opaqueInfo _ &&
                !allowedSystemPlatformDecls.contains depUser then
              fail s!"disallowed opaque export target {subj} in specification"
          checkConstMeta ci ""
          if badExportName true ci.name then
            fail s!"disallowed export target {resolvedTarget} in specification"
          for used in ci.type.getUsedConstants do
            if badExportName false used then
              fail (s!"disallowed export target {resolvedTarget} referencing " ++
                s!"{used} in specification")
          unless allowedSystemPlatformDecls.contains resolvedTarget do
            let mut seen : NameSet := {}
            let mut queue : List Name := [resolvedTarget]
            while !queue.isEmpty do
              let cur :: rest := queue | break
              queue := rest
              if seen.contains cur then
                continue
              seen := seen.insert cur
              if let some depCi := parserEnv.find? cur then
                if cur != resolvedTarget then
                  checkConstMeta depCi s!" referencing {cur}"
                  if badTransitiveDepConst cur then
                    fail (s!"disallowed export target {resolvedTarget} referencing " ++
                      s!"{cur} in specification")
                for used in depCi.type.getUsedConstants do
                  if !seen.contains used then
                    queue := used :: queue
                if !(depCi matches .thmInfo _) then
                  if let some val := depCi.value? (allowOpaque := false) then
                    for used in val.getUsedConstants do
                      if !seen.contains used then
                        queue := used :: queue
  for itemId in itemIds do
    validateSpecAliasTarget "export" (currNs ++ itemId)

/-- Return `true` when normalized compiled alias name `aliasUser`
(`stripRootAndPrivatePrefixes aliasName`) violates
`TargetRole::Specification` namespace or identifier restrictions. -/
def isForbiddenSpecAliasUser (aliasUser : Name) : Bool :=
  forbiddenSpecDeclRootNamespaces.contains aliasUser.getRoot ||
    isForbiddenPureNamespace aliasUser (banLeanRoot := true) ||
    forbiddenSpecIdentifiers.contains aliasUser ||
    hasForbiddenSpecIdentComponent aliasUser ||
    hasBangComponent aliasUser ||
    hasUnsafeRecComponent aliasUser

/-- Return `true` when `u` lies beneath a child module of `specModName`. -/
def isShadowedByOtherTargetMod (otherTargetMods : Array Name)
    (specModName u : Name) : Bool :=
  otherTargetMods.any fun other =>
    other != specModName && specModName.isPrefixOf other &&
      (other == u || other.isPrefixOf u)

/-- Return `true` iff `ns` sits on `specModName`'s `Specs.*` namespace path
without overlapping a child target module in `otherTargetMods`. -/
def isOwnSpecsNs (specModName ns : Name)
    (otherTargetMods : Array Name := #[]) : Bool :=
  let u := stripLeadingRootPrefix ns
  specModName.getRoot == `Specs && specModName != `Specs &&
    !isShadowedByOtherTargetMod otherTargetMods specModName u &&
    (u.isPrefixOf specModName || specModName.isPrefixOf u)

/-- Return `true` iff `decl` lies under `specModName` (`Specs.*`) and not under
any child target module in `otherTargetMods`. -/
def isOwnSpecsDecl (specModName decl : Name)
    (otherTargetMods : Array Name := #[]) : Bool :=
  let u := stripLeadingRootPrefix decl
  specModName.getRoot == `Specs && specModName != `Specs &&
    !isShadowedByOtherTargetMod otherTargetMods specModName u &&
    specModName.isPrefixOf u

/-- Push `namespace`/`section` scopes for `"spec-preflight"`, rejecting every
namespace refused by `rejectForbiddenSpecDeclNamespace` (except `specModName`'s
own `Specs.*` namespace path) and activating scoped parser extensions when
entering an existing (non-reserved) namespace. -/
def pushSpecScopes (isNewNamespace : Bool) (header : Name)
    (parserEnv : Environment) (scopes : List ParseScope)
    (specModName : Name := .anonymous)
    (otherTargetMods : Array Name := #[]) :
    IO (Environment × List ParseScope) := do
  match header with
  | .anonymous => return (parserEnv, scopes)
  | .str p seg =>
    let (parserEnv, scopes) ←
      pushSpecScopes isNewNamespace p parserEnv scopes specModName
        otherTargetMods
    let top := scopes.head!
    let newNs := if isNewNamespace then Name.mkStr top.currNamespace seg
      else top.currNamespace
    if isNewNamespace then
      unless isOwnSpecsNs specModName newNs otherTargetMods do
        rejectForbiddenSpecDeclNamespace "enter" newNs
    let mut env := parserEnv.registerNamespace newNs
    env := Parser.parserExtension.pushScope env
    if isNewNamespace && parserEnv.isNamespace newNs then
      env := Parser.parserExtension.activateScoped env newNs
    let newScope : ParseScope :=
      { top with header := seg, currNamespace := newNs }
    return (env, newScope :: scopes)
  | _ => fail s!"invalid scope name {header}"

/-- Check that declaration identifier `id` and every namespace prefix of `id`
pass `rejectForbiddenSpecDeclNamespace` (permitting `specModName`'s own
`Specs.*` claim declarations), and register each prefix in `parserEnv`. -/
def checkSpecDeclNamespace (currNs : Name) (id : Name)
    (parserEnv : Environment) (specModName : Name := .anonymous)
    (otherTargetMods : Array Name := #[]) :
    IO Environment := do
  if (`_root_).isPrefixOf id then
    fail s!"invalid _root_ declaration identifier {id} in specification"
  let fullDecl := (currNs ++ id).replacePrefix rootNamespace .anonymous
  let rec walkPrefix (ns : Name) (env : Environment) :
      IO (Name × Environment) := do
    match ns with
    | .anonymous => return (currNs, env)
    | .str p seg =>
      let (base, env) ← walkPrefix p env
      let full := Name.mkStr base seg
      unless isOwnSpecsNs specModName full otherTargetMods do
        rejectForbiddenSpecDeclNamespace "declare in" full
      return (full, env.registerNamespace full)
    | _ => fail s!"invalid declaration namespace {id} in specification"
  match id with
  | .str .anonymous seg =>
    let full := Name.mkStr currNs seg
    unless isOwnSpecsDecl specModName full otherTargetMods do
      rejectForbiddenSpecDeclNamespace "declare" full
    return parserEnv
  | .str pre _ =>
    let (_, env) ← walkPrefix pre parserEnv
    unless isOwnSpecsDecl specModName fullDecl otherTargetMods do
      rejectForbiddenSpecDeclNamespace "declare" fullDecl
    return env
  | _ => return parserEnv

/-- Return `true` if `openDecl` activates scoped parser extensions in Lean 4
(`open N`, `open N hiding ...`, and `open scoped N`). -/
def openActivatesScoped (openDecl : Syntax) : Bool :=
  openDecl.isOfKind ``Parser.Command.openSimple ||
    openDecl.isOfKind ``Parser.Command.openHiding ||
    openDecl.isOfKind ``Parser.Command.openScoped

/-- Collect `OpenDecl.explicit` alias entries introduced by `export` commands
(including inside nested `Command.in` and `Command.mutual` wrappers) under
lexical scope `(currNs, openDecls, parserEnv)`. -/
partial def collectSpecExportDecls (currNs : Name) (openDecls : List OpenDecl)
    (parserEnv : Environment) (stx : Syntax) : IO (List OpenDecl) := do
  let k := stx.getKind
  if k == ``Parser.Command.export then
    let nsId := stx[1].getId
    let itemIds := stx[3].getArgs.map Syntax.getId
    let mut exported : List OpenDecl := []
    for ns in candidateOpenNamespaces currNs openDecls nsId do
      for itemId in itemIds do
        for target in
            resolveSpecExportTargets parserEnv openDecls (ns ++ itemId) do
          exported := OpenDecl.explicit itemId target :: exported
    return exported
  else if k == ``Parser.Command.in then
    let (tmpEnv, tmpOpen) ←
      if stx[0].isOfKind ``Parser.Command.open then
        validateSpecOpenDecl currNs openDecls parserEnv stx[0][1]
      else
        pure (parserEnv, openDecls)
    collectSpecExportDecls currNs tmpOpen tmpEnv stx[2]
  else if k == ``Parser.Command.mutual then
    let mut mutEnv := parserEnv
    let mut mutOpen := openDecls
    let mut exported : List OpenDecl := []
    for child in stx[1].getArgs do
      if child.isOfKind ``Parser.Command.open then
        let (nextEnv, nextOpen) ←
          validateSpecOpenDecl currNs mutOpen mutEnv child[1]
        mutEnv := nextEnv
        mutOpen := nextOpen
      else
        let childExports ← collectSpecExportDecls currNs mutOpen mutEnv child
        mutOpen := childExports ++ mutOpen
        exported := childExports ++ exported
    return exported
  else
    return []

/-- Recursively validate a specification AST node `s` under lexical scope
`(currNs, openDecls)` and dynamic `(commandLikeKinds, tacticLikeKinds)`. -/
partial def inspectSpecSyntax (commandLikeKinds tacticLikeKinds : NameSet)
    (parserEnv : Environment) (currNs : Name) (openDecls : List OpenDecl)
    (s : Syntax) (isModule : Bool := false)
    (specModName : Name := .anonymous)
    (otherTargetMods : Array Name := #[]) : IO Unit := do
  match s with
  | .missing => fail "unexpected missing syntax node in specification"
  | .atom _ _ => pure ()
  | .ident _ _ val _ =>
    unless isValidSourceIdent val do
      fail s!"invalid identifier {val} in specification"
    if hasUnsafeRecComponent val then
      fail s!"disallowed _unsafe_rec identifier {val} in specification"
    let checkSpecIdent (cand : Name) : IO Unit := do
      if hasForbiddenSpecIdentComponent cand || hasBangComponent cand then
        fail s!"disallowed identifier {val} in specification"
      if forbiddenSpecIdentifiers.contains cand then
        fail s!"disallowed identifier {val} in specification"
      if isForbiddenPureNamespace cand (banLeanRoot := true) then
        unless allowedSystemPlatformDecls.contains cand do
          fail s!"disallowed reference {val} in specification"
    checkSpecIdent val
    for cand in candidateOpenNamespaces currNs openDecls val do
      checkSpecIdent cand
  | .node _ k args =>
    if k != nullKind then
      if forbiddenSpecModifierKinds.contains k ||
          (!isModule && k == ``Parser.Command.public) then
        fail s!"disallowed modifier {k} in specification"
      if forbiddenSpecTermKinds.contains k || isQuotationKind k then
        fail s!"disallowed syntax {k} in specification"
      if commandLikeKinds.contains k then
        unless allowedSpecCommandKinds.contains k do
          fail s!"unsupported command {k} in specification"
      if tacticLikeKinds.contains k || (`Lean.Parser.Tactic).isPrefixOf k then
        unless allowedSpecTacticKinds.contains k do
          fail s!"unsupported tactic {k} in specification"
    -- Structural checks and scope-aware subtrees.
    if k == hygieneInfoKind then
      unless args.size == 1 && args[0]!.isIdent &&
          args[0]!.getId.isAnonymous && !args[0]!.getId.hasMacroScopes do
        fail "invalid hygieneInfo syntax node in specification"
    else if k == ``Parser.Command.sectionHeader then
      validateSpecSectionHeader args isModule
    else if k == ``Parser.Command.declModifiers then
      for child in args do
        unless child.isOfKind nullKind && child.getArgs.isEmpty do
          let ck := child.getKind
          if ck == nullKind then
            for inner in child.getArgs do
              unless isAllowedSpecDeclModifierKind isModule inner.getKind do
                fail (s!"unsupported declaration modifier {inner.getKind} " ++
                  "in specification")
              inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
                currNs openDecls inner isModule specModName otherTargetMods
          else
            unless isAllowedSpecDeclModifierKind isModule ck do
              fail s!"unsupported declaration modifier {ck} in specification"
            inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
              currNs openDecls child isModule specModName otherTargetMods
    else if k == ``Parser.Command.declaration then
      unless args.size == 2 &&
          args[0]!.isOfKind ``Parser.Command.declModifiers do
        fail "unsupported declaration shape in specification"
      let declKind := args[1]!.getKind
      unless allowedSpecDeclarationKinds.contains declKind do
        fail s!"unsupported declaration kind {declKind} in specification"
      if let some id := declarationIdent? s then
        if hasUnsafeRecComponent id then
          fail s!"disallowed _unsafe_rec declaration {id} in specification"
        discard <| checkSpecDeclNamespace currNs id parserEnv specModName
          otherTargetMods
      else if !currNs.isAnonymous &&
          !isOwnSpecsDecl specModName currNs otherTargetMods then
        rejectForbiddenSpecDeclNamespace "declare in" currNs
      for child in args do
        inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
          currNs openDecls child isModule specModName otherTargetMods
    else if k == ``Parser.Command.mutual then
      unless args.size == 3 &&
          args[1]!.getArgs.all (isAllowedSpecNestedCommand ·.getKind) do
        fail "unsupported mutual-block shape in specification"
      let mut mutEnv := parserEnv
      let mut mutOpen := openDecls
      let mut mutCmds := commandLikeKinds
      let mut mutTacs := tacticLikeKinds
      for child in args[1]!.getArgs do
        inspectSpecSyntax mutCmds mutTacs mutEnv currNs mutOpen child isModule
          specModName otherTargetMods
        if child.isOfKind ``Parser.Command.open then
          let (nextEnv, nextOpen) ←
            validateSpecOpenDecl currNs mutOpen mutEnv child[1]
          mutEnv := nextEnv
          mutOpen := nextOpen
          if openActivatesScoped child[1] then
            let (nc, nt) ← collectSpecParserSets mutEnv
            mutCmds := nc
            mutTacs := nt
        else if child.isOfKind ``Parser.Command.export ||
            child.isOfKind ``Parser.Command.in then
          let childExports ← collectSpecExportDecls currNs mutOpen mutEnv child
          mutOpen := childExports ++ mutOpen
    else if k == ``Parser.Command.in then
      unless args.size == 3 do
        fail "unsupported command-wrapper shape in specification"
      unless allowedSpecInLhsKinds.contains args[0]!.getKind do
        fail s!"unsupported command on LHS of `in`: {args[0]!.getKind}"
      unless isAllowedSpecNestedCommand args[2]!.getKind do
        fail s!"unsupported command inside `in`: {args[2]!.getKind}"
      inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
        currNs openDecls args[0]! isModule specModName otherTargetMods
      let (tmpEnv, tmpOpen) ←
        if args[0]!.isOfKind ``Parser.Command.open then
          validateSpecOpenDecl currNs openDecls parserEnv args[0]![1]
        else
          pure (parserEnv, openDecls)
      let (tmpCmds, tmpTacs) ←
        if args[0]!.isOfKind ``Parser.Command.open &&
            openActivatesScoped args[0]![1] then
          collectSpecParserSets tmpEnv
        else
          pure (commandLikeKinds, tacticLikeKinds)
      inspectSpecSyntax tmpCmds tmpTacs tmpEnv currNs tmpOpen args[2]! isModule
        specModName otherTargetMods
    else if k == ``Parser.Command.open then
      unless args.size == 2 do
        fail "unsupported open command shape in specification"
      discard <| validateSpecOpenDecl currNs openDecls parserEnv args[1]!
    else if k == ``Parser.Term.open then
      unless args.size == 4 do
        fail "unsupported term open shape in specification"
      let (tmpEnv, tmpOpen) ←
        validateSpecOpenDecl currNs openDecls parserEnv args[1]!
      let (tmpCmds, tmpTacs) ←
        if openActivatesScoped args[1]! then
          collectSpecParserSets tmpEnv
        else
          pure (commandLikeKinds, tacticLikeKinds)
      inspectSpecSyntax tmpCmds tmpTacs tmpEnv currNs tmpOpen args[3]! isModule
        specModName otherTargetMods
    else if k == ``Parser.Command.export then
      validateSpecExport parserEnv currNs openDecls args
    else if k == ``Parser.Term.attrInstance then
      validateSpecAttrInstance args isModule
    else if k == ``Parser.Command.eraseAttr then
      let attrName := args[1]?.map Syntax.getId |>.getD .anonymous
      unless allowedSpecEraseAttrs.contains attrName do
        fail s!"unsupported attribute removal {attrName} in specification"
    else if k == ``Parser.Command.deriving then
      unless args.size == 6 && args[1]!.isOfKind nullKind &&
          args[1]!.getArgs.isEmpty do
        fail "unsupported deriving command modifier in specification"
      if !currNs.isAnonymous &&
          !isOwnSpecsDecl specModName currNs otherTargetMods then
        rejectForbiddenSpecDeclNamespace "declare in" currNs
      for child in args do
        inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
          currNs openDecls child isModule specModName otherTargetMods
    else if k == ``Parser.Command.derivingClass then
      unless args.size == 2 && args[0]!.isOfKind nullKind &&
          args[0]!.getArgs.isEmpty do
        fail "unsupported deriving modifier in specification"
      let cls := args[1]!.getId
      unless allowedSpecDerivingClasses.contains cls do
        fail s!"unsupported deriving class {cls} in specification"
    else if k == ``Parser.Command.set_option then
      validateSpecSetOption args
    else if k == ``Parser.Term.set_option then
      validateSpecSetOption args
      inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
        currNs openDecls args[5]! isModule specModName otherTargetMods
    else if k == `Lean.Parser.Tactic.decide then
      validateSpecDecideTactic args
    else
      for child in args do
        inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
          currNs openDecls child isModule specModName otherTargetMods

/-- Update lexical scope state `(parserEnv, scopes)` after validating a
specification command `stx`. -/
partial def applySpecScope (parserEnv : Environment)
    (scopes : List ParseScope) (stx : Syntax)
    (specModName : Name := .anonymous)
    (otherTargetMods : Array Name := #[]) :
    IO (Environment × List ParseScope) := do
  let k := stx.getKind
  if k == ``Parser.Command.namespace then
    pushSpecScopes true stx[1].getId parserEnv scopes specModName
      otherTargetMods
  else if k == ``Parser.Command.section then
    if stx[2].isNone then
      let top := scopes.head!
      let parserEnv := Parser.parserExtension.pushScope parserEnv
      return (parserEnv, { top with header := "" } :: scopes)
    else
      pushSpecScopes false stx[2][0].getId parserEnv scopes specModName
        otherTargetMods
  else if k == ``Parser.Command.end then
    let header? := if stx[1].isNone then none else some stx[1][0].getId
    let endSize := match header? with
      | none => 1
      | some n => n.getNumParts
    if scopes.length <= 1 then
      fail "unexpected `end` command with no active scope"
    match header? with
    | none =>
      if scopes.head!.header != "" then
        fail s!"missing scope name `{scopes.head!.header}` after `end`"
    | some header =>
      if endSize >= scopes.length then
        fail s!"`end {header}` closes more scopes than are open"
      let expected := nameOfParseScopes scopes endSize
      if expected != header then
        fail s!"mismatched `end {header}` (expected `{expected}`)"
    let mut env := parserEnv
    for _ in [:endSize] do
      env := Parser.parserExtension.popScope env
    return (env, scopes.drop endSize)
  else if k == ``Parser.Command.open then
    let top := scopes.head!
    let (nextEnv, nextOpen) ←
      validateSpecOpenDecl top.currNamespace top.openDecls parserEnv stx[1]
    return (nextEnv, { top with openDecls := nextOpen } :: scopes.tail!)
  else if k == ``Parser.Command.export then
    let top := scopes.head!
    let exported ←
      collectSpecExportDecls top.currNamespace top.openDecls parserEnv stx
    return (parserEnv,
      persistExportsAcrossScopes top.currNamespace exported scopes)
  else if k == ``Parser.Command.in then
    let top := scopes.head!
    let exported ←
      collectSpecExportDecls top.currNamespace top.openDecls parserEnv stx
    let tmpEnv := Parser.parserExtension.pushScope parserEnv
    let (tmpEnv, tmpScopes) ←
      applySpecScope tmpEnv (top :: scopes) stx[0] specModName otherTargetMods
    let (tmpEnv, _) ←
      applySpecScope tmpEnv tmpScopes stx[2] specModName otherTargetMods
    return (Parser.parserExtension.popScope tmpEnv,
      persistExportsAcrossScopes top.currNamespace exported scopes)
  else if k == ``Parser.Command.mutual then
    let top := scopes.head!
    let exported ←
      collectSpecExportDecls top.currNamespace top.openDecls parserEnv stx
    let mut tmpEnv := Parser.parserExtension.pushScope parserEnv
    let mut tmpScopes := top :: scopes
    for child in stx[1].getArgs do
      (tmpEnv, tmpScopes) ←
        applySpecScope tmpEnv tmpScopes child specModName otherTargetMods
    return (Parser.parserExtension.popScope tmpEnv,
      persistExportsAcrossScopes top.currNamespace exported scopes)
  else if k == ``Parser.Command.declaration then
    match declarationIdent? stx with
    | some id =>
      let env ← checkSpecDeclNamespace scopes.head!.currNamespace id parserEnv
        specModName otherTargetMods
      return (env, scopes)
    | none => return (parserEnv, scopes)
  else
    return (parserEnv, scopes)

/-- Losslessly encode a Lean `Name` as a canonical dot-separated string
(`#anon` for `.anonymous`; escaping `\`, `.`, and `#` inside string components
and `#<n>` for numeric components). -/
def encodeCanonName : Name → String
  | .anonymous => "#anon"
  | .str p s =>
    let esc := s.foldl (init := "") fun acc c =>
      if c == '\\' || c == '.' || c == '#' then
        (acc.push '\\').push c
      else acc.push c
    match p with
    | .anonymous => esc
    | _ => s!"{encodeCanonName p}.{esc}"
  | .num p i =>
    match p with
    | .anonymous => s!"#{i}"
    | _ => s!"{encodeCanonName p}.#{i}"

/-- Decode an `encodeCanonName`-formatted string losslessly back into a `Name`
(`#anon` for `.anonymous`, splitting solely on unescaped `.` separators,
unescaping `\\`, `\.`, `\#`, and parsing unescaped `#<digits>` components as
`.num`). -/
def decodeCanonName? (s : String) : Option Name :=
  if s == "#anon" then some .anonymous
  else if s.isEmpty then none
  else
    let finishComp (cur : String) (isNum : Bool) (acc : Name) : Option Name :=
      if isNum then
        if cur.isEmpty || !cur.all Char.isDigit then none
        else some (.num acc cur.toNat!)
      else if cur.isEmpty then
        none
      else
        some (.str acc cur)
    let rec go (cs : List Char) (cur : String) (escaped : Bool)
        (isNum : Bool) (hasRaw : Bool) (acc : Name) : Option Name :=
      match cs with
      | [] =>
        if escaped then none
        else finishComp cur isNum acc
      | c :: rest =>
        if escaped then
          if c == '\\' || c == '.' || c == '#' then
            go rest (cur.push c) false isNum true acc
          else
            none
        else if c == '\\' then
          if isNum then none
          else go rest cur true false true acc
        else if c == '.' then
          match finishComp cur isNum acc with
          | some acc' => go rest "" false false false acc'
          | none => none
        else if c == '#' then
          if hasRaw then none
          else go rest "" false true true acc
        else
          if isNum && !c.isDigit then none
          else go rest (cur.push c) false isNum true acc
    go s.toList "" false false false .anonymous

/-- Map a `Parser.Command.declaration` inner syntax node `stx[1]` to its
canonical `SpecUserDecl.kind` string (`class ... where` parses as
`Parser.Command.structure` headed by `classTk`). -/
def specDeclKindTag? (decl : Syntax) : Option String :=
  match decl.getKind with
  | ``Parser.Command.definition => some "def"
  | ``Parser.Command.abbrev => some "abbrev"
  | ``Parser.Command.theorem => some "theorem"
  | ``Parser.Command.structure =>
    if decl[0].isOfKind ``Parser.Command.classTk then some "classInductive"
    else some "structure"
  | ``Parser.Command.inductive => some "inductive"
  | ``Parser.Command.classInductive => some "classInductive"
  | ``Parser.Command.instance => some "instance"
  | _ => none

/-- Return `true` when `declModifiers` carries an explicit `private` token. -/
def declModifiersHasPrivate (declMods : Syntax) : Bool :=
  declMods.getArgs.any fun child =>
    child.isOfKind ``Parser.Command.private ||
      (child.isOfKind nullKind &&
        child.getArgs.any (·.isOfKind ``Parser.Command.private))

/-- Recursively collect `where` and `let rec` (`Parser.Term.letRecDecl`)
helper definitions nested inside `declPrefix` (`definition`, `abbrev`,
`theorem`, or named `instance`), tracking each binding's elaborated
`<declPrefix>.<letId>` constant path. Header binders and types elaborate under
`declPrefix`, while value/equation bodies and termination suffixes elaborate
under `<declPrefix>.<letId>`. Bindings inside tactic or termination clauses
(`byTactic`, `byTactic'`, `tacticSeq`, `Termination.suffix`, `terminationBy`,
or `decreasingBy`) carry `isOptional := true` because conditional tactics or
unused termination clauses on non-recursive functions may leave them
unelaborated. -/
partial def collectLetRecSpecDecls (modStr : String) (declPrefix : Name)
    (isPriv : Bool) (inTactic : Bool) (stx : Syntax) (acc : Array Json)
    (extraFields : List (String × Json) := []) :
    Array Json :=
  let k := stx.getKind
  if k == ``Parser.Term.byTactic || k == ``Parser.Term.byTactic' ||
      k == ``Parser.Termination.suffix ||
      k == ``Parser.Termination.terminationBy ||
      k == ``Parser.Termination.decreasingBy ||
      k == ``Parser.Tactic.tacticSeq then
    stx.getArgs.foldl
      (fun a c =>
        collectLetRecSpecDecls modStr declPrefix isPriv true c a extraFields)
      acc
  else if k == ``Parser.Term.letRecDecl then
    let letInner := stx[2][0]
    let isLetId := letInner.isOfKind ``Parser.Term.letIdDecl
    let isLetEqns := letInner.isOfKind ``Parser.Term.letEqnsDecl
    if (isLetId || isLetEqns) &&
        letInner[0].isOfKind ``Parser.Term.letId &&
        letInner[0][0].isIdent then
      let recId := letInner[0][0].getId
      let fullRec :=
        (declPrefix ++ recId).replacePrefix rootNamespace .anonymous
      let fields : List (String × Json) := [
        ("module", Json.str modStr),
        ("name", Json.str (encodeCanonName fullRec)),
        ("kind", Json.str "def"),
        ("isPrivate", Json.bool isPriv)
      ]
      let fields :=
        (if inTactic then fields ++ [("isOptional", Json.bool true)]
          else fields) ++ extraFields
      let acc' := acc.push (Json.mkObj fields)
      let acc' := collectLetRecSpecDecls modStr declPrefix isPriv inTactic
        stx[0] acc' extraFields
      let acc' := collectLetRecSpecDecls modStr declPrefix isPriv inTactic
        stx[1] acc' extraFields
      let acc' := collectLetRecSpecDecls modStr declPrefix isPriv inTactic
        letInner[1] acc' extraFields
      let acc' := collectLetRecSpecDecls modStr declPrefix isPriv inTactic
        letInner[2] acc' extraFields
      let bodyIdx := if isLetId then 4 else 3
      let acc' := collectLetRecSpecDecls modStr fullRec isPriv inTactic
        letInner[bodyIdx] acc' extraFields
      if stx.getNumArgs > 3 then
        collectLetRecSpecDecls modStr fullRec isPriv inTactic stx[3] acc'
          extraFields
      else
        acc'
    else
      stx.getArgs.foldl
        (fun a c =>
          collectLetRecSpecDecls modStr declPrefix isPriv inTactic c a
            extraFields)
        acc
  else
    stx.getArgs.foldl
      (fun a c =>
        collectLetRecSpecDecls modStr declPrefix isPriv inTactic c a extraFields)
      acc

/-- Collect named `Parser.Command.declaration` items from a validated top-level
command AST (covering direct declarations, `mutual` blocks, `Command.in`
wrappers under active lexical namespace `currNs`, nested `where` / `let rec`
definitions, and `where` / `let rec` helpers inside anonymous instances). -/
partial def collectCommandSpecDecls (modStr : String) (currNs : Name)
    (stx : Syntax) (acc : Array Json) : Array Json :=
  let k := stx.getKind
  if k == ``Parser.Command.declaration then
    match specDeclKindTag? stx[1], declarationIdent? stx with
    | some kindStr, some id =>
      let fullUser := (currNs ++ id).replacePrefix rootNamespace .anonymous
      let isPriv := declModifiersHasPrivate stx[0]
      let acc' := acc.push <| Json.mkObj [
        ("module", Json.str modStr),
        ("name", Json.str (encodeCanonName fullUser)),
        ("kind", Json.str kindStr),
        ("isPrivate", Json.bool isPriv)
      ]
      if kindStr == "def" || kindStr == "abbrev" ||
          kindStr == "theorem" || kindStr == "instance" then
        collectLetRecSpecDecls modStr fullUser isPriv false stx[1] acc'
      else if kindStr == "structure" || kindStr == "classInductive" then
        collectLetRecSpecDecls modStr fullUser isPriv true stx[1] acc'
      else
        acc'
    | some "instance", none =>
      let isPriv := declModifiersHasPrivate stx[0]
      let nsPrefix := currNs.replacePrefix rootNamespace .anonymous
      collectLetRecSpecDecls modStr .anonymous isPriv false stx[1] acc [
        ("isAnonInstHelper", Json.bool true),
        ("anonInstNs", Json.str (encodeCanonName nsPrefix))
      ]
    | _, _ => acc
  else if k == ``Parser.Command.mutual then
    stx[1].getArgs.foldl (fun a c => collectCommandSpecDecls modStr currNs c a)
      acc
  else if k == ``Parser.Command.in then
    collectCommandSpecDecls modStr currNs stx[2] acc
  else
    acc

/-- Parse and validate all commands in a `TargetRole::Specification` module
against the authenticated `Init`/`Std` parser environment without elaborating
any command, returning authored `userDeclarations`. -/
partial def parseAndInspectSpecCommandsDecls (ctx : Parser.InputContext)
    (commandLikeKinds tacticLikeKinds : NameSet) (parserEnv : Environment)
    (scopes : List ParseScope) (moduleName : Name)
    (state : Parser.ModuleParserState) (messages : MessageLog)
    (isModule : Bool := false) (userDecls : Array Json := #[])
    (otherTargetMods : Array Name := #[]) :
    IO (Array Json) := do
  let previous := state.pos
  let top := scopes.head!
  let pmctx : Parser.ParserModuleContext := {
    env := parserEnv
    options := {}
    currNamespace := top.currNamespace
    openDecls := top.openDecls
  }
  let (stx, nextState, nextMessages) :=
    Parser.parseCommand ctx pmctx state messages
  if nextMessages.hasErrors || nextState.recovering then
    fail s!"command parser error in specification {moduleName}"
  if stx.isOfKind ``Parser.Command.eoi then
    return userDecls
  if nextState.pos <= previous then
    throw <| IO.userError "parser made no progress"
  unless allowedSpecCommandKinds.contains stx.getKind do
    fail s!"unsupported command {stx.getKind} in specification {moduleName}"
  inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
    top.currNamespace top.openDecls stx isModule moduleName otherTargetMods
  let nextDecls :=
    collectCommandSpecDecls moduleName.toString top.currNamespace stx userDecls
  let (nextEnv, nextScopes) ←
    applySpecScope parserEnv scopes stx moduleName otherTargetMods
  let (nextCmds, nextTacs) ←
    if stx.isOfKind ``Parser.Command.namespace ||
        stx.isOfKind ``Parser.Command.end ||
        (stx.isOfKind ``Parser.Command.open &&
          openActivatesScoped stx[1]) then
      collectSpecParserSets nextEnv
    else
      pure (commandLikeKinds, tacticLikeKinds)
  parseAndInspectSpecCommandsDecls ctx nextCmds nextTacs nextEnv nextScopes
    moduleName nextState nextMessages isModule nextDecls otherTargetMods

/-- Parse and validate all commands in a `TargetRole::Specification` module
against the authenticated `Init`/`Std` parser environment without elaborating
any command. -/
def parseAndInspectSpecCommands (ctx : Parser.InputContext)
    (commandLikeKinds tacticLikeKinds : NameSet) (parserEnv : Environment)
    (scopes : List ParseScope) (moduleName : Name)
    (state : Parser.ModuleParserState) (messages : MessageLog)
    (isModule : Bool := false)
    (otherTargetMods : Array Name := #[]) : IO Unit := do
  let _ ← parseAndInspectSpecCommandsDecls ctx commandLikeKinds tacticLikeKinds
    parserEnv scopes moduleName state messages isModule #[] otherTargetMods

/-- Execute batched fail-closed `"spec-preflight"` across all
`TargetRole::Specification` modules against the authenticated `Init` + `Std`
parser environment (`loadExts := true`, zero target `.olean`s loaded). -/
def preflightSpecs (j : Json) (foundation : Array Name) : IO Json := do
  let libraries ← names j "libraries"
  for lib in libraries do
    if isForbiddenTransitiveLibrary lib then
      fail s!"disallowed transitive sysroot import {lib} in specification"
  let sources ← field (α := Array (String × String)) j "sources"
  let allTargetMods : Array Name ← match j.getObjVal? "allTargetModules" with
    | .error _ => pure (sources.map (·.1.toName))
    | .ok val =>
      let strs ← IO.ofExcept (fromJson? (α := Array String) val)
      pure (strs.map String.toName)
  let env ← importEnv j (foundation ++ libraries) true
  validateGraph j env
  let (commandLikeKinds, tacticLikeKinds) ← collectSpecParserSets env
  let mut checked : Array Json := #[]
  let mut userDecls : Array Json := #[]
  for (modStr, pathStr) in sources do
    let moduleName := modStr.toName
    let text ← IO.FS.readFile pathStr
    let ctx := Parser.mkInputContext text pathStr
    let (header, initial, log) ← Parser.parseHeader ctx
    if log.hasErrors || initial.recovering then
      fail s!"header parser error in specification {moduleName}"
    let isModule := Elab.HeaderSyntax.isModule header
    inspectSyntax (.ofList allowedHeaderKinds) header.raw
      (requirePrelude := false) (checkPureRefs := false)
    let imports := Elab.HeaderSyntax.imports header
    validateTargetImports moduleName.toString imports (allowModule := isModule)
    let rootScope : ParseScope :=
      { header := "", currNamespace := .anonymous, openDecls := [] }
    let modDecls ←
      parseAndInspectSpecCommandsDecls ctx commandLikeKinds tacticLikeKinds env
        [rootScope] moduleName initial log (isModule := isModule)
        (otherTargetMods := allTargetMods)
    checked := checked.push (toJson moduleName)
    userDecls := userDecls ++ modDecls
  return Json.mkObj [
    ("checked", .arr checked),
    ("userDeclarations", .arr userDecls)
  ]

end TrustedBoundary
