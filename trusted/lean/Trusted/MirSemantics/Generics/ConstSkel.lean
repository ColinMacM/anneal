-- anneal-trust-tier: candidate:mir_semantics
-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Int.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics

@[expose] public section

namespace Anneal.Generics.ConstSkel

open Trusted.MirAst Trusted.MirSemantics

/-!
# Zero-TCB Const-Skeleton Evaluator (`Anneal.Generics.ConstSkel`)

Kernel-reducible `0`-TCB prototype interpreter (`evalSkel`) for compile-time
assertions (`StaticAssert::ASSERT`, inline `const` blocks, and crate-local
`const fn` skeletons):

1. **Panic-path collapse:** Panic-dominated blocks lower to `.panicFail` and
   failing `assert` terminators step directly to `ConstOutcome.fail`, stripping
   `Arguments::from_str`, panic-message allocations, and `cleanup → resume`
   edges.
2. **Supported values & operations:** Target-parameterized signed/unsigned
   integers (`i8`–`i128`, `isize`/`usize`), booleans, `()`, `NonZero<int>`,
   `Option<int>`, crate-local structs (e.g. `RoundingAlignAndPhase`),
   crate-local data-carrying enums (e.g. `SizeInfo`), arithmetic/comparisons,
   and fuel-bounded calls to crate-local `const fn` skeletons.
3. **Hypothesis role (`ConstOk`):** `evalSkel` is `0`-TCB; any discrepancy
   with `rustc` CTFE fails closed as lost coverage, never unsoundness.
-/

/-! ## 1. Skeleton Values, Places, Expressions, and Control Flow -/

/-- Outcome of evaluating a const skeleton. -/
inductive ConstOutcome where
  | ok (val : Unit)
  | fail
  | unsupported

/-- Runtime value domain of the `0`-TCB const-skeleton evaluator. -/
inductive SkelVal where
  | unit
  | bool (b : Bool)
  | intVal (width : IntWidth) (signed : Bool) (val : Int)
  | nonZero (width : IntWidth) (val : Nat)
  | optionInt (width : IntWidth) (signed : Bool) (val : Option Int)
  | struct_ (fields : List SkelVal)
  | enum_ (variant : Nat) (fields : List SkelVal)

/-- Result of evaluating a skeleton program or function call. -/
inductive SkelEvalResult where
  | ok (val : SkelVal)
  | fail
  | unsupported

/-- Place projection inside a const-skeleton frame. -/
inductive SkelProj where
  | field (idx : Nat)
  | downcastField (variant idx : Nat)

/-- Place addressing a local slot and optional nested field projections. -/
structure SkelPlace where
  localId : Nat
  projs : List SkelProj := []

/-- Binary operators supported by the const-skeleton evaluator. -/
inductive SkelBinOp where
  | add | sub | mul | div | rem
  | addWithOverflow | subWithOverflow | mulWithOverflow
  | wrappingAdd | wrappingSub | wrappingMul
  | checkedAdd | checkedSub | checkedMul
  | divCeil | nextMultipleOf | isMultipleOf
  | eq | ne | lt | le | gt | ge

/-- Unary operators supported by the const-skeleton evaluator. -/
inductive SkelUnOp where
  | not | neg

/-- Operand inside a const-skeleton expression. -/
inductive SkelOperand where
  | place (p : SkelPlace)
  | constVal (v : SkelVal)

/-- Right-hand-side expression in a const-skeleton statement. -/
inductive SkelExpr where
  | use (op : SkelOperand)
  | binOp (op : SkelBinOp) (lhs rhs : SkelOperand)
  | unOp (op : SkelUnOp) (opnd : SkelOperand)
  | castInt (width : IntWidth) (signed : Bool) (opnd : SkelOperand)
  | mkNonZero (width : IntWidth) (opnd : SkelOperand)
  | nonZeroGet (opnd : SkelOperand)
  | mkOptionNone (width : IntWidth) (signed : Bool)
  | mkOptionSome (width : IntWidth) (signed : Bool) (opnd : SkelOperand)
  | optionIsSome (opnd : SkelOperand)
  | optionIsNone (opnd : SkelOperand)
  | optionUnwrap (opnd : SkelOperand)
  | mkStruct (fields : List SkelOperand)
  | mkEnum (variant : Nat) (fields : List SkelOperand)
  | discriminant (p : SkelPlace)
  | sizeOf (ty : MirTy)
  | alignOf (ty : MirTy)

/-- Statement inside a const-skeleton basic block. -/
inductive SkelStmt where
  | assign (dstLocal : Nat) (expr : SkelExpr)
  | nop

/-- Basic-block terminator inside a const-skeleton function. -/
inductive SkelTerm where
  | goto (target : Nat)
  | switchInt (discr : SkelOperand) (branches : List (Int × Nat))
      (otherwise : Nat)
  | assert (cond : SkelOperand) (expected : Bool) (target : Nat)
  | call (fnIdx : Nat) (args : List SkelOperand) (dstLocal : Nat)
      (target : Nat)
  | return_
  | panicFail

/-- Basic block of a const-skeleton function. -/
structure SkelBlock where
  stmts : List SkelStmt
  term : SkelTerm

/-- A lowered const skeleton (either the root assertion or a crate-local
`const fn` helper). -/
structure SkelFn where
  argCount : Nat
  localCount : Nat
  blocks : List SkelBlock

/-- Complete const-skeleton program parameterized by target pointer width
(`ptrBits = 64` or `32`) and entry function index. -/
structure SkelProgram where
  ptrBits : Nat := 64
  fns : List SkelFn
  entryFn : Nat := 0

/-! ## 2. Target-Width Integer Arithmetic and Helpers -/

/-- Computable structural equality on `IntWidth`. -/
def skelIntWidthBeq : IntWidth → IntWidth → Bool
  | .i8, .i8 => true
  | .i16, .i16 => true
  | .i32, .i32 => true
  | .i64, .i64 => true
  | .i128, .i128 => true
  | .isize, .isize => true
  | _, _ => false

/-- Bit width of `w` under target pointer width `ptrBits`. -/
def skelBitWidth (ptrBits : Nat) : IntWidth → Nat
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .i64 => 64
  | .i128 => 128
  | .isize => ptrBits

/-- Check whether `x : Int` lies in the range of `(w, signed)` under
`ptrBits`. -/
def intInRange (ptrBits : Nat) (w : IntWidth) (signed : Bool)
    (x : Int) : Bool :=
  let bits := skelBitWidth ptrBits w
  if signed then
    let half := Int.ofNat (Nat.pow 2 (bits - 1))
    decide (Int.neg half ≤ x ∧ x < half)
  else
    let full := Int.ofNat (Nat.pow 2 bits)
    decide (0 ≤ x ∧ x < full)

mutual
  /-- Well-formedness of a `SkelVal` under target pointer width `ptrBits`:
  integers lie in `intInRange`, `NonZero` values are strictly positive and in
  unsigned range, and aggregates are well-formed componentwise. -/
  noncomputable def skelValWf (ptrBits : Nat) : SkelVal → Bool
    | .unit => true
    | .bool _ => true
    | .intVal w s v => intInRange ptrBits w s v
    | .nonZero w n => Nat.blt 0 n && intInRange ptrBits w false (Int.ofNat n)
    | .optionInt w s (some v) => intInRange ptrBits w s v
    | .optionInt _ _ none => true
    | .struct_ fs => skelValListWf ptrBits fs
    | .enum_ variant fs =>
      intInRange ptrBits .isize true (Int.ofNat variant) &&
        skelValListWf ptrBits fs

  /-- Componentwise `skelValWf` over a `List SkelVal`. -/
  noncomputable def skelValListWf (ptrBits : Nat) : List SkelVal → Bool
    | [] => true
    | v :: vs => skelValWf ptrBits v && skelValListWf ptrBits vs
end

/-- Euclidean remainder matching `Int.emod` over `Init.Data.Int.Basic`. -/
def intEmod : Int → Int → Int
  | Int.ofNat m, n => Int.ofNat (Nat.mod m n.natAbs)
  | Int.negSucc m, n => Int.subNatNat n.natAbs (Nat.succ (Nat.mod m n.natAbs))

/-- Truncating integer division matching `Int.tdiv` over
`Init.Data.Int.Basic`. -/
def intTdiv : Int → Int → Int
  | Int.ofNat m, Int.ofNat n => Int.ofNat (Nat.div m n)
  | Int.ofNat m, Int.negSucc n => Int.neg (Int.ofNat (Nat.div m (Nat.succ n)))
  | Int.negSucc m, Int.ofNat n => Int.neg (Int.ofNat (Nat.div (Nat.succ m) n))
  | Int.negSucc m, Int.negSucc n =>
    Int.ofNat (Nat.div (Nat.succ m) (Nat.succ n))

/-- Truncating integer remainder matching `Int.tmod` over
`Init.Data.Int.Basic`. -/
def intTmod : Int → Int → Int
  | Int.ofNat m, Int.ofNat n => Int.ofNat (Nat.mod m n)
  | Int.ofNat m, Int.negSucc n => Int.ofNat (Nat.mod m (Nat.succ n))
  | Int.negSucc m, Int.ofNat n => Int.neg (Int.ofNat (Nat.mod (Nat.succ m) n))
  | Int.negSucc m, Int.negSucc n =>
    Int.neg (Int.ofNat (Nat.mod (Nat.succ m) (Nat.succ n)))

/-- Wrap `x : Int` into the two's-complement / unsigned range of `(w, signed)`
under `ptrBits`. -/
def wrapInt (ptrBits : Nat) (w : IntWidth) (signed : Bool) (x : Int) : Int :=
  let bits := skelBitWidth ptrBits w
  let full := Int.ofNat (Nat.pow 2 bits)
  let u := intEmod x full
  if signed then
    let half := Int.ofNat (Nat.pow 2 (bits - 1))
    if decide (u ≥ half) then u - full else u
  else
    u

/-- Total list lookup. -/
noncomputable def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Total list update. -/
noncomputable def listSet? {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
    match listSet? xs n v with
    | some xs' => some (x :: xs')
    | none => none

/-- Read through a single `SkelProj` step on a `SkelVal`. -/
noncomputable def stepProjVal (v : SkelVal) : SkelProj → Option SkelVal
  | .field idx =>
    match v with
    | .struct_ fs => listGet? fs idx
    | _ => none
  | .downcastField variant idx =>
    match v with
    | .enum_ vIdx fs => if Nat.beq vIdx variant then listGet? fs idx else none
    | .optionInt w s (some a) =>
      if Nat.beq variant 1 && Nat.beq idx 0 then some (.intVal w s a) else none
    | _ => none

/-- Read through a projection path `List SkelProj`. -/
noncomputable def evalProjsVal : SkelVal → List SkelProj → Option SkelVal
  | v, [] => some v
  | v, p :: rest =>
    match stepProjVal v p with
    | some v' => evalProjsVal v' rest
    | none => none

/-- Read an operand from `locals`, validating embedded `constVal` literals
against `skelValWf ptrBits`. -/
noncomputable def evalOperand (ptrBits : Nat) (locals : List (Option SkelVal)) :
    SkelOperand → Option SkelVal
  | .constVal v => if skelValWf ptrBits v then some v else none
  | .place p =>
    match listGet? locals p.localId with
    | some (some v) => evalProjsVal v p.projs
    | _ => none

/-- Evaluate a list of operands. -/
noncomputable def evalOperands (ptrBits : Nat)
    (locals : List (Option SkelVal)) :
    List SkelOperand → Option (List SkelVal)
  | [] => some []
  | op :: ops =>
    match evalOperand ptrBits locals op, evalOperands ptrBits locals ops with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Evaluate a binary operator on two `SkelVal`s. Arithmetic overflow on
checked/regular ops fails (`SkelEvalResult.fail`), matching CTFE panic/UB. -/
def evalSkelBinOp (ptrBits : Nat) (op : SkelBinOp) (lhs rhs : SkelVal) :
    SkelEvalResult :=
  match lhs, rhs with
  | .intVal w s a, .intVal w2 s2 b =>
    if !skelIntWidthBeq w w2 || s != s2 then .unsupported
    else
      let mkWrapped (x : Int) : SkelEvalResult :=
        .ok (.intVal w s (wrapInt ptrBits w s x))
      let mkChecked (x : Int) : SkelEvalResult :=
        if intInRange ptrBits w s x then .ok (.intVal w s x) else .fail
      let mkOverflowPair (x : Int) : SkelEvalResult :=
        .ok (.struct_
          [ .intVal w s (wrapInt ptrBits w s x),
            .bool (!intInRange ptrBits w s x) ])
      match op with
      | .add => mkChecked (a + b)
      | .sub => mkChecked (a - b)
      | .mul => mkChecked (a * b)
      | .addWithOverflow => mkOverflowPair (a + b)
      | .subWithOverflow => mkOverflowPair (a - b)
      | .mulWithOverflow => mkOverflowPair (a * b)
      | .div =>
        if b == 0 then .fail
        else if s
            && a == Int.neg (Int.ofNat (Nat.pow 2 (skelBitWidth ptrBits w - 1)))
            && b == Int.neg 1 then
          .fail
        else mkChecked (intTdiv a b)
      | .rem =>
        if b == 0 then .fail
        else if s
            && a == Int.neg (Int.ofNat (Nat.pow 2 (skelBitWidth ptrBits w - 1)))
            && b == Int.neg 1 then
          .fail
        else mkChecked (intTmod a b)
      | .wrappingAdd => mkWrapped (a + b)
      | .wrappingSub => mkWrapped (a - b)
      | .wrappingMul => mkWrapped (a * b)
      | .checkedAdd =>
        let r := a + b
        if intInRange ptrBits w s r then
          .ok (.optionInt w s (some r))
        else
          .ok (.optionInt w s none)
      | .checkedSub =>
        let r := a - b
        if intInRange ptrBits w s r then
          .ok (.optionInt w s (some r))
        else
          .ok (.optionInt w s none)
      | .checkedMul =>
        let r := a * b
        if intInRange ptrBits w s r then
          .ok (.optionInt w s (some r))
        else
          .ok (.optionInt w s none)
      | .divCeil =>
        if s then .unsupported
        else if b ≤ 0 then .fail
        else mkChecked (intTdiv (a + b - 1) b)
      | .nextMultipleOf =>
        if s then .unsupported
        else if b ≤ 0 then .fail
        else
          let rem := intTmod a b
          let res := if rem == 0 then a else a + (b - rem)
          mkChecked res
      | .isMultipleOf =>
        if s then .unsupported
        else if b == 0 then .ok (.bool (a == 0))
        else .ok (.bool (intTmod a b == 0))
      | .eq => .ok (.bool (a == b))
      | .ne => .ok (.bool (a != b))
      | .lt => .ok (.bool (decide (a < b)))
      | .le => .ok (.bool (decide (a ≤ b)))
      | .gt => .ok (.bool (decide (a > b)))
      | .ge => .ok (.bool (decide (a ≥ b)))
  | .bool a, .bool b =>
    match op with
    | .eq => .ok (.bool (a == b))
    | .ne => .ok (.bool (a != b))
    | _ => .unsupported
  | _, _ => .unsupported

/-- Evaluate a `SkelExpr` inside a frame. -/
noncomputable def evalSkelExpr (ptrBits : Nat)
    (locals : List (Option SkelVal)) :
    SkelExpr → SkelEvalResult
  | .use op =>
    match evalOperand ptrBits locals op with
    | some v => .ok v
    | none => .unsupported
  | .binOp op lhs rhs =>
    match evalOperand ptrBits locals lhs, evalOperand ptrBits locals rhs with
    | some lv, some rv => evalSkelBinOp ptrBits op lv rv
    | _, _ => .unsupported
  | .unOp op opnd =>
    match evalOperand ptrBits locals opnd with
    | some (.bool b) =>
      match op with
      | .not => .ok (.bool !b)
      | .neg => .unsupported
    | some (.intVal w true a) =>
      match op with
      | .neg =>
        if intInRange ptrBits w true (Int.neg a) then
          .ok (.intVal w true (Int.neg a))
        else .fail
      | .not => .unsupported
    | _ => .unsupported
  | .castInt w s opnd =>
    match evalOperand ptrBits locals opnd with
    | some (.intVal _ _ a) => .ok (.intVal w s (wrapInt ptrBits w s a))
    | some (.bool b) => .ok (.intVal w s (if b then 1 else 0))
    | _ => .unsupported
  | .mkNonZero w opnd =>
    match evalOperand ptrBits locals opnd with
    | some (.intVal wIn false a) =>
      if !skelIntWidthBeq wIn w || !intInRange ptrBits w false a then
        .unsupported
      else if decide (a > 0) then .ok (.nonZero w a.toNat)
      else .fail
    | _ => .unsupported
  | .nonZeroGet opnd =>
    match evalOperand ptrBits locals opnd with
    | some (.nonZero w n) => .ok (.intVal w false (Int.ofNat n))
    | _ => .unsupported
  | .mkOptionNone w s => .ok (.optionInt w s none)
  | .mkOptionSome w s opnd =>
    match evalOperand ptrBits locals opnd with
    | some (.intVal wIn sIn a) =>
      if !skelIntWidthBeq wIn w || sIn != s || !intInRange ptrBits w s a then
        .unsupported
      else .ok (.optionInt w s (some a))
    | _ => .unsupported
  | .optionIsSome opnd =>
    match evalOperand ptrBits locals opnd with
    | some (.optionInt _ _ (some _)) => .ok (.bool true)
    | some (.optionInt _ _ none) => .ok (.bool false)
    | _ => .unsupported
  | .optionIsNone opnd =>
    match evalOperand ptrBits locals opnd with
    | some (.optionInt _ _ none) => .ok (.bool true)
    | some (.optionInt _ _ (some _)) => .ok (.bool false)
    | _ => .unsupported
  | .optionUnwrap opnd =>
    match evalOperand ptrBits locals opnd with
    | some (.optionInt w s (some a)) => .ok (.intVal w s a)
    | some (.optionInt _ _ none) => .fail
    | _ => .unsupported
  | .mkStruct ops =>
    match evalOperands ptrBits locals ops with
    | some fs => .ok (.struct_ fs)
    | none => .unsupported
  | .mkEnum variant ops =>
    if !intInRange ptrBits .isize true (Int.ofNat variant) then
      .unsupported
    else
      match evalOperands ptrBits locals ops with
      | some fs => .ok (.enum_ variant fs)
      | none => .unsupported
  | .discriminant p =>
    match listGet? locals p.localId with
    | some (some v) =>
      match evalProjsVal v p.projs with
      | some (.enum_ variant _) =>
        if intInRange ptrBits .isize true (Int.ofNat variant) then
          .ok (.intVal .isize true (Int.ofNat variant))
        else .unsupported
      | some (.optionInt _ _ none) => .ok (.intVal .isize true 0)
      | some (.optionInt _ _ (some _)) => .ok (.intVal .isize true 1)
      | _ => .unsupported
    | _ => .unsupported
  | .sizeOf ty =>
    if !Nat.beq ptrBits 64 || isUnsizedTy ty || !isSupportedV2LocalTy ty ||
        isOverflowPairTy ty then
      .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .unsupported
      | some lay =>
        if !Nat.blt lay.size isizeMaxBytes then .unsupported
        else .ok (.intVal .isize false (Int.ofNat lay.size))
  | .alignOf ty =>
    if !Nat.beq ptrBits 64 || isUnsizedTy ty || !isSupportedV2LocalTy ty ||
        isOverflowPairTy ty then
      .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .unsupported
      | some lay =>
        let alignBytes := Nat.pow 2 lay.alignLog2
        if !Nat.blt lay.size isizeMaxBytes ||
            !Nat.blt alignBytes isizeMaxBytes then
          .unsupported
        else .ok (.intVal .isize false (Int.ofNat alignBytes))

/-- Execute a sequence of `SkelStmt`s against `locals`. -/
noncomputable def evalSkelStmts (ptrBits : Nat) :
    List SkelStmt → List (Option SkelVal) →
      Option (List (Option SkelVal)) × Option SkelEvalResult
  | [], locals => (some locals, none)
  | .nop :: rest, locals => evalSkelStmts ptrBits rest locals
  | .assign dst expr :: rest, locals =>
    match evalSkelExpr ptrBits locals expr with
    | .ok v =>
      match listSet? locals dst (some v) with
      | some locals' => evalSkelStmts ptrBits rest locals'
      | none => (none, some .unsupported)
    | .fail => (none, some .fail)
    | .unsupported => (none, some .unsupported)

/-- Look up switch target matching integer discriminant `d`. -/
noncomputable def lookupSwitch (d : Int) (otherwise : Nat) :
    List (Int × Nat) → Nat
  | [] => otherwise
  | (k, tgt) :: rest => if d == k then tgt else lookupSwitch d otherwise rest

/-- Build initial local slots `[none, some arg0, ..., none, ...]` for a
`SkelFn`. -/
def initSkelLocals (fn : SkelFn) (args : List SkelVal) :
    Option (List (Option SkelVal)) :=
  if !Nat.beq args.length fn.argCount || Nat.ble fn.localCount fn.argCount then
    none
  else
    let restCount := fn.localCount - (1 + fn.argCount)
    some ([none] ++ args.map some ++ List.replicate restCount none)

/-- Total fuel-bounded const-skeleton evaluator over `(prog, fnIdx, args)`. -/
noncomputable def evalSkelFn (fuel : Nat) (prog : SkelProgram) :
    Nat → List SkelVal → SkelEvalResult :=
  @Nat.rec (fun _ => Nat → List SkelVal → SkelEvalResult)
    (fun _ _ => .unsupported)
    (fun _ stepFn fnIdx args =>
      if !(Nat.beq prog.ptrBits 32 || Nat.beq prog.ptrBits 64) ||
          !args.all (skelValWf prog.ptrBits) then
        .unsupported
      else
        match listGet? prog.fns fnIdx with
        | none => .unsupported
        | some fn =>
          match initSkelLocals fn args with
          | none => .unsupported
          | some initLocals =>
            let runBlock : Nat → List (Option SkelVal) → SkelEvalResult :=
              @Nat.rec (fun _ => Nat → List (Option SkelVal) → SkelEvalResult)
                (fun _ _ => .unsupported)
                (fun _ nextBlk blkIdx locals =>
                  match listGet? fn.blocks blkIdx with
                  | none => .unsupported
                  | some blk =>
                    match evalSkelStmts prog.ptrBits blk.stmts locals with
                    | (_, some early) => early
                    | (none, none) => .unsupported
                    | (some locals1, none) =>
                      match blk.term with
                      | .goto tgt => nextBlk tgt locals1
                      | .switchInt discr branches otherwise =>
                        match evalOperand prog.ptrBits locals1 discr with
                        | some (.intVal _ _ d) =>
                          nextBlk (lookupSwitch d otherwise branches) locals1
                        | some (.bool b) =>
                          let d : Int := if b then 1 else 0
                          nextBlk (lookupSwitch d otherwise branches) locals1
                        | _ => .unsupported
                      | .assert cond expected tgt =>
                        match evalOperand prog.ptrBits locals1 cond with
                        | some (.bool b) =>
                          if b == expected then nextBlk tgt locals1 else .fail
                        | _ => .unsupported
                      | .call calleeIdx argOps dst tgt =>
                        match evalOperands prog.ptrBits locals1 argOps with
                        | none => .unsupported
                        | some argVals =>
                          match stepFn calleeIdx argVals with
                          | .ok retVal =>
                            match listSet? locals1 dst (some retVal) with
                            | some locals2 => nextBlk tgt locals2
                            | none => .unsupported
                          | .fail => .fail
                          | .unsupported => .unsupported
                      | .return_ =>
                        match listGet? locals1 0 with
                        | some (some v) => .ok v
                        | _ => .unsupported
                      | .panicFail => .fail)
                fuel
            runBlock 0 initLocals)
    fuel

/-- Evaluate a `SkelProgram` entry assertion, returning `.ok ()` when the
entry skeleton returns `.unit`, `.fail` on assertion/panic failure, and
`.unsupported` otherwise. -/
noncomputable def evalSkel (fuel : Nat) (prog : SkelProgram)
    (args : List SkelVal) : ConstOutcome :=
  match evalSkelFn fuel prog prog.entryFn args with
  | .ok .unit => .ok ()
  | .ok _ => .unsupported
  | .fail => .fail
  | .unsupported => .unsupported

/-- Zero-TCB `ConstOk` hypothesis predicate for compile-time assertions
(`evalSkel fuel prog args = .ok ()`). -/
def ConstOk (fuel : Nat) (prog : SkelProgram) (args : List SkelVal) : Prop :=
  evalSkel fuel prog args = .ok ()

/-! ## 3. Kernel-Checked `zerocopy` Const-Skeleton Canaries -/

/-- Helper `const fn` skeleton modeling `DstLayout::requires_dynamic_padding`
over a simplified `SizeInfo` (`enum_ 0 [size]` = `Sized`,
`enum_ 1 [align, phase]` = `SliceDst` carrying the `RoundingAlignAndPhase`
fields `(align, phase)`):
- Returns `true` when `SizeInfo::SliceDst` has `(phase % align) != 0`, or
  triggers an `assert` division-by-zero `.fail` when `align == 0`. -/
def fnRequiresDynamicPadding : SkelFn := {
  argCount := 1
  localCount := 6
  blocks := [
    -- bb0: _2 = discriminant(_1); switchInt(_2, [0 -> bb1, 1 -> bb2], bb4)
    { stmts := [.assign 2 (.discriminant ⟨1, []⟩)]
      term := .switchInt (.place ⟨2, []⟩) [(0, 1), (1, 2)] 4 },
    -- bb1 (Sized): _0 = false; return
    { stmts := [.assign 0 (.use (.constVal (.bool false)))]
      term := .return_ },
    -- bb2 (SliceDst): _3 = (_1 as 1).0 (align); _4 = (_1 as 1).1 (phase);
    -- assert(_3 != 0) -> bb3
    { stmts :=
        [ .assign 3 (.use (.place ⟨1, [.downcastField 1 0]⟩)),
          .assign 4 (.use (.place ⟨1, [.downcastField 1 1]⟩)),
          .assign 5 (.binOp .ne (.place ⟨3, []⟩)
            (.constVal (.intVal .isize false 0))) ]
      term := .assert (.place ⟨5, []⟩) true 3 },
    -- bb3: _5 = rem(_4, _3); _0 = (_5 != 0); return
    { stmts :=
        [ .assign 5 (.binOp .rem (.place ⟨4, []⟩) (.place ⟨3, []⟩)),
          .assign 0 (.binOp .ne (.place ⟨5, []⟩)
            (.constVal (.intVal .isize false 0))) ]
      term := .return_ },
    -- bb4: panicFail
    { stmts := [], term := .panicFail }
  ]
}

/-- Helper `const fn` modeling `StaticAssert::ASSERT` checking
`size_of::<Src>() == size_of::<Dst>()` and `!requires_dynamic_padding(dst)`
with collapsed panic path. -/
def fnStaticAssertTransmute : SkelFn := {
  argCount := 3 -- srcSize : usize, dstSize : usize, dstSizeInfo : SizeInfo
  localCount := 7
  blocks := [
    -- bb0: _4 = (_1 == _2); switchInt(_4, [1 -> bb1], bb3)
    { stmts :=
        [ .assign 4 (.binOp .eq (.place ⟨1, []⟩) (.place ⟨2, []⟩)) ]
      term := .switchInt (.place ⟨4, []⟩) [(1, 1)] 3 },
    -- bb1: _5 = call fnRequiresDynamicPadding(_3) -> bb2
    { stmts := []
      term := .call 1 [.place ⟨3, []⟩] 5 2 },
    -- bb2: switchInt(_5, [0 -> bb4], bb3)
    { stmts := []
      term := .switchInt (.place ⟨5, []⟩) [(0, 4)] 3 },
    -- bb3: panic-dominated branch collapsed to panicFail
    { stmts := [], term := .panicFail },
    -- bb4: _0 = (); return
    { stmts := [.assign 0 (.use (.constVal .unit))]
      term := .return_ }
  ]
}

/-- Test `SkelProgram` bundling `fnStaticAssertTransmute` (`fn 0`) and
`fnRequiresDynamicPadding` (`fn 1`). -/
def progTransmuteAssert : SkelProgram := {
  ptrBits := 64
  fns := [fnStaticAssertTransmute, fnRequiresDynamicPadding]
  entryFn := 0
}

/-- Positive canary: equal sizes (`8 == 8`) and `SizeInfo::Sized` passes
`ConstOk`. -/
theorem canary_constSkel_sized_ok :
    ConstOk 16 progTransmuteAssert
      [ .intVal .isize false 8,
        .intVal .isize false 8,
        .enum_ 0 [.intVal .isize false 8] ] :=
  rfl

/-- Positive canary: `SizeInfo::SliceDst` with `align = 4`, `phase = 8`
(`8 % 4 == 0`, no dynamic padding) passes `ConstOk`. -/
theorem canary_constSkel_sliceDst_aligned_ok :
    ConstOk 16 progTransmuteAssert
      [ .intVal .isize false 8,
        .intVal .isize false 8,
        .enum_ 1 [.intVal .isize false 4, .intVal .isize false 8] ] :=
  rfl

/-- Negative canary: size mismatch (`4 != 8`) hits the collapsed `.panicFail`
branch (`evalSkel = .fail`). -/
theorem canary_constSkel_size_mismatch_fails :
    evalSkel 16 progTransmuteAssert
      [ .intVal .isize false 4,
        .intVal .isize false 8,
        .enum_ 0 [.intVal .isize false 8] ] = .fail :=
  rfl

/-- Negative canary: `SizeInfo::SliceDst` with `align = 0` hits the div-by-zero
`assert` terminator (`evalSkel = .fail`). -/
theorem canary_constSkel_div0_assert_fails :
    evalSkel 16 progTransmuteAssert
      [ .intVal .isize false 8,
        .intVal .isize false 8,
        .enum_ 1 [.intVal .isize false 0, .intVal .isize false 4] ] = .fail :=
  rfl

/-- Positive canary exercising `NonZero<usize>`, `Option<usize>`,
`checked_mul`, `wrapping_add`, and `RoundingAlignAndPhase` struct reads. -/
def fnNonZeroOptionRounding : SkelFn := {
  -- nz : NonZero<usize>, round : RoundingAlignAndPhase(align, phase)
  argCount := 2
  localCount := 7
  blocks := [
    -- bb0: _3 = nonZeroGet(_1); _4 = round.0 (align); _5 = checkedMul(_3, _4);
    -- _6 = optionUnwrap(_5); _0 = wrappingAdd(_6, round.1); return
    { stmts :=
        [ .assign 3 (.nonZeroGet (.place ⟨1, []⟩)),
          .assign 4 (.use (.place ⟨2, [.field 0]⟩)),
          .assign 5 (.binOp .checkedMul (.place ⟨3, []⟩) (.place ⟨4, []⟩)),
          .assign 6 (.optionUnwrap (.place ⟨5, []⟩)),
          .assign 0 (.binOp .wrappingAdd (.place ⟨6, []⟩)
            (.place ⟨2, [.field 1]⟩)) ]
      term := .return_ }
  ]
}

/-- Canary: `NonZero(3)`, `RoundingAlignAndPhase(8, 2)` yields `26`. -/
theorem canary_constSkel_nonZero_option_ok :
    evalSkelFn 8
      { ptrBits := 64, fns := [fnNonZeroOptionRounding], entryFn := 0 } 0
      [ .nonZero .isize 3,
        .struct_ [.intVal .isize false 8, .intVal .isize false 2] ] =
      .ok (.intVal .isize false 26) :=
  rfl

/-- Negative canary: signed `nextMultipleOf` is rejected as `.unsupported`. -/
theorem canary_constSkel_signed_nextMultipleOf_unsupported :
    evalSkelBinOp 64 .nextMultipleOf
      (.intVal .i32 true (Int.neg 5)) (.intVal .i32 true 3) = .unsupported :=
  rfl

/-- Negative canary: out-of-range `mkNonZero` constant operand is
`.unsupported`. -/
theorem canary_constSkel_mkNonZero_width_mismatch_unsupported :
    evalSkelExpr 64 []
      (.mkNonZero .i8 (.constVal (.intVal .i64 false 300))) = .unsupported :=
  rfl

/-- Negative canary: width-mismatched `mkOptionSome` is `.unsupported`. -/
theorem canary_constSkel_mkOptionSome_width_mismatch_unsupported :
    evalSkelExpr 64 []
      (.mkOptionSome .i8 false (.constVal (.intVal .i64 false 5))) =
      .unsupported :=
  rfl

/-- Negative canary: ill-formed `NonZero(0)` entry argument fails closed as
`.unsupported`. -/
theorem canary_constSkel_nonZero_zero_arg_unsupported :
    evalSkelFn 8
      { ptrBits := 64, fns := [fnNonZeroOptionRounding], entryFn := 0 } 0
      [ .nonZero .isize 0,
        .struct_ [.intVal .isize false 8, .intVal .isize false 2] ] =
      .unsupported :=
  rfl

/-- Negative canary: unsupported target `ptrBits := 16` is `.unsupported`. -/
theorem canary_constSkel_ptrBits16_unsupported :
    evalSkelFn 8
      { ptrBits := 16, fns := [fnNonZeroOptionRounding], entryFn := 0 } 0
      [ .nonZero .isize 3,
        .struct_ [.intVal .isize false 8, .intVal .isize false 2] ] =
      .unsupported :=
  rfl

/-- Negative canary: enum variants exceeding signed `isize` bounds fail
closed as `.unsupported` in both `.mkEnum` and `evalSkelFn`. -/
theorem canary_constSkel_enum_oob_variant_unsupported :
    evalSkelExpr 64 [] (.mkEnum (Nat.pow 2 63) []) = .unsupported ∧
    evalSkelFn 8
      { ptrBits := 64, fns := [fnRequiresDynamicPadding], entryFn := 0 } 0
      [.enum_ (Nat.pow 2 63) []] = .unsupported :=
  ⟨rfl, rfl⟩

/-- Positive and negative canaries for `.downcastField` on `SkelVal.optionInt`
(variant `0` = `None`, variant `1` field `0` = `Some(a)`). -/
theorem canary_constSkel_optionInt_downcastField :
    stepProjVal (.optionInt .isize false (some 42)) (.downcastField 1 0) =
      some (.intVal .isize false 42) ∧
    stepProjVal (.optionInt .isize false none) (.downcastField 1 0) = none ∧
    stepProjVal (.optionInt .isize false (some 42)) (.downcastField 0 0) =
      none ∧
    stepProjVal (.optionInt .isize false (some 42)) (.downcastField 1 1) =
      none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Positive canaries for `SkelExpr.sizeOf` and `SkelExpr.alignOf` on
primitives, unit, and a `#[repr(C)]` struct layout under `ptrBits = 64`. -/
theorem canary_constSkel_sizeOf_alignOf_ok :
    let pairStruct : MirTy :=
      .struct_ { id := 1, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
        [.int .i8 false, .int .i64 false]
    evalSkelExpr 64 [] (.sizeOf (.int .i32 false)) =
      .ok (.intVal .isize false 4) ∧
    evalSkelExpr 64 [] (.alignOf (.int .i32 false)) =
      .ok (.intVal .isize false 4) ∧
    evalSkelExpr 64 [] (.sizeOf .unit) = .ok (.intVal .isize false 0) ∧
    evalSkelExpr 64 [] (.alignOf .unit) = .ok (.intVal .isize false 1) ∧
    evalSkelExpr 64 [] (.sizeOf pairStruct) = .ok (.intVal .isize false 16) ∧
    evalSkelExpr 64 [] (.alignOf pairStruct) = .ok (.intVal .isize false 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative canaries for `SkelExpr.sizeOf` and `SkelExpr.alignOf`: 32-bit
`ptrBits`, unsized types (`.str`, `.slice`), `.unsupported`, and unverified
overflow-pair tuples all fail closed as `.unsupported`. -/
theorem canary_constSkel_sizeOf_alignOf_unsupported :
    evalSkelExpr 32 [] (.sizeOf (.int .i32 false)) = .unsupported ∧
    evalSkelExpr 32 [] (.alignOf (.int .i32 false)) = .unsupported ∧
    evalSkelExpr 64 [] (.sizeOf .str) = .unsupported ∧
    evalSkelExpr 64 [] (.alignOf (.slice (.int .i8 false))) = .unsupported ∧
    evalSkelExpr 64 [] (.sizeOf .unsupported) = .unsupported ∧
    evalSkelExpr 64 []
      (.sizeOf (.tuple [.int .i32 false, .bool])) = .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive and overflow canaries for `addWithOverflow`, `subWithOverflow`,
and `mulWithOverflow`. -/
theorem canary_constSkel_withOverflow :
    evalSkelBinOp 64 .addWithOverflow
      (.intVal .i8 false 200) (.intVal .i8 false 50) =
      .ok (.struct_ [.intVal .i8 false 250, .bool false]) ∧
    evalSkelBinOp 64 .addWithOverflow
      (.intVal .i8 false 200) (.intVal .i8 false 100) =
      .ok (.struct_ [.intVal .i8 false 44, .bool true]) ∧
    evalSkelBinOp 64 .subWithOverflow
      (.intVal .i8 false 3) (.intVal .i8 false 5) =
      .ok (.struct_ [.intVal .i8 false 254, .bool true]) ∧
    evalSkelBinOp 64 .mulWithOverflow
      (.intVal .i8 false 20) (.intVal .i8 false 20) =
      .ok (.struct_ [.intVal .i8 false 144, .bool true]) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- End-to-end `ConstOk` canary combining `SkelExpr.sizeOf`,
`SkelExpr.alignOf`, and `addWithOverflow` in a parameterized const assertion
(`size_of::<T>() >= align_of::<U>()`). -/
def progSizeGeAlign (t u : MirTy) : SkelProgram := {
  ptrBits := 64
  fns := [{
    argCount := 0
    localCount := 4
    blocks := [
      { stmts :=
          [ .assign 1 (.sizeOf t),
            .assign 2 (.alignOf u),
            .assign 3 (.binOp .ge (.place ⟨1, []⟩) (.place ⟨2, []⟩)) ]
        term := .switchInt (.place ⟨3, []⟩) [(0, 2)] 1 },
      { stmts := [.assign 0 (.use (.constVal .unit))]
        term := .return_ },
      { stmts := [], term := .panicFail }
    ]
  }]
  entryFn := 0
}

theorem canary_constSkel_sizeGeAlign_ok_and_fail :
    ConstOk 8 (progSizeGeAlign (.int .i64 false) (.int .i32 false)) [] ∧
    evalSkel 8 (progSizeGeAlign (.int .i8 false) (.int .i32 false)) [] =
      .fail :=
  ⟨rfl, rfl⟩

end Anneal.Generics.ConstSkel

end
