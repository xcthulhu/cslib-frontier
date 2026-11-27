/-
Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomáš Skřivan
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/FunProp/Theorems.lean`)

public import CslibFrontier.Tactic.DataSynth.Decl
public meta import CslibFrontier.Tactic.DataSynth.Decl
public meta import Mathlib.Lean.Meta.RefinedDiscrTree.Initialize
public meta import Mathlib.Lean.Meta.RefinedDiscrTree.Lookup
public meta import Lean.Meta.Tactic.Simp

/-!
# `data_synth` theorems

Two kinds of theorems drive `data_synth`:

* *general theorems*, indexed in a `RefinedDiscrTree` by their conclusion with the output arguments
  replaced by metavariables, such as `P (fun x => (f x, g x)) …` from `P f …` and `P g …`;
* *lambda theorems*, used when a declaration has an input function: composition, `let`, `pi`,
  constant and domain-projection rules, applied to a decomposition of that function.

Ported from `SciLean.Tactic.DataSynth.Theorems` of SciLean
(https://github.com/lecopivo/SciLean, Apache-2.0) at commit
`95f8119a2884e9c41f82136523bd5568ea7075c5`. Changes: the namespace is `Cslib.Tactic.DataSynth`,
and `getMatchWithExtra`, from `SciLean.Lean.Meta.RefinedDiscrTree`, is included here.
-/

public meta section

open Lean Meta

namespace Cslib.Tactic.DataSynth

initialize registerTraceClass `Meta.Tactic.data_synth

/-- A `data_synth` theorem. -/
structure Theorem where
  /-- Name of the `data_synth` declaration in its conclusion. -/
  dataSynthName : Name
  /-- Name of the theorem. -/
  thmName : Name
deriving Inhabited, BEq, Hashable

/-- Get proof of a theorem. -/
def Theorem.getProof (thm : Theorem) : MetaM Expr := do
  mkConstWithFreshMVarLevels thm.thmName

/-- The shape of a lambda theorem, with the indices of its relevant arguments. -/
inductive LambdaTheoremData where
  /-- Composition: `(g : X → Y) (f : Y → Z) (hg : P g g') (hf : P f f') → P (f ∘ g) fg'`. -/
  | comp (gId fId hgId hfId : Nat)
  /-- Let binding: `(hg : P g g') (hf : P ↿f f') → P (fun x => let y := g x; f y x) fg'`. -/
  | letE (gId fId hgId hfId : Nat)
  /-- Skipped let binding: `(hf : ∀ y, P (f y) (f' y)) → P (fun x => let y := g x; f y x) _`. -/
  | letSkip (gId fId hfId : Nat)
  /-- Pi: `(hf : ∀ i, P (f · i) (f' i)) → P (fun x i => f x i) f'`. -/
  | pi (fId hfId : Nat)
  /-- Constant: `(y : Y) → P (fun x => y) c'`. -/
  | const
  /-- Projection: `(hg : P g g') → P f f'` for `f` factoring through `p₁ : X → X₁` as `g ∘ p₁`. -/
  | proj (fId gId p₁Id p₂Id qId hgId : Nat)
  deriving Inhabited, BEq, Hashable

/-- The kind of a lambda theorem. -/
inductive LambdaTheoremType where | comp | letE | letSkip | pi | const | proj
  deriving BEq, Inhabited, Hashable

/-- A lambda theorem. -/
structure LambdaTheorem extends Theorem where
  /-- Its shape. -/
  data : LambdaTheoremData
  deriving BEq, Inhabited, Hashable

/-- Returns hints that should be applied before and after unification in `tryTheorem?`. -/
def LambdaTheorem.getHint (thm : LambdaTheorem) (args : Array Expr) :
    MetaM (Array (Nat × Expr) × Array (Nat × Expr)) :=
  match thm.data with
  | .comp gId fId hgId hfId =>
    if h : args.size = 4 then
      return (#[(gId, args[0]), (fId, args[1])], #[(hgId, args[2]), (hfId, args[3])])
    else throwError "comp theorem expects 4 arguments"
  | .letE gId fId hgId hfId =>
    if h : args.size = 4 then
      return (#[(gId, args[0]), (fId, args[1])], #[(hgId, args[2]), (hfId, args[3])])
    else throwError "letE theorem expects 4 arguments"
  | .letSkip gId fId hfId =>
    if h : args.size = 3 then
      return (#[(gId, args[0]), (fId, args[1])], #[(hfId, args[2])])
    else throwError "letSkip theorem expects 3 arguments"
  | .pi fId hfId =>
    if h : args.size = 2 then
      return (#[(fId, args[0])], #[(hfId, args[1])])
    else throwError "pi theorem expects 2 arguments"
  | .const =>
    if args.size = 0 then return (#[], #[]) else throwError "const theorem expects no arguments"
  | .proj fId gId p₁Id p₂Id qId hgId =>
    if h : args.size = 6 then
      return (#[(fId, args[0]), (gId, args[1]), (p₁Id, args[2]), (p₂Id, args[3]),
        (qId, args[4])], #[(hgId, args[5])])
    else throwError "proj theorem expects 6 arguments"

/-- Get type of the theorem. -/
def LambdaTheorem.type (thm : LambdaTheorem) : LambdaTheoremType :=
  match thm.data with
  | .comp .. => .comp
  | .letE .. => .letE
  | .letSkip .. => .letSkip
  | .pi .. => .pi
  | .const .. => .const
  | .proj .. => .proj

/-- Environment extension for lambda theorems. -/
initialize lambdaTheoremsExt : SimpleScopedEnvExtension LambdaTheorem
    (Std.HashMap (Name × LambdaTheoremType) (Array LambdaTheorem)) ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := {}
    addEntry := fun d e => d.alter (e.dataSynthName, e.type)
      (fun v? => match v? with | some v => v.push e | none => #[e])
  }

/-- Add lambda theorem to the environment. -/
def addLambdaTheorem (thm : LambdaTheorem) (kind : AttributeKind := .global) : CoreM Unit :=
  lambdaTheoremsExt.add thm kind

/-- The lambda theorems of a given kind for a `data_synth` declaration. -/
def getLambdaTheorems (dataSynthName : Name) (thmType : LambdaTheoremType) :
    CoreM (Array LambdaTheorem) := do
  return (lambdaTheoremsExt.getState (← getEnv))[(dataSynthName, thmType)]?.getD #[]

/-- A general `data_synth` theorem. -/
structure GeneralTheorem extends Theorem where
  /-- Discrimination tree keys used to index this theorem. -/
  keys : List RefinedDiscrTree.Key
  /-- Priority. -/
  priority : Nat := eval_prio default
  deriving Inhabited, BEq

/-- The head symbol of the body of the function `f`, eta-expanded: a constant (projections
`.proj` as their projection functions), `` `_var `` for a bound variable of `f`, `` `_fvar `` for
another free variable, and `` `_star `` when the head is a metavariable, so that anything may
match. -/
def funHeadKey (f : Expr) : MetaM Name := do
  let f ← instantiateMVars f
  if f.getAppFn.isMVar then return `_star
  lambdaTelescope (← etaExpand f) fun xs b => do
    match b.headBeta.getAppFn with
    | .const n _ => return n
    | .proj s i _ =>
      match getStructureInfo? (← getEnv) s with
      | some info => return (info.fieldNames[i]?.map (s ++ ·)).getD `_other
      | none => return `_other
    | .fvar id => return if xs.any (·.fvarId! == id) then `_var else `_fvar
    | .mvar _ => return `_star
    | _ => return `_other

/-- Entry for the `DataSynthTheorems` extension. -/
structure GeneralEntry where
  /-- The theorem. -/
  thm : GeneralTheorem
  /-- The head symbol of its input function (`funHeadKey`), if its declaration has one. -/
  head? : Option Name := none
  /-- Its keys with the lazily computed remainder. -/
  keysWithLazy : List (RefinedDiscrTree.Key × RefinedDiscrTree.LazyEntry)
  deriving Inhabited

/-- Storage for general data-synthesis theorems. -/
structure DataSynthTheorems where
  /-- The theorems, indexed by their conclusions. -/
  theorems : RefinedDiscrTree GeneralTheorem := {}
  /-- The theorems by declaration and head symbol of their input function. -/
  byHead : Std.HashMap (Name × Name) (Array GeneralTheorem) := {}
  /-- A hash of the theorems added so far, in order, identifying this state of the tree. -/
  fingerprint : UInt64 := 0
  deriving Inhabited

/-- Extension type for general data-synthesis theorems. -/
abbrev DataSynthTheoremsExt := SimpleScopedEnvExtension GeneralEntry DataSynthTheorems

/-- Extension for general data-synthesis theorems. -/
initialize dataSynthTheoremsExt : DataSynthTheoremsExt ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := {}
    addEntry := fun d e =>
      { d with
        theorems := e.keysWithLazy.foldl (fun thms (key, lazy) =>
          RefinedDiscrTree.insert thms key (lazy, e.thm)) d.theorems
        fingerprint := mixHash d.fingerprint (hash e.thm.thmName)
        byHead := match e.head? with
          | some h => d.byHead.alter (e.thm.dataSynthName, h) fun v? => (v?.getD #[]).push e.thm
          | none => d.byHead }
  }

/-- The general-theorem tree with the lazy entries forced by earlier `data_synth` runs, tagged
with the `DataSynthTheorems.fingerprint` of the state it was forced from. A cache: a stale or
missing value only costs forcing the entries again. -/
initialize forcedTheoremsCache : IO.Ref (UInt64 × Option (RefinedDiscrTree GeneralTheorem)) ←
  IO.mkRef (0, none)

/-- The entry for the theorem `declName`, indexed by its conclusion with the output arguments
replaced by metavariables. -/
def getEntryFromConst (declName : Name) (prio : Nat := eval_prio default) :
    MetaM GeneralEntry := do
  let info ← getConstInfo declName
  let (_, _, b) ← forallMetaTelescope info.type
  Meta.letTelescope b fun _ b => do
  let some dataSynthDecl ← isDataSynth? b
    | throwError "not a `data_synth` statement {← ppExpr b}\n\n{← ppExpr (← whnfR b)}"
  -- replace output arguments with metavariables: they are not indexed
  let (fn, args) := b.withApp (fun fn args => (fn, args))
  let mut args := args
  for i in dataSynthDecl.outputArgs do
    let X ← inferType args[i]!
    args := args.set! i (← mkFreshExprMVar X)
  let b := fn.beta args
  let head? ← dataSynthDecl.inputArg.mapM fun i => funHeadKey args[i]!
  let keysWithLazy ← RefinedDiscrTree.initializeLazyEntryWithEta b
  let keys := keysWithLazy.map (·.1)
  trace[Meta.Tactic.data_synth] "dataSynth: {dataSynthDecl.name}\nthmName: {declName}\nkeys: {keys}"
  let thm : GeneralTheorem :=
    { dataSynthName := dataSynthDecl.name, thmName := declName, keys := keys, priority := prio }
  return { thm := thm, keysWithLazy := keysWithLazy, head? := head? }

/-- Register `declName` as a general `data_synth` theorem. -/
def addTheorem (declName : Name) (kind : AttributeKind := .global)
    (prio : Nat := eval_prio default) : MetaM Unit := do
  dataSynthTheoremsExt.add (← getEntryFromConst declName prio) kind

/-- Match `e` and all its prefixes (peeling off arguments) against the tree, returning the tree with
the lazily computed entries the lookup forced, for reuse by later lookups. A replacement for the
`getMatchWithScoreWithExtra` missing from Mathlib, from SciLean's
`SciLean.Lean.Meta.RefinedDiscrTree`. -/
def getMatchWithExtra' {α : Type} (d : RefinedDiscrTree α) (e : Expr) (unify : Bool) :
    MetaM (Array (Array α × (Nat × Nat)) × RefinedDiscrTree α) := do
  let mut results := #[]
  let mut d := d
  let mut e' := e
  let mut numExtraArgs := 0
  repeat
    let (matchResult, d') ← d.getMatch e' unify (matchRootStar := true)
    d := d'
    for (score, arrs) in matchResult.elts do
      for thms in arrs do
        results := results.push (thms, (score, numExtraArgs))
    if e'.isApp then
      e' := e'.appFn!
      numExtraArgs := numExtraArgs + 1
    else
      break
  return (results, d)

/-- `getMatchWithExtra'` without the updated tree. -/
def getMatchWithExtra {α : Type} (d : RefinedDiscrTree α) (e : Expr) (unify : Bool) :
    MetaM (Array (Array α × (Nat × Nat))) :=
  (·.1) <$> getMatchWithExtra' d e unify

end Cslib.Tactic.DataSynth

end
