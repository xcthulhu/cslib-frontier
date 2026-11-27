/-
Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomáš Skřivan
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/FunProp/Types.lean`)

public import CslibFrontier.Tactic.DataSynth.Util
public import CslibFrontier.Tactic.DataSynth.Decl
public import CslibFrontier.Tactic.DataSynth.Theorems
public meta import CslibFrontier.Tactic.DataSynth.Util
public meta import CslibFrontier.Tactic.DataSynth.Decl
public meta import CslibFrontier.Tactic.DataSynth.Theorems
public meta import Lean.Meta.Tactic.Simp

/-!
# Types of `data_synth`

Goals, results, configuration and the monad `DataSynthM`, and `FunData`, the representation of the
input function as `fun (x₁, …, xₙ) => b` used to decompose it into compositions and `let`
bindings.

Ported from `SciLean.Tactic.DataSynth.Types` of SciLean (https://github.com/lecopivo/SciLean,
Apache-2.0) at commit `95f8119a2884e9c41f82136523bd5568ea7075c5`. Changes: the namespace is
`Cslib.Tactic.DataSynth`; the `norm_lsimp` option, which needs SciLean's `lsimp` (and through it
`fun_trans`), is dropped, as is the unused normalization cache; commented-out code is removed.
-/

public meta section

open Lean Meta
open Mathlib.Meta.FunProp (mkProdElem)

namespace Cslib.Tactic.DataSynth



structure Goal where
  /-- Expression for `fun (x₁ : X₁) ... (xₙ : Xₙ) → P` for some `P : Prop`
  The goal is to find `x₁`, ..., `xₙ` and proof of `P x₁ ... xₙ` -/
  goal : Expr
  dataSynthDecl : DataSynthDecl
deriving Hashable, BEq

namespace Goal

/-- Make goal for the proof with fresh meta variables. -/
def mkFreshProofGoal (g : Goal) : MetaM (Array Expr × Expr) := do
  let (xs,_,e) ← lambdaMetaTelescope g.goal
  return (xs,e)

/-- Pretty print of the goal -/
def pp (g : Goal) : MetaM MessageData := do
  let (xs,_,e) ← lambdaMetaTelescope g.goal
  return m!"{xs}, {e}"

end Goal

/-- Result of data synthesization.

Synthesized data `xs = #[x₁, ..., xₙ]` and proof `proof` of `goal x₁ ... xₙ`. -/
structure Result where
  xs : Array Expr
  proof : Expr
  goal : Goal

namespace Result

def getSolvedGoal (r : Result) : Expr := r.goal.goal.beta r.xs

/-- Given result for `g` and alternative data `xs` that is propositional to the data of the result
`hs`. Proof `hs[i]` can be none if
`r.xs[i]` and `xs[i]` are defeq.

Return result with `xs` data. -/
def congr (r : Result) (rs : Array Simp.Result) : MetaM Result := do
  let goal := r.goal.goal

  let hgoal ←
      (r.xs.zip rs).foldlM (init:= ← mkEqRefl goal)
        (fun g (x,r) =>
          match r.proof? with
          | some hx => mkCongr g hx
          | none => mkCongrFun g x)
  let xs := rs.map (·.expr)

  let .sort u ← inferType r.getSolvedGoal | throwError "bug"
  let proof := mkAppN (.const ``Eq.mp [u]) #[r.getSolvedGoal, goal.beta xs, hgoal, r.proof]

  return { xs := xs, proof := proof, goal := r.goal }

end Result

/-- For a `Goal` and its proof extract `Result` from it. -/
def Goal.getResultFrom (g : Goal) (proof : Expr) : MetaM Result := do

  let P ← inferType proof
  let (xs,goal) ← g.mkFreshProofGoal
  if ¬(← isDefEq goal P) then
    throwError "invalid result of {← ppExpr P}"
  let xs ← xs.mapM instantiateMVars

  let r : Result := {
    xs := xs
    proof := ← instantiateMVars proof
    goal := g
  }
  return r


structure DataSynthConfig where
  maxNumSteps := 100
  normalizeLet := false
  normalizeLet' := false
  norm_core := true
  norm_simp := false
  norm_dsimp := false
  domainDec := true
  /-- Evaluate closed `ℕ` arithmetic (`+`, `*`, `^`, `max`, `min` of numerals) in the synthesized
  data after every step, by definitional unfolding. -/
  normNat := false
  /-- Keep the general-theorem discrimination tree, with its lazily computed entries, in the state
  across lookups, instead of recomputing them for every goal. -/
  cacheDiscrTree := true
  /-- Also keep the forced tree across `data_synth` runs, while the registered theorems are
  unchanged. -/
  cacheDiscrTreeGlobal := true
  /-- Also look up the goal with trailing arguments removed, as SciLean does. The conclusions of
  `data_synth` theorems are full applications, so these lookups find nothing. -/
  candidateExtraArgs := false
  /-- Look up general theorems by the head symbol of the goal's input function instead of the
  discrimination tree; candidates whose other arguments do not match fail at unification, which
  can be far more expensive than the lookup it saves. -/
  headIndex := false
  /-- If positive, replace the subterms of the goal below this depth by metavariables before the
  discrimination-tree lookup, so that its cost does not grow with the input function. This only
  adds candidates, which then fail at unification. -/
  lookupDepth : Nat := 0
  /-- Normalize the synthesized data once, for the top-level result, instead of after every
  rule application; each normalization that changes the data costs an `Eq.mp` in the proof. -/
  normalizeAtEnd := true
  /-- Skip the `Eq.mp` congruence step of normalization when it changed nothing. -/
  skipTrivialCongr := true
  /-- In a composition `f ∘ g`, solve the inner goal `g` first, so that the intermediate argument
  (such as an encoding) is fixed before the outer goal `f` is looked up and cached. -/
  compInnerFirst := true
  /-- Key the result caches by the goal with its unassigned metavariables abstracted, and reuse a
  cached result by unification. -/
  cacheModuloMVars := true

structure Config extends DataSynthConfig, Simp.Config

structure Context where
  config : Config := {}
  normalize : Expr → Simp.SimpM Simp.Result := fun e => return {expr := e}
  discharge : Expr → SimpM (Option Expr) := fun _ => return .none

structure State where
  numSteps := 0
  /-- cache for results -/
  cache : Std.HashMap Goal Result := {}
  /-- cache for failed goals -/
  failedCache : Std.HashSet Goal := {}
  /-- The general-theorem discrimination tree with the entries forced so far. -/
  theorems? : Option (RefinedDiscrTree GeneralTheorem) := none
  /-- Log failures messages that should be displayed to the user at the end. -/
  msgLog : List MessageData := []

abbrev DataSynthM := ReaderT Context <| MonadCacheT ExprStructEq Expr <| StateRefT State Simp.SimpM

/-- Run `DataSynthM` in `SimpM` with default context and config

TODO: Add a mechanism to specify `DataSynth.Config`. -/
def DataSynthM.runInSimpM {α : Type} (e : DataSynthM α) : SimpM α := do
  let disch? := (← Simp.getMethods).discharge?
  let r := e { discharge := disch? } (← ST.mkRef {}) (← ST.mkRef {})
  r

def DataSynthM.runInMetaM {α : Type} (e : DataSynthM α) : MetaM α := do
  e {} (← ST.mkRef {})
       (← ST.mkRef {})
       (← Simp.mkDefaultMethods).toMethodsRef
       (← Simp.mkContext)
       (← ST.mkRef {})

def DataSynthM.runWith {α : Type} (e : DataSynthM α) (ctx : Context) (methods : Simp.MethodsRef)
    (simpCtx : Simp.Context) (simpState : IO.Ref Simp.State) : MetaM α := do
  e ctx (← ST.mkRef {}) (← ST.mkRef {}) methods simpCtx simpState

/-- Log error message that will displayed to the user at the end. -/
def logError (msg : MessageData) : DataSynthM Unit := do
  modify fun s =>
    {s with msgLog := msg :: s.msgLog }


initialize dataSynthRef : IO.Ref (Goal → DataSynthM (Option Result)) ← IO.mkRef (fun _ =>
  return none)
def dataSynth (g : Goal) : DataSynthM (Option Result) := do (← dataSynthRef.get) g


/-- Structure representing function of the form

```
let y₁ := ..; ...; let yₘ := ...;
fun (x₁,...,xₙ) => b
```
where `leadingLets := #[y₁,...,yₘ]`, `xs := #[x₁,...,xₙ]` and `body := b`

`body` is and expresion of containing free/let variables `y₁,...,yₘ,x₁,...,xₙ` which are well
defined in the local context `lctx` and `insts`.
-/
structure FunData where
  lctx : LocalContext
  insts : LocalInstances
  leadingLets : Array Expr
  xs : Array Expr
  body : Expr
  deriving Inhabited

/-- Size of product type, assuming it is right associated
i.e. `prodSize (A×B×C) = 3` but `prodSize ((A×B)×C) = 2`. -/
private def prodSize (e : Expr) : Nat :=
  go e 1
where
  go (e : Expr) (n : Nat) :=
    match e with
    | mkApp2 (.const ``Prod _) _ Y =>
      go Y (n+1)
    | _ => n

def curryLambdaTelescope {α : Type} (f : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let .forallE _ xType _ _ := (← inferType f)
    | throwError "can't curry `{← ppExpr f}` not a function"

  let n := prodSize xType
  let f ← mkCurryFun n f

  lambdaBoundedTelescope f n k

def getFunData (f : Expr) : MetaM FunData := do
  letTelescope f fun ys f => do
  curryLambdaTelescope (← ensureEtaExpanded f) fun xs b => do
    let data : FunData :=
      { lctx := ← getLCtx
        insts := ← getLocalInstances
        leadingLets := ys
        xs := xs
        body := ← withConfig (fun cfg => {cfg with zeta:=false, zetaDelta:=false}) <|
          whnfR <| b }
    return data

namespace FunData

def pp (f : FunData) : MetaM String :=
  withLCtx f.lctx f.insts do
    let xnames ← f.xs.mapM (fun x => return toString (← ppExpr x))
    let binder :=
      if f.xs.size = 1 then
        xnames[0]!
      else
        "(" ++ ", ".intercalate xnames.toList ++ ")"
    return s!"fun {binder} => {← ppExpr f.body}"

/-- Return `fun ((x₁,x₂,...,xₙ) : X₁×X₂×...×Xₙ) => f x₁ ... xₙ)` -/
def toExpr (f : FunData) : MetaM Expr :=
  withLCtx f.lctx f.insts do
    mkUncurryLambdaFVars f.xs f.body (withLet:=false)
    >>=
    mkLambdaFVars f.leadingLets

/-- Returnns `(fun (x₁ : X₁) ((x₂,...,xₙ) : X₂×...×Xₙ) => f x₁ ... xₙ)` -/
def toExprCurry1 (f : FunData) : MetaM Expr :=
  withLCtx f.lctx f.insts do
    mkLambdaFVars #[f.xs[0]!] (← mkUncurryLambdaFVars f.xs[1:] f.body (withLet:=false))
    >>=
    mkLambdaFVars f.leadingLets

inductive FunHead where
  | bvar (i : Nat)
  | fvar (id : FVarId)
  | app
  | letE
  | lam
  | unimplemented
  deriving Repr

/-- Head of the function body. -/
def funHead (f : FunData) : MetaM FunHead :=
  match f.body with
  | .const .. | .proj .. | .app .. => return .app
  | .fvar xId =>
    let x := Expr.fvar xId
    if let .some i := f.xs.findIdx? (fun x' => x == x') then
      return .bvar i
    else
      return .fvar xId
  | .letE .. => return .letE
  | .lam .. => return .lam
  | .sort .. | .mdata .. | .mvar .. | .forallE .. | .bvar .. | .lit .. =>
    withLCtx f.lctx f.insts do
      throwError "invalid function body, ctor:{f.body.ctorName}\n{← ppExpr f.body}"

/-- For function `f` representing `fun ((x₁,x₂,...,xₙ) : X₁×X₂×...×Xₙ) (y : Y) => f x₁ ... xₙ) y`
    return `y` as free variables and `fun ((x₁,x₂,...,xₙ) : X₁×X₂×...×Xₙ) => f x₁ ... xₙ) y`
    i.e. removes `y` binder in the body. -/
def bodyLambdaTelescope1 {α : Type} (f : FunData)
    (k : Expr → FunData → DataSynthM α) : DataSynthM α := do
  withLCtx f.lctx f.insts do
    let .lam n t b bi  := f.body
      | throwError "FunData.introBodyLambda: expected lambda in the function body {←f.pp}"
    withLocalDecl n bi t fun y => do
      let f : FunData := {
        lctx := ← getLCtx
        insts := ← getLocalInstances
        leadingLets := f.leadingLets
        xs := f.xs
        body := b.instantiate1 y
      }
      k y f

def lambdaTelescope1 {α : Type} (f : FunData)
    (k : Expr → FunData → DataSynthM α) : DataSynthM α := do
  withLCtx f.lctx f.insts do
    k f.xs[0]! {f with xs := f.xs[1:]}

/-- If function body has leading let binding we distinguish three cases. -/
inductive BodyLetCase where
/-- Function is in the form
```
fun x =>
  let y := g x
  f y
```
i.e. body of let does not depend on `x`-/
| comp (f g : FunData)
/-- Function is in the form
```
fun x =>
  let y := g x
  f y x
```
let binding in its generality.

Returned `f` is a function in `y,x₁,...,xₙ` for `x = (x₁,...,xₙ)`. -/
| letE (f g : FunData)
/-- Function is in the form
```
fun x =>
  let y := v
  f y x
```
or
```
fun x =>
  let y := v
  f x
```
i.e. value of let binding does not depend on the function argument or body of let does not depend
on the let value
-/
| simple (f : FunData)

def getBodyLetCase (f : FunData) : MetaM BodyLetCase := do
  let .letE n t v b _ :=
      f.body | panic! "getBodyLetCase error: function body is expected to contain let binding!"

  if ¬b.hasLooseBVars then
    return .simple {f with body := b}

  withLCtx f.lctx f.insts do

  let v ← withConfig (fun cfg => {cfg with zeta:=false, zetaDelta:=false}) <|
    whnfR v

  if v.isFVar then
    return .simple {f with body := b.instantiate1 v}

  let containsX (e : Expr) : Bool := (e.hasAnyFVar (fun id => f.xs.contains (.fvar id)))

  if ¬(containsX v) then
    withLetDecl n t v fun y => do
      return .simple {
        lctx := ← getLCtx
        insts := ← getLocalInstances
        leadingLets := f.leadingLets.push y
        xs := f.xs
        body := b.instantiate1 y
      }
  else
    if ¬(containsX b) then
       return .comp
         (← withLocalDecl n .default t fun y => do pure {
           lctx := ← getLCtx
           insts := ← getLocalInstances
           leadingLets := f.leadingLets
           xs := #[y]
           body := b.instantiate1 y
         })
         { -- g
           lctx := ← getLCtx
           insts := ← getLocalInstances
           leadingLets := f.leadingLets
           xs := f.xs
           body := v
         }
    else
       return .letE
         (← withLocalDecl n .default t fun y => do pure {
           lctx := ← getLCtx
           insts := ← getLocalInstances
           leadingLets := f.leadingLets
           xs := #[y] ++ f.xs
           body := b.instantiate1 y
         })
         { -- g
           lctx := ← getLCtx
           insts := ← getLocalInstances
           leadingLets := f.leadingLets
           xs := f.xs
           body := v
         }

/-- Given a function `f : X → Y` find
`p₁ : X → X₁`, `p₂ : X → X₂`, `q : X₁ → X₂ → X` and `g : X₁ → Y`. -/
def decomposeDomain? (f : FunData) : MetaM (Option (Expr × Expr × Expr × FunData)) := do
  withLCtx f.lctx f.insts do

    if f.xs.size ≤ 1 then
      return none

    let vars := (← f.body.collectFVars |>.run {}).2.fvarSet
    let (xs₁, xs₂) := f.xs.partition (fun x => vars.contains x.fvarId!)

    if xs₂.size = 0 then
      return none

    let g : FunData := {f with xs := xs₁}

    let p₁ ←
      mkUncurryLambdaFVars f.xs (← mkProdElem xs₁) (withLet:=false)
    let p₂ ←
      mkUncurryLambdaFVars f.xs (← mkProdElem xs₂) (withLet:=false)

    let q ←
      mkUncurryLambdaFVars xs₂ (← mkProdElem f.xs) (withLet:=false)
      >>=
      mkUncurryLambdaFVars xs₁ (withLet:=false)

    return some (p₁,p₂,q,g)

/-- For `fun (x₀, x₁, …, xₙ) => xᵢ` with `0 < i`, the composition of `fun (x₁, …, xₙ) => xᵢ`
after `Prod.snd`. The input of a function is curried along its right-nested product, so a
projection such as `x.2.2` arrives here as a bound variable, which no rule matches. -/
def projDecomposition? (fData : FunData) : MetaM (Option (FunData × FunData)) := do
  withLCtx fData.lctx fData.insts do
  let .fvar xId := fData.body | return none
  let some i := fData.xs.findIdx? (· == .fvar xId) | return none
  if i = 0 ∨ fData.xs.size ≤ 1 then return none
  let .forallE _ dom _ _ ← whnfR (← inferType (← fData.toExpr)) | return none
  withLocalDeclD `x dom fun x => do
    let g : FunData := {
      lctx := ← getLCtx
      insts := ← getLocalInstances
      leadingLets := fData.leadingLets
      xs := #[x]
      body := ← mkAppM ``Prod.snd #[x]
    }
    let f : FunData := { fData with xs := fData.xs.extract 1 fData.xs.size }
    return some (f, g)

/-- Tries to write function `fun (x₁,...,xₙ) => f x₁ ... x₂` as composition of two non-trivial
functions. -/
def nontrivialAppDecomposition (fData : FunData) : MetaM (Option (FunData × FunData)) := do
  withLCtx fData.lctx fData.insts do
  match fData.body with
  | .proj t i b => do

    if (fData.xs.size = 1) ∧ (b == fData.xs[0]!) then return .none

    let f : FunData := ← withLocalDeclD `x (← inferType b) fun x => do pure {
      lctx := ← getLCtx
      insts := ← getLocalInstances
      leadingLets := #[]
      xs := #[x]
      body := .proj t i x
    }

    let g : FunData := {
      lctx := fData.lctx
      insts := fData.insts
      leadingLets := fData.leadingLets
      xs := fData.xs
      body := b
    }

    return .some (f,g)

  | .app .. =>

    let fn := fData.body.getAppFn
    let args := fData.body.getAppArgs'

    let containsX (e : Expr) : Bool := (e.hasAnyFVar (fun id => fData.xs.contains (.fvar id)))

    if containsX fn then return none

    let mut depArgIds : Array Nat := #[]
    let mut yVals : Array Expr := #[]
    let mut yNames : Array Name := #[]
    for arg in args, i in [0:args.size] do
      if containsX arg then
        depArgIds := depArgIds.push i
        yVals := yVals.push arg
        yNames := yNames.push (Name.appendAfter `y (toString i))

    if depArgIds.size = 0 then return none

    withLocalDecls' yNames .default (← yVals.mapM inferType) fun yVars => do

      let args' := (depArgIds.zip yVars).foldl (init:=args) (fun args' (i,var) => args'.set! i var)

      let f : FunData := {
        lctx := ← getLCtx
        insts := ← getLocalInstances
        leadingLets := fData.leadingLets
        xs := yVars
        body := ← withConfig (fun cfg => {cfg with zeta:=false, zetaDelta:=false}) <|
          whnfR <| mkAppN fn args'
      }

      let g : FunData := {
        lctx := ← getLCtx
        insts := ← getLocalInstances
        leadingLets := fData.leadingLets
        xs := fData.xs
        body := ← mkProdElem yVals
      }

      if (← isDefEq (← fData.toExpr) (← f.toExpr)) ||
         (← isDefEq (← fData.toExpr) (← g.toExpr)) then
        return none

      return .some (f,g)
  | _ => return .none

end FunData

initialize dataSynthFunRef : IO.Ref (Goal → FunData → DataSynthM (Option Result)) ←
  IO.mkRef (fun _ _ => return none)

/-- Tactic `data_synth` driven by a input function `f` -/
def dataSynthFun (e : Goal) (f : FunData) : DataSynthM (Option Result) := do
  (← dataSynthFunRef.get) e f


end Cslib.Tactic.DataSynth

end
