/-
Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomáš Skřivan
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/FunProp/Core.lean`)

public import CslibFrontier.Tactic.DataSynth.Types
public import CslibFrontier.Tactic.DataSynth.Theorems
public meta import CslibFrontier.Tactic.DataSynth.Types
public meta import CslibFrontier.Tactic.DataSynth.Theorems
public meta import Mathlib.Tactic.FunProp.Decl
public meta import Lean.Meta.Transform
public meta import Lean.Elab.SyntheticMVars

/-!
# The `data_synth` search

`data_synth` solves a goal `P a₁ … aₙ` whose output arguments are unknown by applying registered
theorems and solving their `data_synth` hypotheses recursively. Without an input function it looks
up general theorems by the goal's conclusion. With one, it decomposes the function: constant
functions, compositions `f ∘ g` (splitting an application into its head and the tuple of its
arguments), `let` bindings, lambdas and unused domain components each have their own lambda
theorem. Results and failures are cached by goal.

Ported from `SciLean.Tactic.DataSynth.Main` of SciLean (https://github.com/lecopivo/SciLean,
Apache-2.0) at commit `95f8119a2884e9c41f82136523bd5568ea7075c5`. Changes: the namespace is
`Cslib.Tactic.DataSynth`; the `lsimp` normalization step is dropped; commented-out code is removed;
the trace class `Meta.Tactic.data_synth` is registered in `CslibFrontier.Tactic.DataSynth.Theorems`.
-/

public meta section


namespace Cslib.Tactic.DataSynth

open Lean Meta

/-- Tracing node that does not do any pretty printing so it is usefull for profiling. -/
private def withProfileTrace {α : Type} (msg : String) (x : DataSynthM α) : DataSynthM α :=
  withTraceNode `Meta.Tactic.data_synth.profile (fun _ => return msg) x

private def withMainTrace {α : Type} (msg : Except Exception α → DataSynthM MessageData)
    (x : DataSynthM α) :
    DataSynthM α :=
  withTraceNode `Meta.Tactic.data_synth msg x

def reduceProdProj (e : Expr) : Expr :=
  match e with
  | .proj ``Prod 0 xy
  | mkApp3 (.const ``Prod.fst _) _ _ xy =>
    match reduceProdProj xy with
    | (mkApp4 (.const ``Prod.mk _) _ _ x _) => x
    | xy => .proj ``Prod 0 xy
  | .proj ``Prod 1 xy
  | mkApp3 (.const ``Prod.snd _) _ _ xy =>
    match reduceProdProj xy with
    | (mkApp4 (.const ``Prod.mk _) _ _ _ y) => y
    | xy => .proj ``Prod 1 xy
  | _ => e

def mkLetE (n : Name) (t v : Expr) (ndep : Bool) (b : Expr) : Expr :=
  .letE n t v b ndep

def normalizeLet' (e : Expr) : CoreM Expr :=

 Lean.Core.transform e
   (post := fun e =>
     match e with
     | mkApp3 (.const ``Prod.fst _) _ _ (mkApp4 (.const ``Prod.mk _) _ _ x _y) =>
       return .done x
     | mkApp3 (.const ``Prod.snd _) _ _ (mkApp4 (.const ``Prod.mk _) _ _ _x y) =>
       return .done y
     | .proj ``Prod 0 (mkApp4 (.const ``Prod.mk _) _ _ x _y) =>
       return .done x
     | .proj ``Prod 1 (mkApp4 (.const ``Prod.mk _) _ _ _x y) =>
       return .done y
     | _ => return .done e)

   (pre := fun e =>
     match e with
     | .letE n t v b ndep =>
       match v with
       | .letE n' t' v' v ndep' =>
         let b := b.liftLooseBVars 1 1
         return .visit (.letE n' t' v' (.letE n t v b ndep) ndep')

       | (mkApp4 (.const ``Prod.mk [u,v]) X Y x y) =>

         let b := b.liftLooseBVars 1 2
         let b := b.instantiate1 (mkApp4 (.const ``Prod.mk [u,v]) X Y (.bvar 1) (.bvar 0))

         return .visit <|
           mkLetE (n.appendAfter "₁") X x ndep <|
           mkLetE (n.appendAfter "₂") Y (y.liftLooseBVars 0 1) ndep b

       | (.bvar ..) | (.fvar ..) | (.lam ..) =>
         return .visit <| b.instantiate1 v

       | (.app (.lam _ _ b' _) x) =>
         return .visit <| .letE n t (b'.instantiate1 x) b ndep
       | _ => return .continue
     | _ => return .continue)

open Lean Meta in
partial def splitLet (e : Expr) : Expr :=
  match e.headBeta with
  | .letE n t v b ndep =>

    match v.headBeta with
    | .letE n' t' v' v ndep' =>
      let b := b.liftLooseBVars 1 1
      splitLet <| .letE n' t' v' (.letE n t v b ndep) ndep'

    | (mkApp4 (.const ``Prod.mk [u,v]) X Y x y) =>

      let b := b.liftLooseBVars 1 2
      let b := b.instantiate1 (mkApp4 (.const ``Prod.mk [u,v]) X Y (.bvar 1) (.bvar 0))

      splitLet <|
        mkLetE (n.appendAfter "₁") X x ndep <|
        mkLetE (n.appendAfter "₂") Y (y.liftLooseBVars 0 1) ndep b

    | (.bvar ..) | (.fvar ..) | (.lam ..) =>
      splitLet <| b.instantiate1 v

    | (.app (.lam _ _ b' _) x) =>
      splitLet <| .letE n t (b'.instantiate1 x) b ndep

    | v =>
      let v' := splitLet v
      if v==v' then
        .letE n t v' (splitLet b) ndep
      else
        splitLet (.letE n t v' (splitLet b) ndep)

  | .proj ``Prod ..
  | (mkApp3 (.const ``Prod.fst _) ..)
  | (mkApp3 (.const ``Prod.snd _) ..) =>
    let v' := reduceProdProj e
    if v'==e then
      e
    else
      splitLet v'
  | .app f x =>
    .app (splitLet f) (splitLet x)
  | .lam n t b bi =>
    .lam n t (splitLet b) bi
  | .mdata d e =>
    .mdata d (splitLet e)
  | e => e

open Lean Meta in
partial def normalizeCore (e : Expr) : DataSynthM Expr := do
  checkCache { val := e : ExprStructEq } fun _ => Core.withIncRecDepth do
    match e.headBeta with
    | .letE n t v b ndep =>

      match v.headBeta with
      | .letE n' t' v' v ndep' =>
        let b := b.liftLooseBVars 1 1
        normalizeCore <| .letE n' t' v' (.letE n t v b ndep) ndep'

      | (mkApp4 (.const ``Prod.mk [u,v]) X Y x y) =>

        let b := b.liftLooseBVars 1 2
        let b := b.instantiate1 (mkApp4 (.const ``Prod.mk [u,v]) X Y (.bvar 1) (.bvar 0))

        normalizeCore <|
          mkLetE (n.appendAfter "₁") X x ndep <|
          mkLetE (n.appendAfter "₂") Y (y.liftLooseBVars 0 1) ndep b

      | (.bvar ..) | (.fvar ..) | (.lam ..) =>
        normalizeCore <| b.instantiate1 v

      | (.app (.lam _ _ b' _) x) =>
        normalizeCore <| .letE n t (b'.instantiate1 x) b ndep

      | v => do
        let v' ← normalizeCore v
        if v==v' then
          let b' ← normalizeCore b
          if ¬b'.hasLooseBVar 0 then
            return b'.lowerLooseBVars 1 1
          else
            return (.letE n t v' b' ndep)
        else
          normalizeCore (.letE n t v' b ndep)

    | .proj ``Prod 0 xy =>
      match (← normalizeCore xy) with
      | mkApp4 (.const ``Prod.mk _) _ _ x _ => return x
      | .letE n t v b nonDep => normalizeCore (.letE n t v (.proj ``Prod 0 b) nonDep)
      | xy => return .proj ``Prod 0 xy
    | .proj ``Prod 1 xy =>
      match (← normalizeCore xy) with
      | mkApp4 (.const ``Prod.mk _) _ _ _ y => return y
      | .letE n t v b nonDep => normalizeCore (.letE n t v (.proj ``Prod 1 b) nonDep)
      | xy => return .proj ``Prod 1 xy
    | (mkApp3 (.const ``Prod.fst lvl) X Y xy) =>
      match (← normalizeCore xy) with
      | mkApp4 (.const ``Prod.mk _) _ _ x _ => return x
      | .letE n t v b nonDep =>
        normalizeCore (.letE n t v (mkApp3 (.const ``Prod.fst lvl) X Y b) nonDep)
      | xy => return (mkApp3 (.const ``Prod.fst lvl) X Y xy)
    | (mkApp3 (.const ``Prod.snd lvl) X Y xy) =>
      match (← normalizeCore xy) with
      | mkApp4 (.const ``Prod.mk _) _ _ _ y => return y
      | .letE n t v b nonDep =>
        normalizeCore (.letE n t v (mkApp3 (.const ``Prod.snd lvl) X Y b) nonDep)
      | xy => return (mkApp3 (.const ``Prod.snd lvl) X Y xy)
    | .app f x => do
      let f' ← normalizeCore f
      let x' ← normalizeCore x
      if f==f' ∧ x==x' then
        return .app f x
      else
        match f', x' with
        | .letE n t v b nonDep, x =>
          normalizeCore (.letE n t v (.app b (x.liftLooseBVars 0 1)) nonDep)
        | f, .letE n t v b nonDep =>
          normalizeCore (.letE n t v (.app (f.liftLooseBVars 0 1) b) nonDep)
        | f, x => normalizeCore (.app f x)
    | .lam n t b bi =>
      return .lam n t (← normalizeCore b) bi
    | .mdata d e =>
      return .mdata d (← normalizeCore e)
    | e => return e

/-- The value of a closed `ℕ` term built from numerals with `+`, `*`, `^`, `max` and `min` at
their standard instances, if it is one. -/
partial def evalNatArith? (e : Expr) : Option Nat :=
  match e.nat? with
  | some n => some n
  | none =>
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[.const ``Nat [], .const ``Nat [], .const ``Nat [], i, a, b]) =>
      if i == stdInst ``instAddNat ``instHAdd then bin (· + ·) a b else none
    | (``HMul.hMul, #[.const ``Nat [], .const ``Nat [], .const ``Nat [], i, a, b]) =>
      if i == stdInst ``instMulNat ``instHMul then bin (· * ·) a b else none
    | (``Max.max, #[.const ``Nat [], i, a, b]) =>
      if i == .const ``Nat.instMax [] then bin max a b else none
    | (``Min.min, #[.const ``Nat [], i, a, b]) =>
      if i == .const ``instMinNat [] then bin min a b else none
    | _ => none
where
  stdInst (inst h : Name) : Expr := mkApp2 (.const h [0]) (.const ``Nat []) (.const inst [])
  bin (op : Nat → Nat → Nat) (a b : Expr) : Option Nat := do
    return op (← evalNatArith? a) (← evalNatArith? b)

/-- Replace every closed `ℕ` arithmetic subterm of `e` by its numeral (a definitional
equality). -/
def reduceNatArith (e : Expr) : CoreM Expr :=
  Core.transform e (pre := fun e =>
    if e.isApp then
      match evalNatArith? e with
      | some n => return .done (mkNatLit n)
      | none => return .continue
    else return .continue)

def normalize (e : Expr) : DataSynthM (Simp.Result) := do

  withMainTrace
    (fun _ => return m!"normalization") do

  let cfg := (← read).config

  let e ← instantiateMVars e
  let e₀ := e
  let mut e := e

  if cfg.normalizeLet' then
    e ← normalizeLet' e

  if cfg.normalizeLet then
    e := splitLet e

  if cfg.norm_core then
    e ← normalizeCore e

  if cfg.norm_dsimp then
    e ← Simp.dsimp e

  if cfg.normNat then
    e ← reduceNatArith e

  let mut r : Simp.Result := { expr := e }

  if cfg.norm_simp then
    r ← r.mkEqTrans (← Simp.simp r.expr)

  if ¬(e₀==r.expr) then
    trace[Meta.Tactic.data_synth.normalize] m!"\n{e₀}\n==>\n{r.expr}"

  r ← r.mkEqTrans (← (← read).normalize r.expr)

  return r

/-- Normalize the data of `r`. With `normalizeAtEnd`, intermediate results (`final := false`)
only have their metavariables instantiated, and the top-level result is normalized once. -/
def Result.normalize (r : Result) (final := false) : DataSynthM Result := do
  withProfileTrace "normalize result" do
  let cfg := (← read).config
  let xs ← r.xs.mapM instantiateMVars
  if cfg.normalizeAtEnd && !final then
    return { r with xs }
  let rs ← xs.mapM DataSynth.normalize
  -- the proof's type is the goal at `r.xs`, which instantiates to the goal at `xs`
  if cfg.skipTrivialCongr &&
      (xs.zip rs).all (fun (x, r) => r.proof?.isNone && r.expr == x) then
    return { r with xs }
  -- a definitional normalization of the final data needs only a type ascription
  if final && rs.all (·.proof?.isNone) then
    let xs := rs.map (·.expr)
    return { r with xs, proof := ← mkExpectedTypeHint r.proof (r.goal.goal.beta xs) }
  withProfileTrace "congr" do
  r.congr rs

/-- `e` with its subterms at depth `d` (counting arguments and binder bodies, not the
application spine) replaced by fresh metavariables, which a discrimination tree lookup treats as
wildcards. -/
partial def truncateExpr (e : Expr) (d : Nat) : MetaM Expr := do
  match e with
  | .mdata _ b => truncateExpr b d
  | .app f a =>
    if d == 0 then mkFreshExprMVar none else
    return .app (← truncateSpine f d) (← truncateExpr a (d - 1))
  | .lam n t b bi =>
    if d == 0 then mkFreshExprMVar none else return .lam n t (← truncateExpr b (d - 1)) bi
  | .proj s i b =>
    if d == 0 then mkFreshExprMVar none else return .proj s i (← truncateExpr b (d - 1))
  | e => return e
where
  truncateSpine (f : Expr) (d : Nat) : MetaM Expr := do
    match f with
    | .app f a => return .app (← truncateSpine f d) (← truncateExpr a (d - 1))
    | f => truncateExpr f d

def Goal.getCandidateTheorems (g : Goal) : DataSynthM (Array GeneralTheorem) := do
  withProfileTrace "candidates" do
  let (_,e) ← g.mkFreshProofGoal
  let e ← match (← read).config.lookupDepth with
    | 0 => pure e
    | d => truncateExpr e d
  let cfg := (← read).config
  let ext := dataSynthTheoremsExt.getState (← getEnv)
  let lookup (tree : RefinedDiscrTree GeneralTheorem) :
      MetaM (Array (Array GeneralTheorem × (Nat × Nat)) × RefinedDiscrTree GeneralTheorem) := do
    if cfg.candidateExtraArgs then
      getMatchWithExtra' tree e (unify := true)
    else
      -- the conclusions of `data_synth` theorems are full applications of the declaration, so a
      -- lookup of the goal with arguments removed finds nothing
      let (r, tree) ← tree.getMatch e (unify := true) (matchRootStar := true)
      let mut results := #[]
      for (score, arrs) in r.elts do
        for thms in arrs do
          results := results.push (thms, (score, 0))
      return (results, tree)
  if cfg.headIndex then
    if let some i := g.dataSynthDecl.inputArg then
      let h ← funHeadKey (e.getArg! i)
      -- a metavariable function may match any theorem: use the tree for it
      if h != `_star then
        let thms := (ext.byHead[(g.dataSynthDecl.name, h)]?.getD #[]) ++
          (ext.byHead[(g.dataSynthDecl.name, `_star)]?.getD #[])
        -- `qsort` is not stable: sort by priority, then registration order
        return (thms.zipIdx.qsort fun (x, i) (y, j) =>
          x.priority > y.priority || (x.priority == y.priority && i < j)).map (·.1)
  let thms ←
    if cfg.cacheDiscrTree then do
      let start ← match (← get).theorems? with
        | some tree => pure tree
        | none => do
          let (fp, cached?) ← forcedTheoremsCache.get
          if let some tree := cached? then
            if cfg.cacheDiscrTreeGlobal && fp == ext.fingerprint then
              pure tree
            else pure ext.theorems
          else pure ext.theorems
      let (thms, tree) ← lookup start
      modify fun s => { s with theorems? := some tree }
      if cfg.cacheDiscrTreeGlobal then
        forcedTheoremsCache.set (ext.fingerprint, some tree)
      pure thms
    else
      (·.1) <$> lookup ext.theorems
  let thms := thms |>.map (·.1) |>.flatten |>.qsort (fun x y => x.priority > y.priority)
  return thms

def isDataSynthGoal? (e : Expr) : MetaM (Option Goal) := do

  let .some dataSynthDecl ← isDataSynth? e | return none

  let fn := e.getAppFn'
  let args := e.getAppArgs

  let mut outArgs := Array.replicate args.size false
  for i in dataSynthDecl.outputArgs do
    outArgs := outArgs.set! i true

  let e' ← go fn args.toList outArgs.toList #[]

  return some {
    goal := e'
    dataSynthDecl := dataSynthDecl
  }
where
  go (fn : Expr) (args : List Expr) (outArgs : List Bool) (fvars : Array Expr) :=
    match args, outArgs with
    | a :: as, false :: os => go (fn.app a) as os fvars
    | a :: as, true :: os => do
      withLocalDeclD `x (← inferType a) fun var => do
        go (fn.app var) as os (fvars.push var)
    | [], _
    | _ , [] => mkLambdaFVars fvars fn

def Goal.assumption? (goal : Goal) : DataSynthM (Option Result) := do
  withProfileTrace "assumption?" do
  (← getLCtx).findDeclRevM? fun localDecl => do
    forallTelescope localDecl.type fun _xs type => do
    if localDecl.isImplementationDetail then
      return none
    else if type.isAppOf' goal.dataSynthDecl.name then
      let (_,e) ← goal.mkFreshProofGoal
      let (ys, _, type') ← forallMetaTelescope localDecl.type
      if (← isDefEq e type') then
        return ← goal.getResultFrom (mkAppN (.fvar localDecl.fvarId) ys)
      else
        return none
    else
      return none

def discharge? (e : Expr) : DataSynthM (Option Expr) := do
  (← read).discharge e

def synthesizeAutoParam (x X : Expr) : DataSynthM Bool := do
  let .some (.const tacticDecl ..) := X.getAutoParamTactic?
    | return false
  let env ← getEnv
  match Lean.Elab.evalSyntaxConstant env (← getOptions) tacticDecl with
  | .error err       => throwError err
  | .ok tacticSyntax =>
    let X' := X.appFn!.appArg! -- extract the actual type from `autoParam _ _`
    let disch := Mathlib.Meta.FunProp.tacticToDischarge ⟨tacticSyntax⟩
    trace[Meta.Tactic.data_synth] "calling auto param tactic {tacticSyntax.prettyPrint} to prove \
      {X'}"
    let some r ← disch X' | return false
    try
      x.mvarId!.assignIfDefEq r
      trace[Meta.Tactic.data_synth] "auto param success"
      return true
    catch _e =>
      trace[Meta.Tactic.data_synth] "auto param failed"
      return false

def synthesizeArgument (x : Expr) : DataSynthM Bool := do
  let x ← instantiateMVars x
  let X ← inferType x

  unless x.isMVar do return true
  withProfileTrace "synthesizeArgument" do

  let b ← forallTelescope X fun ys X => do
    if let .some g ← isDataSynthGoal? X then
      if let .some r ← do dataSynth g then
        try
          x.mvarId!.assignIfDefEq (← mkLambdaFVars ys r.proof)
          return true
        catch e =>
          trace[Meta.Tactic.data_synth] m!"failed to assign {(← mkLambdaFVars ys r.proof)} to {x}"
          trace[Meta.Tactic.data_synth] e.toMessageData
          pure ()

      if let some r ← g.assumption? then
        try
          x.mvarId!.assignIfDefEq (← mkLambdaFVars ys r.proof)
          return true
        catch e =>
          trace[Meta.Tactic.data_synth] m!"failed to assign {(← mkLambdaFVars ys r.proof)} to {x}"
          trace[Meta.Tactic.data_synth] e.toMessageData
          pure ()

    return false
  if b then return true

  if let .some _ ← isClass? X then
    try
      let inst ← synthInstance X
      x.mvarId!.assignIfDefEq inst
      return true
    catch _ =>
      pure ()

  if X.isAppOfArity' ``autoParam 2 then
    if ← synthesizeAutoParam x X then
      return true

  if (← inferType X).isProp then
    try
      x.mvarId!.assumption
      return true
    catch _ =>
      pure ()

  if (← inferType X).isProp then
    if let .some prf ← discharge? X then
      if ← isDefEq (← inferType prf) X then
        try
          x.mvarId!.assignIfDefEq prf
          return true
        catch _ =>
          trace[Meta.Tactic.data_synth] m!"failed to assign {prf} to {x}"
          pure ()

  return false

/- Apply theorem `thm` to solve `e`.

You can provide certain theorem arguments explicitelly with `hint` i.e. for `hint = #[(id₁,e₁),...]`
we assign `eᵢ` to `idᵢ`-th argument of theorem `thm`.

Hints `hintPre` are applied before unification of `e` with theorem statement and `hintPost` are
applied after unification.
 -/
def tryTheorem? (e : Expr) (thm : Theorem)
    (hintPre hintPost : Array (Nat × Expr) := #[]) : DataSynthM (Option Expr) := do

  withMainTrace
    (fun _ => return m!"applying {← ppOrigin (.decl thm.thmName)}") do

  let thmProof ← thm.getProof
  let type ← inferType thmProof
  let (xs, _, type) ← forallMetaTelescope type
  let thmProof := thmProof.beta xs

  let argNames ← getConstArgNames thm.thmName
  for (id, arg) in hintPre do
    let mvarId := xs[id]!.mvarId!
    if ¬(← mvarId.isAssigned) then
      try
        mvarId.assignIfDefEq arg
        trace[Meta.Tactic.data_synth] "setting {argNames[id]!} to {arg}"
      catch _e =>
        trace[Meta.Tactic.data_synth] "failed to set {Expr.mvar mvarId} to {arg}"
        return none

  unless (← withProfileTrace "unify" (isDefEq e type)) do
    trace[Meta.Tactic.data_synth] "unification failed\n{e}\n=?=\n{type}"
    return none

  for (id, arg) in hintPost do
    let mvarId := xs[id]!.mvarId!
    if ¬(← mvarId.isAssigned) then
      try
        mvarId.assignIfDefEq arg
        trace[Meta.Tactic.data_synth] "setting {argNames[id]!} to {arg}"
      catch _e =>
        trace[Meta.Tactic.data_synth] "failed to set {Expr.mvar mvarId} to {arg}"
        return none

  withProfileTrace "synthesize arguments" do
    for x in xs do
      let _ ← synthesizeArgument x

  for x in xs do
    let x ← instantiateMVars x
    if x.isMVar then
      logError m!"failed to synthesize argument {← inferType x} when applying \
        {(← ppOrigin (.decl thm.thmName))}"
      trace[Meta.Tactic.data_synth] "failed to synthesize argument {x} : {← inferType x}"
      return none

  return some thmProof

/-- Same as `tryTheorem?` but post hints are lazily evaluated only after unification succeded! -/
def tryTheorem?' (e : Expr) (thm : Theorem)
    (hintPre : Array (Nat × Expr)) (hintPost : DataSynthM (Option (Array (Nat × Expr)))) :
    DataSynthM (Option Expr) := do

  withMainTrace
    (fun _ => return m!"applying {← ppOrigin (.decl thm.thmName)}") do

  let thmProof ← thm.getProof
  let type ← inferType thmProof
  let (xs, _, type) ← forallMetaTelescope type
  let thmProof := thmProof.beta xs

  let argNames ← getConstArgNames thm.thmName
  for (id, arg) in hintPre do
    let mvarId := xs[id]!.mvarId!
    if ¬(← mvarId.isAssigned) then
      try
        mvarId.assignIfDefEq arg
        trace[Meta.Tactic.data_synth] "setting {argNames[id]!} to {arg}"
      catch _e =>
        trace[Meta.Tactic.data_synth] "failed to set {Expr.mvar mvarId} to {arg}"
        return none

  unless (← withProfileTrace "unify" (isDefEq e type)) do
    trace[Meta.Tactic.data_synth] "unification failed\n{e}\n=?=\n{type}"
    return none

  let .some hintPost ← hintPost | return none
  for (id, arg) in hintPost do
    let mvarId := xs[id]!.mvarId!
    if ¬(← mvarId.isAssigned) then
      try
        mvarId.assignIfDefEq arg
        trace[Meta.Tactic.data_synth] "setting {argNames[id]!} to {arg}"
      catch _e =>
        trace[Meta.Tactic.data_synth] "failed to set {Expr.mvar mvarId} to {arg}"
        return none

  withProfileTrace "synthesize arguments" do
    for x in xs do
      let _ ← synthesizeArgument x

  for x in xs do
    let x ← instantiateMVars x
    if x.isMVar then
      logError m!"failed to synthesize argument {← inferType x} when applying \
        {(← ppOrigin (.decl thm.thmName))}"
      trace[Meta.Tactic.data_synth] "failed to synthesize argument {x} : {← inferType x}"
      return none

  let thmProof ← instantiateMVars thmProof

  if thmProof.hasMVar then
    let mvars := (e.collectMVars {}).result
    if h : 0 < mvars.size then
      throwError m!"proof contains mvar {mvars[0]}"
    let valLvlMVars := (collectLevelMVars {} e).result
    if h : 0 < valLvlMVars.size then
      throwError m!"proof contains level mvar {Level.mvar valLvlMVars[0]}"
    trace[Meta.Tactic.data_synth] "bug in data_synth"

  return some thmProof

def Goal.tryTheorem? (goal : Goal) (thm : Theorem)
    (hintPre hintPost : Array (Nat × Expr) := #[]) : DataSynthM (Option Result) := do
  withProfileTrace "tryTheorem" do

  let (xs, e) ← goal.mkFreshProofGoal

  let .some prf ← DataSynth.tryTheorem? e thm hintPre hintPost | return none

  let mut r := Result.mk xs prf goal

  r ← r.normalize

  return r

def Goal.tryTheorem?' (goal : Goal) (thm : Theorem)
    (hintPre : Array (Nat × Expr)) (hintPost : DataSynthM (Option (Array (Nat × Expr)))) :
    DataSynthM (Option Result) := do
  withProfileTrace "tryTheorem" do

  let (xs, e) ← goal.mkFreshProofGoal

  let .some prf ← DataSynth.tryTheorem?' e thm hintPre hintPost | return none

  let mut r := Result.mk xs prf goal

  r ← r.normalize

  return r

partial def main (goal : Goal) : DataSynthM (Option Result) := do
  withProfileTrace "main" do

  let thms ← -- withConfig (fun cfg => {cfg with zeta:=false, zetaDelta:=false}) <|
    goal.getCandidateTheorems

  trace[Meta.Tactic.data_synth] "candidates {thms.map (fun t => t.thmName)}"
  if thms.size = 0 then
    logError m!"no candidate theorems for {← goal.pp}"

  for thm in thms do
    if let .some r ← goal.tryTheorem? thm.toTheorem then
      return r

  if let some r ← goal.assumption? then
    return r

  return none

/-- The cache key of `goal`: with `cacheModuloMVars`, its assigned metavariables instantiated and
the others abstracted, so that goals differing only in which unassigned metavariable stands for an
argument (such as an intermediate encoding still to be chosen) share an entry. -/
def Goal.cacheKey (goal : Goal) : DataSynthM Goal := do
  unless (← read).config.cacheModuloMVars do return goal
  let e ← instantiateMVars goal.goal
  let e ← if e.hasMVar then (·.expr) <$> abstractMVars e else pure e
  return { goal with goal := e }

/-- Look `goal` up in the caches, or solve it with `solve` and record the outcome. A cached result
for an alpha-equivalent goal is reused by unifying its statement with `goal`, which assigns the
metavariables of `goal` as the original search did. -/
def withCache (goal : Goal) (solve : DataSynthM (Option Result)) :
    DataSynthM (Option Result) := do
  let key ← goal.cacheKey
  if (← get).failedCache.contains key then
    trace[Meta.Tactic.data_synth] "using cached failure"
    return none
  match (← get).cache[key]? with
  | some r =>
    if key.goal == goal.goal then
      trace[Meta.Tactic.data_synth] "using cached result"
      return r
    try
      let r ← withProfileTrace "reuse cached result" (goal.getResultFrom r.proof)
      trace[Meta.Tactic.data_synth] "using cached result"
      return r
    catch _ =>
      pure ()
  | none => pure ()
  match ← solve with
  | some r =>
    modify (fun s => {s with cache := s.cache.insert key r})
    return r
  | none =>
    modify (fun s => {s with failedCache := s.failedCache.insert key})
    return none

def mainCached (goal : Goal) (initialTrace := true) : DataSynthM (Option Result) := do

  let go := withCache goal (main goal)

  if initialTrace then
    withMainTrace
      (fun r =>
        match r with
        | .ok (some _r) => return m!"[✅] {← goal.pp}"
        | .ok none => return m!"[❌] {← goal.pp}"
        | .error e => return m!"[💥️] {← goal.pp}\n{e.toMessageData}")
      go
  else
    go

def Goal.getInputFun? (g : Goal) : MetaM (Option Expr) := do
  let some i := g.dataSynthDecl.inputArg | return none
  lambdaTelescope g.goal fun _ b => do
    return b.getArg! i


/-- Given goal for composition `f∘g` and given `f` and `g` return corresponding goals for `f` and
`g` -/
def compGoals (thm : LambdaTheorem) (fgGoal : Goal)
    (f g : Expr) : DataSynthM (Option (LambdaTheorem×Goal×Goal)) := do
  withProfileTrace "compGoals" do
    let .comp gId fId hgId hfId := thm.data | throwError m!"invalid composition theorem \
      {thm.thmName}"
    let (xs, _, statment) ← forallMetaTelescope (← inferType (← thm.getProof))
    try
      withMainTrace (fun _ => return m!"assigning data") do
      xs[gId]!.mvarId!.assignIfDefEq g
    catch _e =>
      throwError s!"failed assigning data {← ppExpr g} to {← ppExpr (xs[gId]!)} of type \
        {← ppExpr (← inferType xs[gId]!)}"

    try
      withMainTrace (fun _ => return m!"assigning data") do
      xs[fId]!.mvarId!.assignIfDefEq f
    catch _e =>
      throwError s!"failed assigning data {← ppExpr (xs[fId]!)} to {← ppExpr (xs[fId]!)} of type \
        {← ppExpr (← inferType xs[fId]!)}"

    let (_,rhs) ← fgGoal.mkFreshProofGoal
    if ¬(← isDefEq statment rhs) then
      trace[Meta.Tactic.data_synth] "failed to unify {← ppExpr statment} =?= {← ppExpr rhs}"
      return none

    for x in xs do
      if ¬(← x.mvarId!.isAssigned) then
        if let some _ ← isClass? (← inferType x) then
          try
            x.mvarId!.inferInstance
          catch _ =>
            pure ()

    let hg ← inferType xs[hgId]! >>= instantiateMVars
    let hf ← inferType xs[hfId]! >>= instantiateMVars
    trace[Meta.Tactic.data_synth] "comp subgoal hg: {hg}"
    trace[Meta.Tactic.data_synth] "comp subgoal hf: {hf}"
    let some ggoal ← isDataSynthGoal? hg | return none
    let some fgoal ← isDataSynthGoal? hf | return none
    return .some (thm, fgoal, ggoal)

/-- Given result for `f` and `g` return result for `f∘g` -/
def compResults (fgGoal : Goal) (thm : LambdaTheorem) (f g : Expr)
    (hf hg : Result) : DataSynthM (Option Result) := do
  withProfileTrace "compResults" do
    let (hintPre, hintPost) ← thm.getHint #[g,f,hg.proof,hf.proof]
    fgGoal.tryTheorem? thm.toTheorem hintPre hintPost

/-- Given goal for composition `fun x => let y:=g x; f y x` and given `f` and `g` return
corresponding goals for `↿f` and `g` -/
def letGoals (thm : LambdaTheorem) (fgGoal : Goal)
    (f g  : Expr) : DataSynthM (Option (Goal×Goal)) := do
  withProfileTrace "letGoals" do
  let .letE gId fId hgId hfId := thm.data | throwError m!"invalid let theorem {thm.thmName}"

  let (xs, _, statement) ←
    forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels thm.thmName))

  try
    withMainTrace (fun _ => return m!"assigning data") do
    xs[gId]!.mvarId!.assignIfDefEq g
  catch _e =>
    trace[Meta.Tactic.data_synth] "failed assigning `{g} : {← inferType g}`  to `{xs[gId]!} \
      :{← inferType xs[gId]!}`"
    trace[Meta.Tactic.data_synth] "{_e.toMessageData}"

    throwError s!"data_synth bug"

  try
    withMainTrace (fun _ => return m!"assigning data") do
    xs[fId]!.mvarId!.assignIfDefEq f
  catch _e =>
    trace[Meta.Tactic.data_synth] "failed assigning {f} to {xs[fId]!} of type \
      {← inferType xs[fId]!}"
    throwError s!"data_synth bug"

  let (_,rhs) ← fgGoal.mkFreshProofGoal
  if ¬(← isDefEq statement rhs) then
    trace[Meta.Tactic.data_synth] "failed to unify {← ppExpr statement} =?= {← ppExpr rhs}"
    return none

  for x in xs do
    if ¬(← x.mvarId!.isAssigned) then
      if let some _ ← isClass? (← inferType x) then
        try
          x.mvarId!.inferInstance
        catch _ =>
          pure ()

  let hg ← inferType xs[hgId]! >>= instantiateMVars
  let hf ← inferType xs[hfId]! >>= instantiateMVars
  let some ggoal ← isDataSynthGoal? hg
    | trace[Meta.Tactic.data_synth] "not data_synth goal {hg}"
      return none
  let some fgoal ← isDataSynthGoal? hf
    | trace[Meta.Tactic.data_synth] "not data_synth goal {hf}"
      return none
  return (fgoal, ggoal)

/-- Given result for `↿f` and `g` return result for `fun x => let y:=g x; f y x` -/
def letResults (fgGoal : Goal) (thm : LambdaTheorem) (f g : Expr)
    (hf hg : Result) : DataSynthM (Option Result) := do
  withProfileTrace "letResults" do
    let (hintPre,hintPost) ← thm.getHint #[g,f,hg.proof,hf.proof]
    fgGoal.tryTheorem? thm.toTheorem hintPre hintPost

/-- Given goal for composition `fun x => let y:=g x; f y x` and given `f` and `g` return
corresponding goal for `(f y ·)` -/
def letSkipGoals (thm : LambdaTheorem) (fgGoal : Goal) (f g  : Expr)
    (y : Expr) : DataSynthM (Option Goal) := do
  withProfileTrace "letSkipGoals" do
  let .letSkip gId fId hfId := thm.data | throwError m!"invalid let theorem {thm.thmName}"

  let (xs, _, statement) ←
    forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels thm.thmName))

  try
    withMainTrace (fun _ => return m!"assigning data") do
    xs[gId]!.mvarId!.assignIfDefEq g
  catch _e =>
    trace[Meta.Tactic.data_synth] "failed assigning `{g} : {← inferType g}`  to `{xs[gId]!} \
      :{← inferType xs[gId]!}`"
    trace[Meta.Tactic.data_synth] "{_e.toMessageData}"

    throwError s!"data_synth bug"

  try
    withMainTrace (fun _ => return m!"assigning data") do
    xs[fId]!.mvarId!.assignIfDefEq f
  catch _e =>
    trace[Meta.Tactic.data_synth] "failed assigning {f} to {xs[fId]!} of type \
      {← inferType xs[fId]!}"
    throwError s!"data_synth bug"

  let (_,rhs) ← fgGoal.mkFreshProofGoal
  if ¬(← isDefEq statement rhs) then
    trace[Meta.Tactic.data_synth] "failed to unify {← ppExpr statement} =?= {← ppExpr rhs}"
    return none

  for x in xs do
    if ¬(← x.mvarId!.isAssigned) then
      if let some _ ← isClass? (← inferType x) then
        try
          x.mvarId!.inferInstance
        catch _ =>
          pure ()

  let hf ← inferType xs[hfId]! >>= instantiateMVars
  let .forallE _ _ hf _ := hf | throwError "expected forall {← ppExpr hf}"
  let hf := hf.instantiate1 y
  let some fgoal ← isDataSynthGoal? hf | return none
  return fgoal

/-- Given result for `(f y ·)` return result for `fun x => let y:=g x; f y x` -/
def letSkipResults (fgGoal : Goal) (thm : LambdaTheorem) (f g y : Expr)
    (hfy : Result) : DataSynthM (Option Result) := do
  withProfileTrace "letSkipResults" do
    let (hintPre,hintPost) ← thm.getHint #[g,f, (← mkLambdaFVars #[y] hfy.proof)]
    fgGoal.tryTheorem? thm.toTheorem hintPre hintPost

set_option linter.unusedVariables false in
/-- Given goal for `fun x i => f x i` return goal for `fun x => f x i` -/
def piGoal (fGoal : Goal) (f : Expr) (i : Expr) : DataSynthM (Option (LambdaTheorem×Goal)) :=
  withProfileTrace "piGoals" do

  let thms ← getLambdaTheorems fGoal.dataSynthDecl.name .pi
  for thm in thms do
    let .pi fId hfId := thm.data | throwError m!"invalid pi theorem {thm.thmName}"

    let (xs, _, statement) ←
    forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels thm.thmName))

    try
      withMainTrace (fun _ => return m!"assigning data") do
      xs[fId]!.mvarId!.assignIfDefEq f
    catch _e =>
      throwError s!"{← ppExpr (xs[fId]!)} : {← ppExpr (← inferType xs[fId]!)} := {← ppExpr f}"

    let (_,rhs) ← fGoal.mkFreshProofGoal
    if ¬(← isDefEq statement rhs) then
      trace[Meta.Tactic.data_synth] "failed to unify {← ppExpr statement} =?= {← ppExpr rhs}"
      return none

    for x in xs do
      if ¬(← x.mvarId!.isAssigned) then
        if let some _ ← isClass? (← inferType x) then
          try
            x.mvarId!.inferInstance
          catch _ =>
            pure ()

    let hf ← inferType xs[hfId]! >>= instantiateMVars
    let .forallE _ _ hf _ := hf | throwError "expected forall {← ppExpr hf}"
    let hf := hf.instantiate1 i
    let some fgoal ← isDataSynthGoal? hf | return none
    return (thm,fgoal)
  return none

set_option linter.unusedVariables false in
/-- Given result for `(f · i)` and free variable `i` return result for `f`. -/
def piResult (fGoal : Goal) (thm : LambdaTheorem) (f : Expr) (i : Expr) (hfi : Result) :
    DataSynthM (Option Result) :=
  withProfileTrace "piResults" do
    let (hintPre,hintPost) ← thm.getHint #[f,(← mkLambdaFVars #[i] hfi.proof)]
    fGoal.tryTheorem? thm.toTheorem hintPre hintPost

def projGoals (thm : LambdaTheorem) (fGoal : Goal)
    (f g p₁ p₂ q : Expr) : DataSynthM (Option (LambdaTheorem×Goal)) := do
  withProfileTrace "projGoals" do

  let .proj fId gId p₁Id p₂Id qId hgId := thm.data
    | throwError m!"invalid proj theorem {thm.thmName}"

  let (xs, _, statement) ←
    forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels thm.thmName))

  try
    xs[fId]!.mvarId!.assignIfDefEq f
    xs[gId]!.mvarId!.assignIfDefEq g
    xs[p₁Id]!.mvarId!.assignIfDefEq p₁
    xs[p₂Id]!.mvarId!.assignIfDefEq p₂
    xs[qId]!.mvarId!.assignIfDefEq q
  catch e =>
    trace[Meta.Tactic.data_synth] s!"failed assigning projection data"
    trace[Meta.Tactic.data_synth] e.toMessageData
    pure ()

  let (_,rhs) ← fGoal.mkFreshProofGoal
  if ¬(← isDefEq statement rhs) then
    return none

  for x in xs do
    if ¬(← x.mvarId!.isAssigned) then
      if let some _ ← isClass? (← inferType x) then
        try
          x.mvarId!.inferInstance
        catch _ =>
          pure ()

  let hg ← inferType xs[hgId]! >>= instantiateMVars
  let some ggoal ← isDataSynthGoal? hg | return none
  return some (thm,ggoal)

/-- Given result for `↿f` and `g` return result for `fun x => let y:=g x; f y x` -/
def projResults (fGoal : Goal) (thm : LambdaTheorem) (f g p₁ p₂ q : Expr)
    (hg : Result) : DataSynthM (Option Result) := do
  withProfileTrace "projResults" do
    let (hintPre, hintPost) ← thm.getHint #[f,g,p₁,p₂,q,hg.proof]
    fGoal.tryTheorem? thm.toTheorem hintPre hintPost

def constCase? (goal : Goal) (f : FunData) : DataSynthM (Option Result) := do

  let vars := (← f.body.collectFVars |>.run {}).2.fvarSet
  let (xs₁, _) := f.xs.partition (fun x => vars.contains x.fvarId!)

  unless xs₁.size = 0 do return none
  withProfileTrace "const case" do
  withMainTrace (fun _ => return "constant function") do

  let thms ← getLambdaTheorems goal.dataSynthDecl.name .const

  for thm in thms do
    if let some r ← goal.tryTheorem? thm.toTheorem then
      return r

  return none

def decomposeDomain? (goal : Goal) (f : FunData) : DataSynthM (Option Result) := do
  if ¬(← read).config.domainDec then
    return none
  let some (p₁,p₂,q,g) ← f.decomposeDomain? | return none
  withProfileTrace "decomposeDomain" do
  withMainTrace (fun _ => pure m!"domain projection {p₁}") do

  let thms ← getLambdaTheorems goal.dataSynthDecl.name .proj
  for thm in thms do
    try
      let some (thm,ggoal) ← projGoals thm goal (← f.toExpr) (← g.toExpr) p₁ p₂ q | continue
      let some hg ← dataSynthFun ggoal g | continue
      let some r ← projResults goal thm (← f.toExpr) (← g.toExpr) p₁ p₂ q hg | continue
      let r ← r.normalize
      return r
    catch _ =>
      continue
  return none

def compCase (goal : Goal) (f g : FunData) : DataSynthM (Option Result) := do
  withProfileTrace "comp case" do
  let thms ← getLambdaTheorems goal.dataSynthDecl.name .comp
  for thm in thms do
    try
      let some (thm, fgoal, ggoal) ← compGoals thm goal (← f.toExpr) (← g.toExpr) | continue
      let (hf, hg) ← if (← read).config.compInnerFirst then
          -- solving `g` first assigns the intermediate arguments, such as an encoding, that
          -- `f`'s goal shares with it; instantiate them so that `f`'s goal is closed
          let some hg ← dataSynthFun ggoal g | continue
          let fgoal := { fgoal with goal := ← instantiateMVars fgoal.goal }
          let some hf ← dataSynthFun fgoal f | continue
          pure (hf, hg)
        else
          let some hf ← dataSynthFun fgoal f | continue
          let some hg ← dataSynthFun ggoal g | continue
          pure (hf, hg)
      let some r ← compResults goal thm (← f.toExpr) (← g.toExpr) hf hg | continue
      let r ← r.normalize
      return r
    catch e =>
      trace[Meta.Tactic.data_synth] e.toMessageData
      continue
  return none

def letCase (goal : Goal) (f g : FunData) : DataSynthM (Option Result) := do
  withProfileTrace "letCase" do
  let fExpr ← f.toExprCurry1
  let gExpr ← g.toExpr

  let thms ← getLambdaTheorems goal.dataSynthDecl.name .letE
  trace[Meta.Tactic.data_synth] "let theorems: {thms.map (fun t => t.thmName)}"
  for thm in thms do
    let .letE gId fId hgId hfId := thm.data | continue
    try
      trace[Meta.Tactic.data_synth] "trying let theorem {thm.thmName}"
      let some (fgoal, ggoal) ← letGoals thm goal fExpr gExpr | continue

      let hintPost : DataSynthM (Option (Array (Nat × Expr))) := do
        let some hg ←
          withProfileTrace "solving g" do
          dataSynthFun ggoal g | pure none
        let some hf ←
          withProfileTrace "solving f" do
          dataSynthFun fgoal f | pure none
        pure (.some #[(hgId,hg.proof),(hfId,hf.proof)])

      let hintPre := #[(gId,gExpr),(fId,fExpr)]

      let some r ← goal.tryTheorem?' thm.toTheorem hintPre hintPost | continue
      let r ← r.normalize
      return r
    catch e =>
      trace[Meta.Tactic.data_synth] "trying let theorem {thm.thmName} failed \
        badly\n{e.toMessageData}"

  let thms ← getLambdaTheorems goal.dataSynthDecl.name .letSkip
  trace[Meta.Tactic.data_synth] "let theorems: {thms.map (fun t => t.thmName)}"

  f.lambdaTelescope1 fun y fy => do
  for thm in thms do
    try
      trace[Meta.Tactic.data_synth] "trying let theorem {thm.thmName}"
      let some fygoal ← letSkipGoals thm goal fExpr gExpr y | continue
      let some hfy ←
        withProfileTrace "solving f" do
        dataSynthFun fygoal fy | continue

      let some r ← letSkipResults goal thm fExpr gExpr y hfy | continue
      let r ← r.normalize
      return r
    catch e =>
      trace[Meta.Tactic.data_synth] "trying let theorem {thm.thmName} failed \
        badly\n{e.toMessageData}"

  return none

def lamCase (goal : Goal) (f : FunData) : DataSynthM (Option Result) := do
  withProfileTrace "lamCase" do
  let fExpr ← f.toExpr
  f.bodyLambdaTelescope1 fun i fi => do
    let some (thm,figoal) ← piGoal goal fExpr i | return none
    let some hfi ← dataSynthFun figoal fi | return none
    let some r ← piResult goal thm fExpr i hfi | return none
    let r ← r.normalize
    return r

/-- Similar to `dataSynth` but driven by function. -/
partial def mainFun (goal : Goal) (f : FunData) : DataSynthM (Option Result) := do
  withIncRecDepth do
  withProfileTrace "mainFun" do

  if let some r ← constCase? goal f then
    return r

  if let some r ← decomposeDomain? goal f then
    return r

  trace[Meta.Tactic.data_synth] "main function {←f.pp}"

  let h ← f.funHead
  trace[Meta.Tactic.data_synth] "function case {repr h}"

  match h with
  | .app  | .fvar _ | .bvar _ =>
    if let .some r ← mainCached goal (initialTrace:=false) then
      return r
    else if let .some (f,g) ← f.nontrivialAppDecomposition then
      trace[Meta.Tactic.data_synth] "decomposition {← f.toExpr} ∘ {← g.toExpr}"
      compCase goal f g
    else if let .some (f,g) ← f.projDecomposition? then
      trace[Meta.Tactic.data_synth] "projection {← f.toExpr} ∘ {← g.toExpr}"
      compCase goal f g
    else
      return none
  | .letE =>
    match ← f.getBodyLetCase with
    | .comp f g => compCase goal f g
    | .letE f g => letCase goal f g
    | .simple f => dataSynthFun goal f
  | .lam => lamCase goal f
  | _ => return none

def mainFunCached (goal : Goal) (f : FunData) : DataSynthM (Option Result) := do

  withMainTrace
    (fun r =>
      match r with
      | .ok (some _r) => return m!"[✅] {← goal.pp}"
      | .ok none => return m!"[❌] {← goal.pp}"
      | .error e => return m!"[💥️] {← goal.pp}\n{e.toMessageData}") do

  trace[Meta.Tactic.data_synth.input] "{← f.pp}"

  withCache goal (mainFun goal f)

def dataSynthImpl (goal : Goal) : DataSynthM (Option Result) := do
  if let .some f ← goal.getInputFun? then
    mainFunCached goal (← getFunData f)
  else
    mainCached goal

initialize dataSynthRef.set dataSynthImpl

def dataSynthFunImpl (goal : Goal) (f : FunData) : DataSynthM (Option Result) := do
  mainFunCached goal f

initialize dataSynthFunRef.set dataSynthFunImpl

initialize registerTraceClass `Meta.Tactic.data_synth.input
initialize registerTraceClass `Meta.Tactic.data_synth.normalize
initialize registerTraceClass `Meta.Tactic.data_synth.profile

end Cslib.Tactic.DataSynth

end
