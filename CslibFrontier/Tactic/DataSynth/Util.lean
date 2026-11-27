/-
Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomáš Skřivan
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/FunProp/ToBatteries.lean`)

public import CslibFrontier.Init
public meta import Mathlib.Tactic.FunProp.ToBatteries
public import Mathlib.Tactic.FunProp.ToBatteries

/-!
# Metaprogramming helpers for `data_synth`

The few helpers from SciLean's `SciLean.Lean.Meta.Basic` and `SciLean.Lean.Meta.Uncurry`
that `data_synth` uses: argument lookup by name, eta expansion, currying and uncurrying of functions
on right-nested products.

Ported from SciLean (https://github.com/lecopivo/SciLean, Apache-2.0) at commit
`95f8119a2884e9c41f82136523bd5568ea7075c5`. The SciLean files carry no copyright header; the
author is taken from the repository history. Changes: helpers moved into
`Cslib.Tactic.DataSynth`; products are built and split with `Mathlib.Meta.FunProp.mkProdElem` and
`Mathlib.Meta.FunProp.mkProdSplitElem`; projections of `Prod.mk` are reduced by a local
transformation in place of SciLean's `reduceProjOfCtor`.
-/

public meta section

namespace Cslib.Tactic.DataSynth

open Lean Meta
open Mathlib.Meta.FunProp (mkProdElem mkProdSplitElem)

/-- The binder names of the leading `∀`s of the type of the constant `constName`. -/
def getConstArgNames (constName : Name) : MetaM (Array Name) := do
  let info ← getConstInfo constName
  return go info.type #[]
where
  /-- Collect the names of the leading binders of `e`. -/
  go (e : Expr) (names : Array Name) : Array Name :=
    match e with
    | .forallE name _ body _ => go body (names.push name)
    | _ => names

/-- The index of the argument named `argName` of the constant `thmName`. -/
def getConstArgId (thmName argName : Name) : MetaM Nat := do
  let info ← getConstInfo thmName
  forallTelescope info.type fun xs _ => do
    if let some id ← xs.findIdxM? (fun x => do return (← x.fvarId!.getUserName) == argName) then
      return id
    else
      throwError "argId: {argName} is not an argument of {thmName}"

/-- Eta expand `e` once unless it is already a lambda. -/
def ensureEtaExpanded (e : Expr) : MetaM Expr := do
  if e.isLambda then
    return e
  else
    let .forallE n t _ _ ← inferType e | throwError "function expected"
    return .lam n t (e.app (.bvar 0)) default

/-- Introduce local declarations without dependencies between their types. -/
def withLocalDecls' {α : Type} [Inhabited α] (names : Array Name) (bi : BinderInfo)
    (types : Array Expr) (k : Array Expr → MetaM α) : MetaM α :=
  withLocalDecls (types.mapIdx fun i type => (names[i]!, bi, fun _ => pure type)) k

/-- Reduce `Prod.fst`, `Prod.snd` and `Prod` projections of an explicit `Prod.mk`. -/
def reduceProdProjOfMk (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    match e with
    | mkApp3 (.const ``Prod.fst _) _ _ (mkApp4 (.const ``Prod.mk _) _ _ x _) => return .visit x
    | mkApp3 (.const ``Prod.snd _) _ _ (mkApp4 (.const ``Prod.mk _) _ _ _ y) => return .visit y
    | .proj ``Prod 0 (mkApp4 (.const ``Prod.mk _) _ _ x _) => return .visit x
    | .proj ``Prod 1 (mkApp4 (.const ``Prod.mk _) _ _ _ y) => return .visit y
    | _ => return .done e)

/-- For `f : X₁ × ⋯ × Xₙ → Y`, return `fun x₁ ⋯ xₙ => f (x₁, …, xₙ)`, reducing the projections
of the tuple in the body. -/
def mkCurryFun (n : Nat) (f : Expr) : MetaM Expr := do
  if n ≤ 1 then
    return f
  else
    let .forallE xName xType _ _ := (← inferType f)
      | throwError "can't curry `{← ppExpr f}` not a function"
    withLocalDecl xName .default xType fun x => do
      let xs ← mkProdSplitElem x n
      let xNames := xs.mapIdx fun i _ => xName.appendAfter (toString i)
      let xTypes ← xs.mapM inferType
      withLocalDecls' xNames .default xTypes fun xVars => do
        let x' ← mkProdElem xVars
        let b ← reduceProdProjOfMk (f.app x').headBeta
        mkLambdaFVars xVars b

/-- Returns `#[x.1, x.2.1, x.2.2.1, ..., x.2....2]` with `n` elements, as `Prod` projections. -/
def mkProdSplitElem' (x : Expr) (n : Nat) : Array Expr :=
  if n = 0 then #[] else go n x #[]
where
  /-- Split off the remaining `n` components of `x`. -/
  go (n : Nat) (x : Expr) (xs : Array Expr) : Array Expr :=
    match n with
    | 0 => xs
    | 1 => xs.push x
    | n + 1 => go n (x.proj ``Prod 1) (xs.push (x.proj ``Prod 0))

/-- Takes expression `b` with free vars `xs = #[x₁, ..., xₙ]` and returns lambda function in one
argument of the form `fun x => b[x.1, x.2.1, …, x.2…2 / x₁, …, xₙ]`, or with the components
bound by `let` when `withLet` is set. -/
def mkUncurryLambdaFVars (xs : Array Expr) (b : Expr) (withLet := true) : MetaM Expr := do
  if xs.size = 1 then return ← mkLambdaFVars xs b
  let x ← mkProdElem xs
  let X ← inferType x
  let xnames ← xs.mapM (fun x => x.fvarId!.getUserName)
  withLocalDeclD `x X fun xvar => do
    let xvals := mkProdSplitElem' xvar xs.size
    if withLet then
      go xnames xvals #[] fun xvars => do
        let b := b.replaceFVars xs xvars
        mkLambdaFVars (#[xvar] ++ xvars) b
    else
      let b := b.replaceFVars xs xvals
      mkLambdaFVars #[xvar] b
where
  /-- Introduce the components as `let` variables. -/
  go (names : Array Name) (vals acc : Array Expr) (k : Array Expr → MetaM Expr) : MetaM Expr := do
    let i := acc.size
    if h : i < vals.size then
      let val := vals[i]
      withLetDecl names[i]! (← inferType val) val fun x => go names vals (acc.push x) k
    else
      k acc
  termination_by vals.size - acc.size

end Cslib.Tactic.DataSynth

end
