/-
Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomáš Skřivan
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/FunProp/Elab.lean`)

public import CslibFrontier.Tactic.DataSynth.Main
public meta import CslibFrontier.Tactic.DataSynth.Main
public meta import Lean.Elab.Tactic.Conv
public meta import Lean.Elab.Tactic.Config
public meta import Mathlib.Tactic.FunProp.Decl

/-!
# The `data_synth` tactic and the `data_synth` attribute

* `data_synth` closes a goal `P a₁ … aₙ` whose output arguments are metavariables, assigning them.
  As a `conv` tactic, it rewrites such a goal to the one with synthesized outputs.
* `@[data_synth out x₁ … xₙ in f]` on a `Prop`-valued function registers it as a `data_synth`
  declaration with outputs `x₁ … xₙ` and optional input function `f`; on a theorem it registers a
  general `data_synth` theorem.
* `@[data_synth_lambda kind a₁ … aₖ]` registers a lambda theorem of the given kind, naming the
  arguments its `LambdaTheoremData` refers to; for example `@[data_synth_lambda comp g f hg hf]`.

Ported from `SciLean.Tactic.DataSynth.Elab` and `SciLean.Tactic.DataSynth.Attr` of
SciLean (https://github.com/lecopivo/SciLean, Apache-2.0) at commit
`95f8119a2884e9c41f82136523bd5568ea7075c5`. Changes: the namespace is `Cslib.Tactic.DataSynth`;
the tactic's `=> conv` post-processing option, which needs SciLean's `rewrite_by` machinery, is
dropped; the elaborators are no longer `unsafe`; the attribute `data_synth_lambda` replaces the
`#eval Tactic.DataSynth.addLambdaTheorem …` commands SciLean uses to register lambda theorems.
-/

public meta section

namespace Cslib.Tactic.DataSynth

open Lean Meta Elab Tactic

declare_config_elab elabDataSynthConfig Config

/-- Run `data_synth` on the goal `g` with the given configuration and discharger. -/
def runDataSynth (g : Goal) (cfg : Config) (disch : Expr → MetaM (Option Expr)) :
    MetaM (Option Result) := do
  let ctx : DataSynth.Context := { config := cfg, discharge := fun e => do disch e }
  let methods := (← Simp.mkDefaultMethods).toMethodsRef
  let simpCtx ← Simp.mkContext (config := cfg.toConfig) (simpTheorems := #[← getSimpTheorems])
  let simpStateRef ← IO.mkRef {}
  DataSynthM.runWith (do (← dataSynth g).mapM (·.normalize (final := true)))
    ctx methods simpCtx simpStateRef

/-- The discharger given by `(disch := tac)`, if any. -/
def elabDischarger (disch? : Option (TSyntax ``Parser.Tactic.discharger))
    : Expr → MetaM (Option Expr) :=
  match disch? with
  | none => fun _ => return none
  | some stx => Mathlib.Meta.FunProp.tacticToDischarge ⟨stx.raw[3]⟩

open Parser.Tactic in
/-- `data_synth` as a conv tactic fills in the output arguments of a `data_synth` goal. -/
syntax (name := data_synth_conv) "data_synth" optConfig (discharger)? : conv

@[tactic data_synth_conv] def dataSynthConv : Tactic
  | `(conv| data_synth $cfg:optConfig $[$disch?]?) => do
    let e ← Conv.getLhs
    let cfg ← elabDataSynthConfig cfg
    let some g ← isDataSynthGoal? e | throwError "{e} is not `data_synth` goal"
    match ← runDataSynth g cfg (elabDischarger disch?) with
    | some r =>
      let e' := r.getSolvedGoal
      if ← isDefEq e e' then Conv.changeLhs e' else throwError "failed to assign data {e'}"
    | none => throwError "`data_synth` failed"
  | _ => throwUnsupportedSyntax

open Parser.Tactic in
/-- `data_synth` closes a goal `P a₁ … aₙ` of a registered `data_synth` declaration `P`, assigning
its output arguments, by applying registered `data_synth` theorems recursively. -/
syntax (name := data_synth_tac) "data_synth" optConfig (discharger)? : tactic

@[tactic data_synth_tac] def dataSynthTactic : Tactic
  | `(tactic| data_synth $cfg:optConfig $[$disch?]?) => do
    let m ← getMainGoal
    m.withContext do
    let e ← m.getType
    let cfg ← elabDataSynthConfig cfg
    let some g ← isDataSynthGoal? e | throwError "{e} is not `data_synth` goal"
    match ← runDataSynth g cfg (elabDischarger disch?) with
    | some r =>
      let e' := r.getSolvedGoal
      if ← isDefEq e e' then
        m.assign r.proof
        setGoals []
      else
        throwError "failed to assign data {e'}"
    | none => throwError "`data_synth` failed"
  | _ => throwUnsupportedSyntax

namespace Attr

/-- Output arguments of a `data_synth` declaration. -/
syntax outParams := "out" ident*
/-- Input function argument of a `data_synth` declaration. -/
syntax inParam := "in" ident*

/-- `@[data_synth out x₁ … xₙ in f]` registers a `data_synth` declaration; `@[data_synth]` on a
theorem registers a general `data_synth` theorem. -/
syntax (name := data_synth) "data_synth" (ppSpace prio)? (outParams)? (inParam)? : attr

initialize registerBuiltinAttribute {
  name := `data_synth
  descr := "data synthesis"
  applicationTime := .afterCompilation
  add := fun declName stx attrKind =>
    discard <| MetaM.run do
    let info ← getConstInfo declName
    forallTelescope info.type fun _ b => do
      if b.isSort then
        match stx with
        | `(attr| data_synth out $outArgs* $[in $inArg]?) =>
          let outArgs := outArgs.map (fun arg => arg.getId)
          let inArg := inArg.map (fun x => x.getId)
          addDataSynthDecl declName outArgs inArg
        | _ => throwError "when declaring new `data_synth` the expected attribute syntax is: \
            \n  @[data_synth out x₁ ... xₙ] \
            \nwhere `xᵢ` are names of output arguments"
      else
        addTheorem declName attrKind (← getAttrParamOptPrio stx[1])
  erase := fun _ => throwError "can't remove `data_synth` attribute (not implemented yet)"
}

/-- `@[data_synth_lambda kind a₁ … aₖ]` registers a lambda theorem: `const`, `comp g f hg hf`,
`letE g f hg hf`, `letSkip g f hf`, `pi f hf` or `proj f g p₁ p₂ q hg`, naming the arguments of
the theorem in that role. -/
syntax (name := data_synth_lambda) "data_synth_lambda" ident ident* : attr

initialize registerBuiltinAttribute {
  name := `data_synth_lambda
  descr := "data synthesis lambda theorem"
  applicationTime := .afterCompilation
  add := fun declName stx attrKind =>
    discard <| MetaM.run do
    let `(attr| data_synth_lambda $kind $args*) := stx | throwUnsupportedSyntax
    let ids ← args.mapM fun a => getConstArgId declName a.getId
    let info ← getConstInfo declName
    let dataSynthName ← forallTelescope info.type fun _ b => do
      let some decl ← isDataSynth? b | throwError "not a `data_synth` statement{indentExpr b}"
      return decl.name
    let data : LambdaTheoremData ← match kind.getId, ids with
      | `const, #[] => pure .const
      | `comp, #[g, f, hg, hf] => pure (.comp g f hg hf)
      | `letE, #[g, f, hg, hf] => pure (.letE g f hg hf)
      | `letSkip, #[g, f, hf] => pure (.letSkip g f hf)
      | `pi, #[f, hf] => pure (.pi f hf)
      | `proj, #[f, g, p₁, p₂, q, hg] => pure (.proj f g p₁ p₂ q hg)
      | k, _ => throwError "invalid lambda theorem kind or arity: {k}"
    addLambdaTheorem { dataSynthName, thmName := declName, data } attrKind
  erase := fun _ => throwError "can't remove `data_synth_lambda` attribute (not implemented yet)"
}

end Attr

end Cslib.Tactic.DataSynth

end
