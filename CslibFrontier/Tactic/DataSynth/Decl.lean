/-
Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomáš Skřivan
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/FunProp/Decl.lean`)

public import CslibFrontier.Init
public meta import Lean.Meta.Basic

/-!
# `data_synth` declarations

A `data_synth` declaration is a `Prop`-valued function `P a₁ … aₙ` together with the indices of its
*output* arguments, the data that `data_synth` synthesizes, and optionally of an *input* function
argument whose structure drives the search.

Ported from `SciLean.Tactic.DataSynth.Decl` of SciLean (https://github.com/lecopivo/SciLean,
Apache-2.0) at commit `95f8119a2884e9c41f82136523bd5568ea7075c5`, with the namespace changed to
`Cslib.Tactic.DataSynth`.
-/

public meta section

open Lean Meta

namespace Cslib.Tactic.DataSynth

/-- A registered `data_synth` declaration. -/
structure DataSynthDecl where
  /-- Name of the `Prop`-valued function. -/
  name : Name
  /-- Its number of arguments. -/
  nargs : Nat
  /-- Indices of the arguments that are synthesized. -/
  outputArgs : Array Nat
  /-- Index of the function argument that drives the search, if any. -/
  inputArg : Option Nat
  deriving Hashable, Inhabited, BEq

/-- Registered `data_synth` declarations. -/
structure DataSynthDecls where
  /-- Declarations by name. -/
  decls : NameMap DataSynthDecl := {}
  deriving Inhabited

/-- Extension type storing registered data-synthesis declarations. -/
abbrev DataSynthDeclsExt := SimpleScopedEnvExtension DataSynthDecl DataSynthDecls

/-- Extension storing registered data-synthesis declarations. -/
initialize dataSynthDeclsExt : DataSynthDeclsExt ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := {}
    addEntry := fun d e => { d with decls := d.decls.insert e.name e }
  }

/-- Register `declName` as a `data_synth` declaration with the given output and input arguments. -/
def addDataSynthDecl (declName : Name) (outArgs : Array Name) (inArg? : Option Name) :
    MetaM Unit := do
  let info ← getConstInfo declName
  let (xs, _, _) ← forallMetaTelescope info.type
  let argNames ← forallTelescope info.type fun xs _ => xs.mapM (fun x => x.fvarId!.getUserName)
  let outputArgs : Array Nat ← outArgs.mapM fun arg => do
    let some i := argNames.findIdx? (arg == ·) | throwError "argument {arg} not found"
    pure i
  let inArg? : Option Nat ← inArg?.mapM fun arg => do
    let some i := argNames.findIdx? (arg == ·) | throwError "argument {arg} not found"
    unless (← inferType xs[i]!).isForall do
      throwError "input argument {arg} is expected to be function type"
    pure i
  if outputArgs.size = 0 then
    throwError "expected at least one output argument"
  let decl : DataSynthDecl :=
    { name := declName, nargs := xs.size, outputArgs := outputArgs, inputArg := inArg? }
  modifyEnv (dataSynthDeclsExt.addEntry · decl)

/-- The `data_synth` declaration of which `e` is a full application, if any. -/
def isDataSynth? (e : Expr) : MetaM (Option DataSynthDecl) := do
  let e ← whnfR e
  let ext := dataSynthDeclsExt.getState (← getEnv)
  let some (fnName, _) := e.getAppFn'.const? | return none
  let some decl := ext.decls.find? fnName | return none
  if e.getAppNumArgs' = decl.nargs then return decl else return none

end Cslib.Tactic.DataSynth

end
