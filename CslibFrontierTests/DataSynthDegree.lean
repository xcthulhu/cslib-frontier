/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

import CslibFrontier.Tactic.DataSynth
import CslibFrontier.Tactic.Degree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Exploratory (#8811, milestone 3): `data_synth` synthesizes the degrees `d` and `e` of
`Turing.MultiTapeTM.ComputableInDegree f encIn encOut d e`, compared with the `degree` tactic,
which checks requested degrees, and with `fun_prop` on `ComputableInPolyTime`. -/

namespace CslibFrontierTests.DataSynthDegree

open Turing.MultiTapeTM

/-! ### Registration -/

attribute [data_synth out d e in f] ComputableInDegree

namespace Rules

variable {α β γ : Type*} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
  {encOut : γ ↪ List Bool}

/-- Composition, with the functions named for `data_synth_lambda`. -/
@[data_synth_lambda comp g f hg hf]
theorem comp_rule (g : α → β) (f : β → γ) {d₁ e₁ d₂ e₂ : ℕ}
    (hg : ComputableInDegree g encIn encMid d₁ e₁) (hf : ComputableInDegree f encMid encOut d₂ e₂) :
    ComputableInDegree (fun x => f (g x)) encIn encOut (max d₁ (e₁ * d₂)) (e₁ * e₂) :=
  ComputableInDegree.comp hf hg

/-- Constants. -/
@[data_synth_lambda const]
theorem const_rule (b : β) : ComputableInDegree (fun _ : α => b) encIn encMid 1 0 :=
  ComputableInDegree.const b

attribute [data_synth] ComputableInDegree.id' ComputableInDegree.prod ComputableInDegree.fst
  ComputableInDegree.snd ComputableInDegree.natAdd computableInDegree_mul
  ComputableInDegree.natSucc ComputableInDegree.listAppend

/-- A one-element framed list, from `ComputableInDegree.cons`. -/
@[data_synth]
theorem singleton_rule {α : Type} (enc : α ↪ List Bool) :
    ComputableInDegree (fun a : α => [a]) enc (encList enc) 1 1 :=
  ((ComputableInDegree.cons enc).comp (ComputableInDegree.id'.prod (const_rule [])) :).mono

/-! Binary operations in composed form, `fun x => f x ⋆ g x`, as `fun_prop`'s rules are stated:
one rule application per operation instead of a composition with a pairing, and a proof that
reuses the subterms `f` and `g` of the goal. With them, a chain of eight additions takes about
half the time and proof size. -/

/-- Addition of two computed numbers. -/
@[data_synth]
theorem add_rule {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ} {d₁ e₁ d₂ e₂ : ℕ}
    (hf : ComputableInDegree f encIn encNat d₁ e₁) (hg : ComputableInDegree g encIn encNat d₂ e₂) :
    ComputableInDegree (fun x => f x + g x) encIn encNat
      (max (max d₁ d₂) (max e₁ e₂ * 1)) (max e₁ e₂ * 1) :=
  comp_rule (fun x => (f x, g x)) (fun p => p.1 + p.2) (hf.prod hg) ComputableInDegree.natAdd

/-- Multiplication of two computed numbers. -/
@[data_synth]
theorem mul_rule {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ} {d₁ e₁ d₂ e₂ : ℕ}
    (hf : ComputableInDegree f encIn encNat d₁ e₁) (hg : ComputableInDegree g encIn encNat d₂ e₂) :
    ComputableInDegree (fun x => f x * g x) encIn encNat
      (max (max d₁ d₂) (max e₁ e₂ * 3)) (max e₁ e₂ * 1) :=
  comp_rule (fun x => (f x, g x)) (fun p => p.1 * p.2) (hf.prod hg) computableInDegree_mul

/-- Concatenation of two computed framed lists. -/
@[data_synth]
theorem append_rule {α δ : Type} {encIn : α ↪ List Bool} {enc : δ ↪ List Bool}
    {f g : α → List δ} {d₁ e₁ d₂ e₂ : ℕ}
    (hf : ComputableInDegree f encIn (encList enc) d₁ e₁)
    (hg : ComputableInDegree g encIn (encList enc) d₂ e₂) :
    ComputableInDegree (fun x => f x ++ g x) encIn (encList enc)
      (max (max d₁ d₂) (max e₁ e₂ * 1)) (max e₁ e₂ * 1) :=
  comp_rule (fun x => (f x, g x)) (fun p => p.1 ++ p.2) (hf.prod hg)
    (ComputableInDegree.listAppend enc)

end Rules

/-! ### Showing synthesized data -/

open Lean Elab Command Meta Cslib.Tactic.DataSynth in
/-- `#data_synth P` (or `#data_synth simp P`, which normalizes the synthesized data with `simp`,
or `#data_synth nat P`, which evaluates their numeral arithmetic) elaborates `P` with `_` for its
output arguments, runs `data_synth` and prints the solved statement. -/
elab "#data_synth" simp:(&" simp")? nat:(&" nat")? ppSpace t:term : command =>
    runTermElabM fun _ => do
  let cfg : Cslib.Tactic.DataSynth.Config :=
    { norm_simp := simp.isSome, normNat := nat.isSome }
  let e ← Term.elabTerm t (some (.sort 0))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let some g ← isDataSynthGoal? e | throwError "{e} is not a `data_synth` goal"
  let some r ← runDataSynth g cfg (fun _ => return none) | throwError "`data_synth` failed"
  logInfo m!"{r.getSolvedGoal}"

/-! ### Examples

Each example is an existing composition shape. Heartbeat measurements are in the #8811
exploration report, not in this test. `#data_synth` shows the synthesized degrees, as built by
the rules or, with `simp`, normalized. -/

-- E1. A primitive: binary addition (library: `ComputableInPolyTime.binary_add`).
/-- info: ComputableInDegree (fun p => p.1 + p.2) (encPair encNat encNat) encNat 1 1 -/
#guard_msgs in
#data_synth ComputableInDegree (fun p : ℕ × ℕ => p.1 + p.2) (encPair encNat encNat) encNat _ _

-- E2. Pairing a sum with a projection.
/--
info: ComputableInDegree (fun p => (p.1 + p.2, p.1)) (encPair encNat encNat) (encPair encNat encNat)
  (max 1 1) (max 1 1)
-/
#guard_msgs (whitespace := lax) in
#data_synth ComputableInDegree (fun p : ℕ × ℕ => (p.1 + p.2, p.1)) (encPair encNat encNat)
  (encPair encNat encNat) _ _

-- E3. Nested addition, `(p.1 + p.2) + p.1`.
/-- info: ComputableInDegree (fun p => p.1 + p.2 + p.1) (encPair encNat encNat) encNat 1 1 -/
#guard_msgs in
#data_synth simp ComputableInDegree (fun p : ℕ × ℕ => p.1 + p.2 + p.1) (encPair encNat encNat)
  encNat _ _

-- E4. A product plus a projection.
/-- info: ComputableInDegree (fun p => p.1 * p.2 + p.1) (encPair encNat encNat) encNat 3 1 -/
#guard_msgs in
#data_synth simp ComputableInDegree (fun p : ℕ × ℕ => p.1 * p.2 + p.1) (encPair encNat encNat)
  encNat _ _

-- E6. `CslibFrontier/Computability/Circuit/Boolean/Layered/PolyTime.lean`, line 68, by `fun_prop`.
/-- info: ComputableInDegree (fun p => ((true, true), p)) (encPair encNat encNat)
  (encPair (encPair encBool encBool) (encPair encNat encNat)) 1 1 -/
#guard_msgs in
#data_synth simp ComputableInDegree (fun p : ℕ × ℕ => ((true, true), p)) (encPair encNat encNat)
  (encPair (encPair encBool encBool) (encPair encNat encNat)) _ _

-- E5. `stepState` of `CslibFrontierTests/DegreeTactic.lean`, proved there by `degree` at `2 1`.
/-- info: ComputableInDegree (fun p => (p.1 + 1, p.2 ++ [p.1])) (encPair encNat (encList encNat))
  (encPair encNat (encList encNat)) 1 1 -/
#guard_msgs in
#data_synth simp ComputableInDegree (fun p : ℕ × List ℕ => (p.1 + 1, p.2 ++ [p.1]))
  (encPair encNat (encList encNat)) (encPair encNat (encList encNat)) _ _

/-! ### Comparison: the same facts by `data_synth`, `degree` and `fun_prop` -/

theorem e3_dataSynth : ComputableInDegree (fun p : ℕ × ℕ => p.1 + p.2 + p.1)
    (encPair encNat encNat) encNat 1 1 := by
  data_synth

-- `degree` does not prove E3, at `1 1` or at `2 1`, even with `computableInDegree_add` in context:
-- `fun_prop` finds no decomposition of `p.1 + p.2 + p.1` through its degree rules.

theorem e3_funProp : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2 + p.1)
    (encPair encNat encNat) encNat := by
  fun_prop

theorem e4_dataSynth : ComputableInDegree (fun p : ℕ × ℕ => p.1 * p.2 + p.1)
    (encPair encNat encNat) encNat 3 1 := by
  data_synth

theorem e4_degree : ComputableInDegree (fun p : ℕ × ℕ => p.1 * p.2 + p.1)
    (encPair encNat encNat) encNat 3 1 := by
  have := computableInDegree_add
  have := computableInDegree_mul
  degree

theorem e4_funProp : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2 + p.1)
    (encPair encNat encNat) encNat := by
  fun_prop

theorem e5_dataSynth : ComputableInDegree (fun p : ℕ × List ℕ => (p.1 + 1, p.2 ++ [p.1]))
    (encPair encNat (encList encNat)) (encPair encNat (encList encNat)) 1 1 := by
  data_synth

theorem e5_degree : ComputableInDegree (fun p : ℕ × List ℕ => (p.1 + 1, p.2 ++ [p.1]))
    (encPair encNat (encList encNat)) (encPair encNat (encList encNat)) 2 1 := by
  degree

-- `data_synth` also certifies polynomial time, through a degree it chooses.
theorem e4_polyTime_dataSynth : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2 + p.1)
    (encPair encNat encNat) encNat :=
  ComputableInDegree.computableInPolyTime (d := _) (e := _) (by data_synth)

theorem e6_funProp : ComputableInPolyTime (fun p : ℕ × ℕ => ((true, true), p))
    (encPair encNat encNat) (encPair (encPair encBool encBool) (encPair encNat encNat)) := by
  fun_prop

theorem e6_polyTime_dataSynth : ComputableInPolyTime (fun p : ℕ × ℕ => ((true, true), p))
    (encPair encNat encNat) (encPair (encPair encBool encBool) (encPair encNat encNat)) :=
  ComputableInDegree.computableInPolyTime (d := _) (e := _) (by data_synth)

theorem e5_polyTime_dataSynth :
    ComputableInPolyTime (fun p : ℕ × List ℕ => (p.1 + 1, p.2 ++ [p.1]))
      (encPair encNat (encList encNat)) (encPair encNat (encList encNat)) :=
  ComputableInDegree.computableInPolyTime (d := _) (e := _) (by data_synth)

theorem e5_funProp :
    ComputableInPolyTime (fun p : ℕ × List ℕ => (p.1 + 1, p.2 ++ [p.1]))
      (encPair encNat (encList encNat)) (encPair encNat (encList encNat)) := by
  fun_prop

/-! ### Larger compositions

Repeated subterms reuse cached results, and compositions solve the inner function first, which
fixes the intermediate encoding: before that, `p.1.2.1` and `(p.1.1, p.2)` failed with an
unassignable encoding. `normNat` evaluates the numeral degrees as they are built. -/

/--
info: ComputableInDegree (fun p => p.1 + p.2 + p.1 + p.2 + p.1 + p.2 + p.1)
  (encPair encNat encNat) encNat 1 1
-/
#guard_msgs (whitespace := lax) in
#data_synth nat ComputableInDegree (fun p : ℕ × ℕ => p.1 + p.2 + p.1 + p.2 + p.1 + p.2 + p.1)
  (encPair encNat encNat) encNat _ _

-- Shapes of `fun_prop` sites in `TensorNetwork/ChildCursor.lean` and `Orthogonal/Subdivision.lean`.
theorem proj3_dataSynth : ComputableInDegree (fun p : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => p.1.2.1)
    (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat) encNat 1 1 := by
  data_synth (normNat := true)

theorem projPair_dataSynth : ComputableInDegree (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => (p.1.1, p.2))
    (encPair (encPair encNat (encList encNat)) (encPair encNat encNat))
    (encPair encNat (encPair encNat encNat)) 1 1 := by
  data_synth (normNat := true)

/-! ### Projections of a curried input

The input `p : X₀ × X₁ × … × Xₙ` is curried into `x₀, …, xₙ`, so `p.2.2` arrives as a bound
variable; it is solved as a projection after `Prod.snd`. Shapes of `fun_prop` sites in
`TensorNetwork/DirectContraction.lean` (line 340) and `TensorNetwork/FastContractionPolyTime.lean`
(lines 697 and 733). -/

/--
info: ComputableInDegree (fun p => ((p.1, p.2.2), 0)) (encPair encNat (encPair encNat encNat))
  (encPair (encPair encNat encNat) encNat) 1 1
-/
#guard_msgs (whitespace := lax) in
#data_synth nat ComputableInDegree (fun p : ℕ × ℕ × ℕ => ((p.1, p.2.2), (0 : ℕ)))
  (encPair encNat (encPair encNat encNat)) (encPair (encPair encNat encNat) encNat) _ _

/--
info: ComputableInDegree (fun p => p.2.2.2)
  (encPair encNat (encPair encNat (encPair encNat encNat))) encNat 1 1
-/
#guard_msgs (whitespace := lax) in
#data_synth nat ComputableInDegree (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2)
  (encPair encNat (encPair encNat (encPair encNat encNat))) encNat _ _

/--
info: ComputableInDegree (fun r => r.1.1.2.2)
  (encPair (encPair (encPair encNat (encPair encNat encNat)) encNat) encNat) encNat 1 1
-/
#guard_msgs (whitespace := lax) in
#data_synth nat ComputableInDegree (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => r.1.1.2.2)
  (encPair (encPair (encPair encNat (encPair encNat encNat)) encNat) encNat) encNat _ _

/--
info: ComputableInDegree (fun p => p.2.2.2 + 1)
  (encPair encNat (encPair encNat (encPair encNat encNat))) encNat 1 1
-/
#guard_msgs (whitespace := lax) in
#data_synth nat ComputableInDegree (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 + 1)
  (encPair encNat (encPair encNat (encPair encNat encNat))) encNat _ _

/-! ### Symbolic degrees from hypotheses (library: `ComputableInPolyTime.binary_add'`) -/

section Symbolic

variable {α : Type} (input : α ↪ List Bool) (left right : α → ℕ) (d₁ e₁ d₂ e₂ : ℕ)
  (hleft : ComputableInDegree left input encNat d₁ e₁)
  (hright : ComputableInDegree right input encNat d₂ e₂)

/--
info: ComputableInDegree (fun a => left a + right a) input encNat
  (max (max d₁ d₂) (max e₁ e₂ * 1)) (max e₁ e₂ * 1)
-/
#guard_msgs (whitespace := lax) in
include hleft hright in
#data_synth ComputableInDegree (fun a => left a + right a) input encNat _ _

end Symbolic

end CslibFrontierTests.DataSynthDegree
