/-
Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomáš Skřivan
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/FunProp.lean`)

public import CslibFrontier.Tactic.DataSynth.Elab

/-!
# `data_synth`

Synthesis of data together with a relational certificate, ported from SciLean
(https://github.com/lecopivo/SciLean, Apache-2.0) at commit
`95f8119a2884e9c41f82136523bd5568ea7075c5`. See `CslibFrontier.Tactic.DataSynth.Elab` for the
tactic and attributes and `CslibFrontier.Tactic.DataSynth.Main` for the search.

Work in progress for #8811: only `SciLean/Tactic/DataSynth` and the helpers it needs are ported;
`fun_trans`, `gtrans`, `lsimp` and the derivative rules are not.
-/
