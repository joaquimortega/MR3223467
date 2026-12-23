/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic
public import BandlimitedLipschitz.Sequences
public import OrtegaCerdaSeip.Bernstein.NormalFamily
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Functions of sine type

The bounds of a sine-type function in the whole plane and the distribution of its zeros. The paper
uses them in Section 5 without proof. See `blueprint/M11_SineType.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {S : ℂ → ℂ}

theorem IsSineType.exists_norm_le (hS : IsSineType S) :
    ∃ C : ℝ, ∀ z : ℂ, ‖S z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  sorry

/-- (29): `|S(z)| ≳ e^{π |Im z|}` at a positive distance from the zeros. -/
theorem IsSineType.exists_le_norm (hS : IsSineType S) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, (∀ w, S w = 0 → κ ≤ ‖z - w‖) →
      c * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖ := by
  sorry

/-- The zeros are relatively dense: every disc of a fixed radius centred on `ℝ` has one. -/
theorem IsSineType.exists_zero_near (hS : IsSineType S) :
    ∃ G : ℝ, 0 < G ∧ ∀ x : ℝ, ∃ w, S w = 0 ∧ ‖w - x‖ ≤ G := by
  sorry

/-- For real zeros `l n`, the gaps `l (n + 1) - l n` are bounded. -/
theorem IsSineType.exists_gap_le (hS : IsSineType S) {l : ℤ → ℝ} (hl : StrictMono l)
    (hz : ∀ z : ℂ, S z = 0 ↔ ∃ n : ℤ, z = l n) :
    ∃ δ G : ℝ, 0 < δ ∧ ∀ n : ℤ, δ ≤ l (n + 1) - l n ∧ l (n + 1) - l n ≤ G := by
  sorry

/-- The main example: `sin (π z)` is a sine-type function. -/
theorem isSineType_sin : IsSineType fun z ↦ Complex.sin (Real.pi * z) := by
  sorry

end BandLip
