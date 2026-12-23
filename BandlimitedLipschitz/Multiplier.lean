/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Sequences
public import AnalysisToolkit.Complex.LogModulus
public import AnalysisToolkit.Complex.LogPotential

/-!
# A function of sine type that vanishes on a sparse sequence

The quoted Lemma 3 of [12] (Ortega-Cerdà and Seip 1998), in the form that Section 4 needs. The
additional zeros are placed at distance at least one from the real line, as in the last part of
Section 4. See `blueprint/M08_Multiplier.md`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ : ℝ} {Λ : Set ℝ}

/-- `S` is entire, vanishes on `Λ` and on the set `Z` of additional zeros, and
`|S(z)| ≃ e^{τ |Im z|}` away from the zeros. The set `Z` is in `1 ≤ |Im z| ≤ 2`, is relatively
dense and has a bounded number of points over each interval. -/
structure IsMultiplier (τ : ℝ) (Λ : Set ℝ) (S : ℂ → ℂ) (Z : Set ℂ) : Prop where
  differentiable : Differentiable ℂ S
  eq_zero : ∀ x ∈ Λ, S x = 0
  eq_zero' : ∀ w ∈ Z, S w = 0
  norm_le : ∃ C : ℝ, ∀ z : ℂ, ‖S z‖ ≤ C * Real.exp (τ * |z.im|)
  le_norm : ∀ κ : ℝ, 0 < κ → ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, (∀ x ∈ Λ, κ ≤ ‖z - x‖) →
    (∀ w ∈ Z, κ ≤ ‖z - w‖) → c * Real.exp (τ * |z.im|) ≤ ‖S z‖
  le_norm_real : ∃ c : ℝ, 0 < c ∧ ∀ x d : ℝ, d ≤ 1 → (∀ y ∈ Λ, d ≤ |x - y|) → c * d ≤ ‖S x‖
  im_mem : ∀ w ∈ Z, 1 ≤ |w.im| ∧ |w.im| ≤ 2
  relDense : ∃ G : ℝ, ∀ x : ℝ, ∃ w ∈ Z, ‖w - x‖ ≤ G
  encard_le : ∃ N : ℕ, ∀ x : ℝ, (Complex.re '' Z ∩ Icc x (x + 1)).encard ≤ N

/-- **Lemma 3 of [12]**, in the form used in Section 4. -/
theorem exists_isMultiplier (hτ : 0 < τ) (hΛ : IsSeparated Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    ∃ (S : ℂ → ℂ) (Z : Set ℂ), IsMultiplier τ Λ S Z := by
  sorry

end BandLip
