/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Carleson.Poisson
public import OrtegaCerdaSeip.Carleson.Sequences

/-!
# M06 (Products) — Carleson tools for Blaschke products

Auxiliary results for `Products/BlaschkeCarleson.lean` (blueprint `M06_Products.md`, §1.8),
built on M03 (`Carleson/*`):

* `lintegral_diracSum`: `∫ g d(Σ_λ c(λ) δ_λ) = Σ_λ c(λ) g(λ)`;
* `tsum_abs_im_mul_poisson_le`: the full-scale Poisson bound (M03
  `IsCarlesonWith.lintegral_poisson_le_two`) for `ν = Σ_λ |Im λ| δ_λ`, written as a sum;
* `summable_one_add_abs_im_div`: for separated two-sided Carleson `Λ`,
  `Σ_λ (1 + |Im λ|)/(|λ|² + 1) < ∞` (M03 `isCarlesonLarge_diracSum` and the Poisson bound at `i`),
  and the consequence `summable_of_norm_le_of_one_le_norm`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-- Integration against `Σ_{λ ∈ Λ} c(λ) δ_λ`. -/
theorem lintegral_diracSum (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂(diracSum Λ c) = ∑' w : Λ, c w * g w := by
  rw [diracSum, lintegral_sum_measure]
  congr 1
  funext w
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The Poisson bound for a sequence: if `Σ_{λ ∈ Λ ∩ D(x,r)} |Im λ| ≤ C r` for all discs centred
on `ℝ`, then `Σ_λ |Im λ| · t/(|λ − s|² + t²) ≤ 2C` for `s ∈ ℝ`, `t > 0`. -/
theorem tsum_abs_im_mul_poisson_le {Λ : Set ℂ} {C : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r)
    (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ∑' w : Λ, ENNReal.ofReal |(w : ℂ).im| * ENNReal.ofReal (t / (‖(w : ℂ) - s‖ ^ 2 + t ^ 2)) ≤
      2 * C := by
  have hν : IsCarlesonWith (diracSum Λ fun w ↦ ENNReal.ofReal |w.im|) C := by
    intro x r hr
    rw [diracSum_apply _ _ measurableSet_ball]
    exact hC x r hr
  have := hν.lintegral_poisson_le_two s ht
  rwa [lintegral_diracSum] at this

/-- For a separated two-sided Carleson sequence, `Σ_λ (1 + |Im λ|)/(|λ|² + 1) < ∞`. -/
theorem summable_one_add_abs_im_div {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    Summable fun w : Λ ↦ (1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1) := by
  obtain ⟨K, hK⟩ := isCarlesonLarge_diracSum hsep hC
  have hν := hK Λ subset_rfl (fun w ↦ ENNReal.ofReal (1 + |w.im|)) fun w _ ↦ le_rfl
  have h := hν.lintegral_poisson_le 0 le_rfl
  rw [lintegral_diracSum] at h
  have hfin : ∑' w : Λ, ENNReal.ofReal ((1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := 3 * (K : ℝ≥0∞))
      (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top).ne (le_trans (le_of_eq ?_) h)
    refine tsum_congr fun w ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [ofReal_zero, sub_zero, one_pow]
    ring
  exact (ENNReal.summable_toReal hfin).congr fun w ↦ ENNReal.toReal_ofReal (by positivity)

/-- `a/r² ≤ 2a/(r² + 1)` for `a ≥ 0`, `r ≥ 1`. -/
theorem div_sq_le_two_mul_div {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) :
    a / r ^ 2 ≤ 2 * (a / (r ^ 2 + 1)) := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A separated set has finitely many points in every disc. -/
theorem IsSeparated.finite_inter_ball {Λ : Set ℂ} (hsep : IsSeparated Λ) (z : ℂ) (r : ℝ) :
    (Λ ∩ ball z r).Finite := by
  obtain ⟨δ, hδ, hΛ⟩ := hsep.exists_pos_le_norm_sub
  have h := encard_inter_ball_le hδ hΛ z r
  have h1 : ((Λ ∩ ball z r).encard : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have h2 : (Λ ∩ ball z r).encard ≠ ⊤ := by
    intro e
    rw [e] at h1
    exact h1 (by simp)
  exact Set.encard_ne_top_iff.1 h2

/-- Summability test for separated two-sided Carleson sequences: a function bounded by
`2(1 + |Im λ|)/(|λ|² + 1)` for `|λ| ≥ 1` is summable. -/
theorem summable_of_norm_le_of_one_le_norm {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {f : Λ → ℝ}
    (hf : ∀ w : Λ, 1 ≤ ‖(w : ℂ)‖ →
      ‖f w‖ ≤ 2 * ((1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1))) :
    Summable f := by
  refine ((summable_one_add_abs_im_div hsep hC).mul_left 2).of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine ((hsep.finite_inter_ball 0 1).preimage Subtype.val_injective.injOn).subset ?_
  intro w hw
  simp only [mem_ofPred_eq, not_le] at hw
  refine ⟨w.property, ?_⟩
  rw [mem_ball, dist_zero_right]
  by_contra h
  exact hw.not_ge (hf w (not_lt.1 h))

end OCS
