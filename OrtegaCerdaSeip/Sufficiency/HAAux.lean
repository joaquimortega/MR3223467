/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Sufficiency.Potentials
public import OrtegaCerdaSeip.Lemma3.Main

/-!
# M13 (Sufficiency) — elementary helpers for `H_Λ`

See `blueprint/M13_HA.md`, §4.

* `sum_range_mul_div_sq_add_sq_le`: `Σ_{n=1}^{N} c s/(c²n² + s²) ≤ π/2` (telescoping `arctan`,
  mean value theorem).  It replaces the comparison `Σ_{n ≥ 1} f(n) ≤ ∫_0^∞ f` for
  `f(x) = c s/(c²x² + s²)` (Lemma 1.2: Poisson kernel at lattice points; Lemma 1.9: the far
  terms).
* `summable_and_tsum_le_of_ennreal`: a bound on `Σ' ofReal (f i)` in `ℝ≥0∞` gives summability
  and the same bound for the real `tsum`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-- One step of the telescoping: `c s/(c²(n+1)² + s²) ≤ arctan(c(n+1)/s) − arctan(cn/s)`. -/
theorem mul_div_sq_add_sq_le_arctan_sub {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (n : ℝ)
    (hn : 0 ≤ n) :
    c * s / (c ^ 2 * (n + 1) ^ 2 + s ^ 2) ≤
      Real.arctan (c * (n + 1) / s) - Real.arctan (c * n / s) := by
  have hab : c * n / s < c * (n + 1) / s := by
    apply div_lt_div_of_pos_right _ hs; nlinarith
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope Real.arctan hab
    Real.continuous_arctan.continuousOn
    (Real.differentiable_arctan.differentiableOn)
  rw [Real.deriv_arctan] at hd
  have hba : c * (n + 1) / s - c * n / s = c / s := by field_simp; ring
  rw [hba] at hd
  have hξ0 : 0 ≤ ξ := le_trans (by positivity) hξ.1.le
  have hξb : ξ ≤ c * (n + 1) / s := hξ.2.le
  have key : Real.arctan (c * (n + 1) / s) - Real.arctan (c * n / s) = c / s / (1 + ξ ^ 2) := by
    have : c / s ≠ 0 := by positivity
    field_simp at hd ⊢
    linarith
  rw [key]
  have h1 : ξ ^ 2 ≤ (c * (n + 1) / s) ^ 2 := pow_le_pow_left₀ hξ0 hξb 2
  have h2 : c * s / (c ^ 2 * (n + 1) ^ 2 + s ^ 2) = c / s / (1 + (c * (n + 1) / s) ^ 2) := by
    field_simp
    ring
  rw [h2]
  gcongr

/-- **The `arctan` bound**: `Σ_{n=0}^{N-1} c s/(c²(n+1)² + s²) ≤ π/2`. -/
theorem sum_range_mul_div_sq_add_sq_le {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (N : ℕ) :
    ∑ n ∈ Finset.range N, c * s / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + s ^ 2) ≤ Real.pi / 2 := by
  calc ∑ n ∈ Finset.range N, c * s / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + s ^ 2)
      ≤ ∑ n ∈ Finset.range N,
          (Real.arctan (c * ((n + 1 : ℕ) : ℝ) / s) - Real.arctan (c * (n : ℝ) / s)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        push_cast
        exact mul_div_sq_add_sq_le_arctan_sub hc hs n (Nat.cast_nonneg n)
    _ = Real.arctan (c * (N : ℝ) / s) - Real.arctan (c * ((0 : ℕ) : ℝ) / s) :=
        Finset.sum_range_sub (fun n : ℕ ↦ Real.arctan (c * (n : ℝ) / s)) N
    _ ≤ Real.pi / 2 := by
        simp only [Nat.cast_zero, mul_zero, zero_div, Real.arctan_zero, sub_zero]
        exact (Real.arctan_lt_pi_div_two _).le

/-- The same bound for the `tsum` (the family is summable, being `≤ s/(c n²)`). -/
theorem tsum_mul_div_sq_add_sq_le {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Summable (fun n : ℕ ↦ c * s / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + s ^ 2)) ∧
      ∑' n : ℕ, c * s / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + s ^ 2) ≤ Real.pi / 2 := by
  have hnn : ∀ n : ℕ, 0 ≤ c * s / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + s ^ 2) := fun n ↦ by positivity
  have hsum : Summable (fun n : ℕ ↦ c * s / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + s ^ 2)) := by
    refine summable_of_sum_range_le hnn (fun N ↦ sum_range_mul_div_sq_add_sq_le hc hs N)
  exact ⟨hsum, Real.tsum_le_of_sum_range_le hnn (fun N ↦ sum_range_mul_div_sq_add_sq_le hc hs N)⟩

/-- A bound in `ℝ≥0∞` for `Σ' ofReal (f i)` gives summability of `f` and the same bound for
the real `tsum`. -/
theorem summable_and_tsum_le_of_ennreal {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {c : ℝ}
    (hc : 0 ≤ c) (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal c) :
    Summable f ∧ ∑' i, f i ≤ c := by
  have hne : ∑' i, ENNReal.ofReal (f i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hsum : Summable f := by
    have := ENNReal.summable_toReal hne
    simpa [ENNReal.toReal_ofReal (hf _)] using this
  refine ⟨hsum, ?_⟩
  have : ∑' i, f i = (∑' i, ENNReal.ofReal (f i)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal (hf _)]
  rw [this]
  exact ENNReal.toReal_le_of_le_ofReal hc h

end OCS
