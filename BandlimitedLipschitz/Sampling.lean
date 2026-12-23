/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Beurling

/-!
# Sampling sequences (Section 2)

Claims 1–4, Corollaries 1–3, Theorem 2 (= Theorem 3). See `blueprint/M04_SamplingNecessity.md` and
`blueprint/M05_SamplingSufficiency.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ ε K : ℝ} {Λ Γ : Set ℝ}

theorem IsSampling.mono (h : IsSampling τ Λ) (hs : Λ ⊆ Γ) : IsSampling τ Γ := by
  sorry

theorem samplingConst_anti (hs : Λ ⊆ Γ) : samplingConst τ Γ ≤ samplingConst τ Λ := by
  sorry

/-! ### Necessity -/

/-- **Claim 1.** A sampling sequence is relatively dense. -/
theorem IsSampling.exists_nonempty_inter_Ioo (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ : ℝ, (Λ ∩ Ioo (ξ - R) (ξ + R)).Nonempty := by
  sorry

/-- **Claim 2.** A separated sampling sequence has `D⁻(Λ) > τ/π`. -/
theorem IsSampling.lt_lowerDensity_of_isSeparated (hτ : 0 < τ) (h : IsSampling τ Λ)
    (hΛ : IsSeparated Λ) : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ := by
  sorry

/-- The common core of Claims 3 and 4: if any two points of `Γ` are `ε`-close to two different
points of `Λ`, then `K(Γ)⁻¹ ≤ K(Λ)⁻¹ + τ ε`. -/
theorem inv_samplingConst_le_add (hτ : 0 < τ) (hε : 0 ≤ ε)
    (h : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → ∃ x' ∈ Λ, ∃ y' ∈ Λ, x' ≠ y' ∧ |x - x'| ≤ ε ∧ |y - y'| ≤ ε) :
    (samplingConst τ Γ)⁻¹ ≤ ENNReal.ofReal (τ * ε) + (samplingConst τ Λ)⁻¹ := by
  sorry

/-- **Claim 3** (first stability result). If every `μ ∈ M` has two `ε`-neighbours in `Λ \ M`, then
`|K(Λ)⁻¹ - K(Λ ∪ M)⁻¹| < 10 ε`. -/
theorem abs_inv_samplingConst_sub_lt {M : Set ℝ} (hε : 0 < ε)
    (h : ∀ μ ∈ M, 2 ≤ ((Λ \ M) ∩ Icc (μ - ε) (μ + ε)).encard) :
    |(samplingConst Real.pi Λ)⁻¹.toReal - (samplingConst Real.pi (Λ ∪ M))⁻¹.toReal| < 10 * ε := by
  sorry

/-- **Corollary 1.** A sampling sequence contains a sampling sequence `S` with at most two points in
each interval `(x, x + ε)`; then `S` is a union of two separated sequences, by
`exists_separated_union_iff`. -/
theorem IsSampling.exists_subset_encard_le_two (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ S ⊆ Λ, IsSampling τ S ∧ ∀ x : ℝ, (S ∩ Ioo x (x + ε)).encard ≤ 2 := by
  sorry

/-- **Claim 4** (second stability result), corrected: the points of `Γ₂` are moved by at most `ε`,
injectively. For the Hausdorff distance alone, as printed, the claim is false. -/
theorem abs_inv_samplingConst_union_sub_le {Γ₁ Γ₂ : Set ℝ} {φ : ℝ → ℝ} (hε : 0 < ε)
    (hφ : InjOn φ Γ₂) (hd : ∀ x ∈ Γ₂, |φ x - x| ≤ ε) (h₁ : Disjoint Γ₁ Γ₂)
    (h₂ : Disjoint Γ₁ (φ '' Γ₂)) :
    |(samplingConst Real.pi (Γ₁ ∪ Γ₂))⁻¹.toReal -
      (samplingConst Real.pi (Γ₁ ∪ φ '' Γ₂))⁻¹.toReal| ≤ 10 * ε := by
  sorry

/-- **Claim 4** with the Hausdorff distance, for `ε` smaller than half of the separation of `Γ₂` and
of `Γ₂'`. -/
theorem abs_inv_samplingConst_union_sub_le_of_hausdorffClose {Γ₁ Γ₂ Γ₂' : Set ℝ} (hε : 0 < ε)
    (hs : ∀ x ∈ Γ₂, ∀ y ∈ Γ₂, x ≠ y → 2 * ε < |x - y|)
    (hs' : ∀ x ∈ Γ₂', ∀ y ∈ Γ₂', x ≠ y → 2 * ε < |x - y|) (hH : HausdorffClose Γ₂ Γ₂' ε)
    (h₁ : Disjoint Γ₁ Γ₂) (h₂ : Disjoint Γ₁ Γ₂') :
    |(samplingConst Real.pi (Γ₁ ∪ Γ₂))⁻¹.toReal -
      (samplingConst Real.pi (Γ₁ ∪ Γ₂'))⁻¹.toReal| ≤ 10 * ε := by
  sorry

/-- **Corollary 2.** If a sampling sequence is a union of two separated sequences, moving its points
injectively by at most `ε` gives a separated sampling sequence; `ε` can be as small as we want. -/
theorem IsSampling.exists_separated_image (hτ : 0 < τ) (h : IsSampling τ Λ) {η : ℝ} (hη : 0 < η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + η)).encard ≤ 2) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ φ : ℝ → ℝ, InjOn φ Λ ∧ (∀ x ∈ Λ, |φ x - x| ≤ ε₀) ∧ IsSeparated (φ '' Λ) ∧
      IsSampling τ (φ '' Λ) := by
  sorry

/-- **Theorem 2, necessity.** -/
theorem IsSampling.exists_subset_lt_lowerDensity (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ S ⊆ Λ, (∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (S ∩ Ioo x (x + ε)).encard ≤ 2) ∧
      ENNReal.ofReal (τ / Real.pi) < lowerDensity S := by
  sorry

/-! ### Sufficiency -/

/-- **Uniqueness for a weak limit**, with multiplicities. Let `s` be a non-decreasing sequence,
at most two consecutive terms being equal, with `s (k + m) - s k ≤ m / D + C` and `τ < π D`. If
`G ∈ B¹_τ` is real on `ℝ`, is constant on `s`, and `G' = 0` at the double points, then `G' = 0`. -/
theorem deriv_eq_zero_of_const_on {D C : ℝ} (hτ : 0 ≤ τ) (hD : τ < Real.pi * D) {s : ℤ → ℝ}
    (hs : Monotone s) (hs2 : ∀ k, s k < s (k + 2)) (hgap : ∀ (k : ℤ) (m : ℕ),
      s (k + m) - s k ≤ m / D + C) {G : ℂ → ℂ} (hG : MemLip τ G) (hr : ∀ x : ℝ, (G x).im = 0)
    (hconst : ∀ k, G (s k) = G (s 0)) (hdouble : ∀ k, s k = s (k + 1) → deriv G (s k) = 0) :
    deriv G = 0 := by
  sorry

/-- **Theorem 2, sufficiency.** A union of two separated sequences with `D⁻ > τ/π` is sampling. -/
theorem isSampling_of_lt_lowerDensity (hτ : 0 < τ) {η : ℝ} (hη : 0 < η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + η)).encard ≤ 2)
    (hD : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ) : IsSampling τ Λ := by
  sorry

/-- **Theorem 2** (also Theorem 3), for every type `τ`. -/
theorem isSampling_iff (hτ : 0 < τ) :
    IsSampling τ Λ ↔ ∃ Λ₁ Λ₂ : Set ℝ, Λ₁ ⊆ Λ ∧ Λ₂ ⊆ Λ ∧ IsSeparated Λ₁ ∧ IsSeparated Λ₂ ∧
      Disjoint Λ₁ Λ₂ ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity (Λ₁ ∪ Λ₂) := by
  sorry

/-- **Corollary 3.** If `Λ` is sampling, so is `(1 + ε) Λ` for some `ε > 0`. -/
theorem IsSampling.exists_isSampling_dilation (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ IsSampling τ ((fun x ↦ (1 + ε) * x) '' Λ) := by
  sorry

end BandLip
