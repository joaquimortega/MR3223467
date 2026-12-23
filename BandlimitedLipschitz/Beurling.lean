/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic
public import BandlimitedLipschitz.Sequences
public import OrtegaCerdaSeip.Main

/-!
# Beurling's theorems for real sequences

The theorems of Beurling on sampling and interpolation in the Bernstein space, from the vendored
library `OrtegaCerdaSeip` (which proves them for complex sequences), in the notation of this paper.
See `blueprint/M03_Beurling.md`.

## Implementation notes

The module also has the entire function `csinc z = sin z / z`, used here for
`memBernstein_of_bounded_on` and in `Sampling` for Claim 1.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ : ℝ} {Λ : Set ℝ}

/-! ### `sin w / w` -/

/-- The entire function `sin w / w`, with the value `1` at `0`. Provenance: `csinc` of
MR4802989, `PointEvaluation/Variation/Bernstein.lean` (Apache-2.0), with the lemmas below. -/
def csinc : ℂ → ℂ := dslope Complex.sin 0

theorem differentiable_csinc : Differentiable ℂ csinc := by
  rw [← differentiableOn_univ, csinc, Complex.differentiableOn_dslope Filter.univ_mem]
  exact Complex.differentiable_sin.differentiableOn

theorem csinc_zero : csinc 0 = 1 := by
  rw [csinc, dslope_same, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]

theorem csinc_ofReal (y : ℝ) : csinc y = (Real.sinc y : ℂ) := by
  by_cases hy : y = 0
  · simp [hy, csinc_zero]
  · have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    rw [csinc, dslope_of_ne _ hy', slope_def_field, Real.sinc_of_ne_zero hy]
    simp

theorem isExpTypeLE_csinc : IsExpTypeLE 1 csinc := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_csinc.continuous.continuousOn
  refine isExpTypeLE_of_norm_le (C := max B 1) fun z ↦ ?_
  rw [one_mul]
  have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · calc ‖csinc z‖ ≤ B := hB z (by simpa using hz)
      _ ≤ max B 1 * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ _ := by gcongr
  · have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans hz)
    have hsin : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
      have h1 : ∀ w : ℂ, ‖w‖ = ‖z‖ → ‖Complex.exp w‖ ≤ Real.exp ‖z‖ := fun w hw ↦ by
        rw [Complex.norm_exp, ← hw]
        exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
      rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
      have h2 := (norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))).trans
        (add_le_add (h1 _ (by simp)) (h1 _ (by simp)))
      linarith
    have hle : ‖csinc z‖ ≤ ‖Complex.sin z‖ := by
      rw [csinc, dslope_of_ne _ hz0, slope_def_field]
      simp only [Complex.sin_zero, sub_zero, norm_div]
      exact div_le_self (norm_nonneg _) hz.le
    exact (hle.trans hsin).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right _ _))

/-! ### Densities and separation of a real sequence, seen in `ℂ` -/

private theorem image_inter_rect (Λ : Set ℝ) (t r : ℝ) {A : ℝ} (hA : 0 < A) :
    (fun x : ℝ ↦ (x : ℂ)) '' Λ ∩ OCS.rect t r A =
      (fun x : ℝ ↦ (x : ℂ)) '' (Λ ∩ Ioo t (t + r)) := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h1, h2, -⟩
    exact ⟨x, ⟨hx, by simpa using h1, by simpa using h2⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by simpa using h1, by simpa using h2, by simpa using hA⟩

private theorem encard_image_inter_rect (Λ : Set ℝ) (t r : ℝ) {A : ℝ} (hA : 0 < A) :
    ((fun x : ℝ ↦ (x : ℂ)) '' Λ ∩ OCS.rect t r A).encard = (Λ ∩ Ioo t (t + r)).encard := by
  rw [image_inter_rect Λ t r hA, Complex.ofReal_injective.injOn.encard_image]

private theorem rect_eq_empty (t r : ℝ) {A : ℝ} (hA : A ≤ 0) : OCS.rect t r A = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦ (hz.2.2.trans_le hA).not_ge (abs_nonneg _)

private theorem iSup_eq_of_pos {g : ℝ → ℝ≥0∞} {d : ℝ≥0∞} (h0 : ∀ A ≤ 0, g A = 0)
    (h1 : ∀ A, 0 < A → g A = d) : ⨆ A, g A = d := by
  refine le_antisymm (iSup_le fun A ↦ ?_) ((h1 1 one_pos).symm.le.trans (le_iSup g 1))
  rcases le_or_gt A 0 with hA | hA
  · simp [h0 A hA]
  · exact (h1 A hA).le

theorem ocs_upperDensity_image (Λ : Set ℝ) :
    OCS.upperDensity ((fun x : ℝ ↦ (x : ℂ)) '' Λ) = upperDensity Λ := by
  refine iSup_eq_of_pos (fun A hA ↦ ?_) fun A hA ↦ ?_
  · simp [OCS.nPlus, rect_eq_empty _ _ hA]
  · simp only [OCS.nPlus, encard_image_inter_rect Λ _ _ hA, upperDensity]

theorem ocs_lowerDensity_image (Λ : Set ℝ) :
    OCS.lowerDensity ((fun x : ℝ ↦ (x : ℂ)) '' Λ) = lowerDensity Λ := by
  refine iSup_eq_of_pos (fun A hA ↦ ?_) fun A hA ↦ ?_
  · simp [OCS.nMinus, rect_eq_empty _ _ hA]
  · simp only [OCS.nMinus, encard_image_inter_rect Λ _ _ hA, lowerDensity]

private theorem sigmaDist_ofReal (a b : ℝ) :
    OCS.sigmaDist a b = |a - b| / (1 + |a - b|) := by
  simp only [OCS.sigmaDist, Complex.conj_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

private theorem ocs_isSeparated_image (Λ : Set ℝ) :
    OCS.IsSeparated ((fun x : ℝ ↦ (x : ℂ)) '' Λ) ↔ IsSeparated Λ := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have := h x (mem_image_of_mem _ hx) y (mem_image_of_mem _ hy)
      (Complex.ofReal_injective.ne hxy)
    rw [sigmaDist_ofReal] at this
    exact this.trans (div_le_self (abs_nonneg _) (by linarith [abs_nonneg (x - y)]))
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / (1 + δ), by positivity, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hd := h x hx y hy fun e ↦ hxy (by rw [e])
    rw [sigmaDist_ofReal, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private theorem ocs_isTwoSidedCarlesonSeq_image (Λ : Set ℝ) :
    OCS.IsTwoSidedCarlesonSeq ((fun x : ℝ ↦ (x : ℂ)) '' Λ) := by
  refine ⟨0, fun x r _ ↦ ?_⟩
  have h : ∀ w : ↥((fun x : ℝ ↦ (x : ℂ)) '' Λ ∩ Metric.ball (x : ℂ) r),
      ENNReal.ofReal |(w : ℂ).im| = 0 := by
    rintro ⟨w, ⟨y, -, rfl⟩, -⟩
    simp
  simp [h]

/-- **Beurling's sampling theorem** for a separated real sequence, [1, Chapter IV]. -/
theorem beurling_sampling (hτ : 0 < τ) (hΛ : IsSeparated Λ) :
    (∃ K : ℝ, ∀ f, MemBernstein τ f → ∀ M : ℝ, 0 ≤ M → (∀ x ∈ Λ, ‖f x‖ ≤ M) →
      ∀ x : ℝ, ‖f x‖ ≤ K * M) ↔ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ := by
  constructor
  · rintro ⟨K, hK⟩
    have hs : OCS.IsSampling τ ((fun x : ℝ ↦ (x : ℂ)) '' Λ) := by
      refine ⟨(max K 0).toNNReal, fun f hf ↦ ?_⟩
      set S := ⨆ w ∈ (fun x : ℝ ↦ (x : ℂ)) '' Λ,
        ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))
      have hle : ∀ x ∈ Λ, ENNReal.ofReal ‖f x‖ ≤ S := fun x hx ↦ by
        refine le_trans ?_ (le_iSup₂ (x : ℂ) (mem_image_of_mem _ hx))
        simp
      have hSt : S ≠ ∞ := by
        obtain ⟨B, hB⟩ := hf.2.2
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup₂_le ?_)
        rintro _ ⟨x, -, rfl⟩
        simpa using ENNReal.ofReal_le_ofReal (hB x)
      have hΛS : ∀ x ∈ Λ, ‖f x‖ ≤ S.toReal := fun x hx ↦
        (ENNReal.ofReal_le_iff_le_toReal hSt).1 (hle x hx)
      have hR : ∀ x : ℝ, ‖f x‖ ≤ max K 0 * S.toReal := fun x ↦
        (hK f hf _ ENNReal.toReal_nonneg hΛS x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
      refine iSup_le fun z ↦ ?_
      have hz := IsExpTypeLE.norm_le_mul_exp_abs_im (t := τ) hf.2.1 hf.1 hR z
      have h1 : ‖f z‖ * Real.exp (-τ * |z.im|) ≤ max K 0 * S.toReal := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        exact hz
      refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
      rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_toReal hSt]
      rfl
    obtain ⟨Λ', hsub, -, hd⟩ := (OCS.theorem2 hτ _).1 hs
    have himage : (fun x : ℝ ↦ (x : ℂ)) '' ((fun x : ℝ ↦ (x : ℂ)) ⁻¹' Λ') = Λ' :=
      image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
    rw [← himage, ocs_lowerDensity_image] at hd
    refine hd.trans_le (lowerDensity_mono fun x hx ↦ ?_)
    exact Complex.ofReal_injective.mem_set_image.1 (hsub hx)
  · intro hd
    obtain ⟨C, hC⟩ := OCS.theorem2_sufficiency hτ _ Subset.rfl ((ocs_isSeparated_image Λ).2 hΛ)
      ((ocs_lowerDensity_image Λ).symm ▸ hd)
    refine ⟨C, fun f hf M hM hfM x ↦ ?_⟩
    have h1 : ENNReal.ofReal ‖f x‖ ≤ ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|)) := by
      refine le_trans ?_ (le_iSup _ (x : ℂ))
      simp
    have h2 : (⨆ w ∈ (fun x : ℝ ↦ (x : ℂ)) '' Λ,
        ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))) ≤ ENNReal.ofReal M := by
      refine iSup₂_le ?_
      rintro _ ⟨y, hy, rfl⟩
      simpa using ENNReal.ofReal_le_ofReal (hfM y hy)
    have h3 := h1.trans ((hC f hf).trans (mul_le_mul_right h2 _))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hM)).1 h3

/-- **Beurling's interpolation theorem** for a real sequence, [1, Chapter V, Theorem 1]. -/
theorem beurling_interpolation (hτ : 0 < τ) :
    (∀ b : ℝ → ℂ, (∃ M : ℝ, ∀ x ∈ Λ, ‖b x‖ ≤ M) → ∃ f, MemBernstein τ f ∧ ∀ x ∈ Λ, f x = b x) ↔
      IsSeparated Λ ∧ upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  have h := OCS.theorem1 hτ ((fun x : ℝ ↦ (x : ℂ)) '' Λ)
  rw [ocs_isSeparated_image, ocs_upperDensity_image,
    and_iff_right (ocs_isTwoSidedCarlesonSeq_image Λ)] at h
  rw [← h]
  constructor
  · intro hi a ⟨M, hM⟩
    obtain ⟨f, hf, hfa⟩ := hi (fun x ↦ a x) ⟨M, fun x hx ↦ by
      simpa using hM x (mem_image_of_mem _ hx)⟩
    refine ⟨f, hf, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hfa x hx
  · intro hi b ⟨M, hM⟩
    obtain ⟨f, hf, hfb⟩ := hi (fun z ↦ b z.re) ⟨M, by
      rintro _ ⟨x, hx, rfl⟩
      simpa using hM x hx⟩
    exact ⟨f, hf, fun x hx ↦ by simpa using hfb x (mem_image_of_mem _ hx)⟩

/-- An entire function of type at most `τ` that grows at most linearly on `ℝ` and is bounded on a
separated sequence `B` with `D⁻(B) > τ/π` is bounded on `ℝ`. (The theorem of Beurling asks a priori
for a bounded function.) -/
theorem memBernstein_of_bounded_on (hτ : 0 < τ) {B : Set ℝ} (hB : IsSeparated B)
    (hD : ENNReal.ofReal (τ / Real.pi) < lowerDensity B) {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    (ht : IsExpTypeLE τ g) {C M : ℝ} (hC : ∀ x : ℝ, ‖g x‖ ≤ C * (1 + |x|))
    (hM : ∀ x ∈ B, ‖g x‖ ≤ M) : MemBernstein τ g := by
  have hd0 : 0 ≤ τ / Real.pi := (div_pos hτ Real.pi_pos).le
  obtain ⟨d', hd', R₀, hR₀, hcount⟩ := (lt_lowerDensity_iff hd0).1 hD
  obtain ⟨e, he1, he2⟩ := exists_between hd'
  set τ' := Real.pi * e with hτ'
  have hττ' : τ < τ' := by
    rw [div_lt_iff₀' Real.pi_pos] at he1
    exact he1
  have he : τ' / Real.pi = e := by rw [hτ']; field_simp
  have hD' : ENNReal.ofReal (τ' / Real.pi) < lowerDensity B := by
    rw [he]
    exact (lt_lowerDensity_iff (hd0.trans he1.le)).2 ⟨d', he2, R₀, hR₀, hcount⟩
  obtain ⟨K, hK⟩ := (beurling_sampling (hτ.trans hττ') hB).2 hD'
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨hd, ht, K * max M 0, fun x ↦ ?_⟩
  have key : ∀ ε : ℝ, 0 < ε → ε < τ' - τ → ‖g x * csinc (ε * x)‖ ≤ K * max M 0 := by
    intro ε hε hε'
    have hsn : ∀ y : ℝ, ‖csinc (ε * y)‖ = |Real.sinc (ε * y)| := fun y ↦ by
      rw [← Complex.ofReal_mul, csinc_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have hmem : MemBernstein τ' (fun z ↦ g z * csinc (ε * z)) := by
      refine ⟨hd.mul (differentiable_csinc.comp (differentiable_id.const_mul _)), ?_,
        C * (1 + 1 / ε), fun y ↦ ?_⟩
      · have h1 := isExpTypeLE_csinc.comp_const_mul (ε : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hε.le, mul_one] at h1
        exact (IsExpTypeLE.mul ht h1).mono (by linarith)
      · have h1 : |y| * |Real.sinc (ε * y)| ≤ 1 / ε := by
          rcases eq_or_ne y 0 with rfl | hy
          · simpa using hε.le
          rw [Real.sinc_of_ne_zero (mul_ne_zero hε.ne' hy), abs_div, abs_mul ε, abs_of_pos hε]
          have : 0 < |y| := abs_pos.2 hy
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hε]
          nlinarith [Real.abs_sin_le_one (ε * y), mul_pos this hε]
        rw [norm_mul, hsn]
        refine (mul_le_mul_of_nonneg_right (hC y) (abs_nonneg _)).trans ?_
        rw [mul_assoc, add_mul, one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (Real.abs_sinc_le_one _) h1) hC0
    refine hK _ hmem _ (le_max_right _ _) (fun y hy ↦ ?_) x
    rw [norm_mul, hsn]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sinc_le_one _)).trans
      ((hM y hy).trans (le_max_left _ _))
  have hlim : Tendsto (fun ε : ℝ ↦ ‖g x * csinc (ε * x)‖) (𝓝[>] 0) (𝓝 ‖g x‖) := by
    have hc : Continuous fun ε : ℝ ↦ ‖g x * csinc (ε * x)‖ :=
      (continuous_const.mul (differentiable_csinc.continuous.comp
        (Complex.continuous_ofReal.mul continuous_const))).norm
    simpa [csinc_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hττ')] with ε hε
  exact key ε hε.1 hε.2

end BandLip
