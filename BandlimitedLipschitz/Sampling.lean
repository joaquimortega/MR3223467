/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Beurling
public import AnalysisToolkit.PaleyWiener.Zeros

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

/-- A set which contains a sampling set is sampling. -/
theorem IsSampling.mono (h : IsSampling τ Λ) (hs : Λ ⊆ Γ) : IsSampling τ Γ := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun F hF ↦ (hC F hF).trans (mul_le_mul_right (divDiffNorm_mono hs) _)⟩

/-- The sampling constant decreases when the set grows. -/
theorem samplingConst_anti (hs : Λ ⊆ Γ) : samplingConst τ Γ ≤ samplingConst τ Λ := by
  exact sInf_le_sInf fun C hC F hF ↦ (hC F hF).trans (mul_le_mul_right (divDiffNorm_mono hs) _)

/-! ### Necessity -/

/-! #### The test function of Claim 1

It is `(z - ξ) s(τ (z - ξ) / 2) ^ 2`, with `s w = sin w / w`. -/

/-- The test function of Claim 1. -/
private def testFun (τ ξ : ℝ) (z : ℂ) : ℂ :=
  (z + (-ξ : ℝ)) * csinc (((τ / 2 : ℝ) : ℂ) * (z + (-ξ : ℝ))) ^ 2

/-- On the real line the test function is `u s(τ u / 2) ^ 2`, with `u = x - ξ`. -/
private lemma testFun_ofReal (τ ξ x : ℝ) :
    testFun τ ξ x = (((x - ξ) * Real.sinc (τ / 2 * (x - ξ)) ^ 2 : ℝ) : ℂ) := by
  have : (x : ℂ) + (-ξ : ℝ) = ((x - ξ : ℝ) : ℂ) := by push_cast; ring
  simp only [testFun, this, ← Complex.ofReal_mul (τ / 2), csinc_ofReal]
  push_cast
  ring

/-- The bound of the test function on the real line. -/
private lemma abs_mul_sinc_sq_le {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    |u * Real.sinc (τ / 2 * u) ^ 2| ≤ 2 / τ := by
  rw [abs_mul, abs_pow]
  have h1 := Real.abs_sinc_le_one (τ / 2 * u)
  have h2 : |u| * |Real.sinc (τ / 2 * u)| ≤ 2 / τ := by
    rcases eq_or_ne u 0 with hu | hu
    · rw [hu, abs_zero, zero_mul]
      positivity
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hu), abs_div, abs_mul (τ / 2),
      abs_of_pos (half_pos hτ)]
    have hu' : |u| ≠ 0 := abs_ne_zero.2 hu
    have : |u| * (|Real.sin (τ / 2 * u)| / (τ / 2 * |u|)) =
        2 / τ * |Real.sin (τ / 2 * u)| := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  calc |u| * |Real.sinc (τ / 2 * u)| ^ 2
      = |u| * |Real.sinc (τ / 2 * u)| * |Real.sinc (τ / 2 * u)| := by ring
    _ ≤ 2 / τ * 1 := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = 2 / τ := mul_one _

/-- The test function belongs to `B_τ`. -/
private lemma memBernstein_testFun {τ : ℝ} (hτ : 0 < τ) (ξ : ℝ) :
    MemBernstein τ (testFun τ ξ) := by
  set G : ℂ → ℂ := fun z ↦ z * csinc (((τ / 2 : ℝ) : ℂ) * z) ^ 2
  have hs : Differentiable ℂ fun z : ℂ ↦ csinc (((τ / 2 : ℝ) : ℂ) * z) :=
    differentiable_csinc.comp (differentiable_id.const_mul _)
  have hGd : Differentiable ℂ G := differentiable_id.mul (hs.pow 2)
  have htype : IsExpTypeLE τ (testFun τ ξ) := by
    have h1 : IsExpTypeLE (τ / 2) fun z : ℂ ↦ csinc (((τ / 2 : ℝ) : ℂ) * z) := by
      have := isExpTypeLE_csinc.comp_const_mul ((τ / 2 : ℝ) : ℂ)
      rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one] at this
    have h2 : IsExpTypeLE 0 fun z : ℂ ↦ z := by
      intro ε hε
      refine ⟨1 / ε, fun z ↦ ?_⟩
      rw [zero_add, one_div, inv_mul_eq_div, le_div_iff₀' hε]
      linarith [Real.add_one_le_exp (ε * ‖z‖)]
    have h3 : IsExpTypeLE τ G := by
      have := h2.mul (h1.pow 2)
      exact this.mono (le_of_eq (by push_cast; ring))
    exact h3.comp_add_const _
  refine ⟨hGd.comp (differentiable_id.add_const _), htype, 2 / τ, fun x ↦ ?_⟩
  rw [testFun_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_mul_sinc_sq_le hτ _

/-- The derivative of the test function at `ξ` is `1`. -/
private lemma deriv_testFun (τ ξ : ℝ) : deriv (testFun τ ξ) ξ = 1 := by
  set G : ℂ → ℂ := fun z ↦ z * csinc (((τ / 2 : ℝ) : ℂ) * z) ^ 2
  have h0 : (ξ : ℂ) + (-ξ : ℝ) = 0 := by push_cast; ring
  have hs : Differentiable ℂ fun z : ℂ ↦ csinc (((τ / 2 : ℝ) : ℂ) * z) :=
    differentiable_csinc.comp (differentiable_id.const_mul _)
  have hG' : HasDerivAt G 1 0 := by
    have := (hasDerivAt_id (0 : ℂ)).mul (((hs 0).hasDerivAt).pow 2)
    exact this.congr_deriv (by simp [csinc_zero])
  rw [← h0] at hG'
  exact (hG'.comp_add_const (ξ : ℂ) ((-ξ : ℝ) : ℂ)).deriv

/-- Away from the origin the test function has a small Lipschitz constant. -/
private lemma abs_mul_sinc_sq_sub_le {τ R u v : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hu : R ≤ |u|)
    (hv : R ≤ |v|) :
    |u * Real.sinc (τ / 2 * u) ^ 2 - v * Real.sinc (τ / 2 * v) ^ 2| ≤
      4 / τ ^ 2 * (τ / R + 1 / R ^ 2) * |u - v| := by
  have hsin : ∀ u : ℝ, u ≠ 0 → u * Real.sinc (τ / 2 * u) ^ 2 =
      4 / τ ^ 2 * (Real.sin (τ / 2 * u) ^ 2 / u) := fun u hu ↦ by
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hu)]
    field_simp
    ring
  have hu0 : u ≠ 0 := abs_pos.1 (hR.trans_le hu)
  have hv0 : v ≠ 0 := abs_pos.1 (hR.trans_le hv)
  set a := Real.sin (τ / 2 * u)
  set b := Real.sin (τ / 2 * v)
  rw [hsin u hu0, hsin v hv0, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 / τ ^ 2),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsplit : a ^ 2 / u - b ^ 2 / v = (a ^ 2 - b ^ 2) / u + b ^ 2 * ((v - u) / (u * v)) := by
    field_simp
    ring
  have h1 : |a ^ 2 - b ^ 2| ≤ τ * |u - v| := by
    have hab : |a - b| ≤ τ / 2 * |u - v| := by
      have := Real.lipschitzWith_sin.dist_le_mul (τ / 2 * u) (τ / 2 * v)
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (half_pos hτ)] at this
    have hab2 : |a + b| ≤ 2 := (abs_add_le _ _).trans
      (by linarith [Real.abs_sin_le_one (τ / 2 * u), Real.abs_sin_le_one (τ / 2 * v)])
    rw [sq_sub_sq, abs_mul]
    exact (mul_le_mul hab2 hab (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have h2 : |b ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : |(a ^ 2 - b ^ 2) / u| ≤ τ * |u - v| / R := by
    rw [abs_div]
    exact div_le_div₀ (by positivity) h1 hR hu
  have h4 : |(v - u) / (u * v)| ≤ |u - v| / R ^ 2 := by
    rw [abs_div, abs_mul, abs_sub_comm, sq]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hR hR)
      (mul_le_mul hu hv hR.le (abs_nonneg _))
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add h3 (mul_le_mul h2 h4 (abs_nonneg _) zero_le_one)).trans_eq ?_
  ring

/-- **Claim 1.** A sampling sequence is relatively dense. -/
theorem IsSampling.exists_nonempty_inter_Ioo (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ : ℝ, (Λ ∩ Ioo (ξ - R) (ξ + R)).Nonempty := by
  obtain ⟨K, hK0, hK⟩ := isSampling_iff_exists_sampWith.1 h
  set R : ℝ := 1 + K * (4 / τ ^ 2 * (τ + 1)) with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR0 : 0 < R := one_pos.trans_le hR1
  refine ⟨R, hR0, fun ξ ↦ ?_⟩
  by_contra hempty
  have hfar : ∀ x ∈ Λ, R ≤ |x - ξ| := fun x hx ↦ by
    by_contra! hlt
    rw [abs_lt] at hlt
    exact hempty ⟨x, hx, by linarith, by linarith⟩
  set L : ℝ := 4 / τ ^ 2 * (τ / R + 1 / R ^ 2) with hL
  have hLip : LipOn Λ (fun x ↦ testFun τ ξ x) L := by
    intro x hx y hy
    simp only [testFun_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show x - y = (x - ξ) - (y - ξ) by ring]
    exact abs_mul_sinc_sq_sub_le hτ hR0 (hfar x hx) (hfar y hy)
  have hfinal := hK _ ((memBernstein_testFun hτ ξ).memLip hτ.le) L (by positivity) hLip ξ
  rw [deriv_testFun, norm_one] at hfinal
  have hL' : L ≤ 4 / τ ^ 2 * (τ + 1) / R := by
    have h1 : 1 / R ^ 2 ≤ 1 / R :=
      one_div_le_one_div_of_le hR0 (le_self_pow₀ hR1 two_ne_zero)
    rw [hL, mul_div_assoc, add_div]
    gcongr
  have : K * L < 1 := by
    refine (mul_le_mul_of_nonneg_left hL' hK0).trans_lt ?_
    rw [← mul_div_assoc, div_lt_one hR0, hR]
    exact lt_one_add _
  linarith

/-- **Claim 2.** A separated sampling sequence has `D⁻(Λ) > τ/π`. -/
theorem IsSampling.lt_lowerDensity_of_isSeparated (hτ : 0 < τ) (h : IsSampling τ Λ)
    (hΛ : IsSeparated Λ) : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ := by
  obtain ⟨R, _, hdense⟩ := h.exists_nonempty_inter_Ioo hτ
  obtain ⟨K, hK0, hK⟩ := isSampling_iff_exists_sampWith.1 h
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  refine (beurling_sampling hτ ⟨δ, hδ, hsep⟩).1 ⟨1 + 2 * K * R / δ, fun f hf M hM hfM x ↦ ?_⟩
  have hfl := hf.memLip hτ.le
  have hLip : LipOn Λ (fun x ↦ f x) (2 * M / δ) := by
    intro a ha b hb
    rcases eq_or_ne a b with rfl | hab
    · simp
    calc ‖f a - f b‖ ≤ ‖f a‖ + ‖f b‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hfM a ha, hfM b hb]
      _ = 2 * M / δ * δ := by field_simp
      _ ≤ 2 * M / δ * |a - b| := mul_le_mul_of_nonneg_left (hsep a ha b hb hab) (by positivity)
  have hder := hK f hfl (2 * M / δ) (by positivity) hLip
  obtain ⟨l, hl, h1, h2⟩ := hdense x
  have hxl : |x - l| ≤ R := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := (hfl.norm_sub_le hder x l).trans
    (mul_le_mul_of_nonneg_left hxl (by positivity))
  calc ‖f x‖ ≤ ‖f l‖ + ‖f x - f l‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ M + K * (2 * M / δ) * R := add_le_add (hfM l hl) h3
    _ = (1 + 2 * K * R / δ) * M := by ring

/-- The sampling constant is at least `1`, as `F z = z` shows. -/
theorem one_le_samplingConst (hτ : 0 ≤ τ) (Λ : Set ℝ) : 1 ≤ samplingConst τ Λ := by
  refine le_sInf fun C hC ↦ ?_
  have hF := memLip_id hτ
  have h1 : lipNorm (fun z : ℂ ↦ z) = 1 := by simp [lipNorm]
  have h2 := (hC _ hF).trans (mul_le_mul_right (hF.divDiffNorm_le Λ) C)
  rwa [h1, mul_one] at h2

/-- The common core of Claims 3 and 4: if any two points of `Γ` are `ε`-close to two different
points of `Λ`, then `K(Γ)⁻¹ ≤ K(Λ)⁻¹ + τ ε`. -/
theorem inv_samplingConst_le_add (hτ : 0 < τ) (hε : 0 ≤ ε)
    (h : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → ∃ x' ∈ Λ, ∃ y' ∈ Λ, x' ≠ y' ∧ |x - x'| ≤ ε ∧ |y - y'| ≤ ε) :
    (samplingConst τ Γ)⁻¹ ≤ ENNReal.ofReal (τ * ε) + (samplingConst τ Λ)⁻¹ := by
  rcases eq_or_ne (samplingConst τ Γ) ∞ with htop | htop
  · simp [htop]
  set K := (samplingConst τ Γ).toReal
  have hKΓ : samplingConst τ Γ = ENNReal.ofReal K := (ENNReal.ofReal_toReal htop).symm
  have hK1 : 1 ≤ K := by
    have := ENNReal.toReal_mono htop (one_le_samplingConst hτ.le Γ)
    rwa [ENNReal.toReal_one] at this
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hsamp : SampWith τ Γ K := (samplingConst_le_ofReal_iff hK0.le).1 hKΓ.le
  rw [hKΓ, ← ENNReal.ofReal_inv_of_pos hK0]
  rcases le_or_gt 1 (K * (τ * ε)) with hbig | hsmall
  · refine le_add_of_le_left (ENNReal.ofReal_le_ofReal ?_)
    rwa [inv_le_iff_one_le_mul₀' hK0]
  set K' := K / (1 - K * (τ * ε)) with hK'
  have hden : 0 < 1 - K * (τ * ε) := sub_pos.2 hsmall
  have hK'0 : 0 < K' := div_pos hK0 hden
  have hΛ : SampWith τ Λ K' := by
    intro F hF M hM hFM
    set N := (lipNorm F).toReal
    have hNeq : lipNorm F = ENNReal.ofReal N := (ENNReal.ofReal_toReal hF.lipNorm_ne_top).symm
    have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
    have hFN : ∀ x : ℝ, ‖deriv F x‖ ≤ N := (lipNorm_le_ofReal_iff hN0).1 hNeq.le
    have hM' : 0 ≤ M + τ * ε * N := by positivity
    have hΓ : LipOn Γ (fun x ↦ F x) (M + τ * ε * N) := by
      intro x hx y hy
      rcases eq_or_ne x y with rfl | hxy
      · simp
      obtain ⟨x', hx', y', hy', hxy', h1, h2⟩ := h x hx y hy hxy
      have h3 := hF.norm_divDiff_sub_divDiff_le hτ.le hFN hxy hxy' h1 h2
      have hpos : ∀ a b : ℝ, a ≠ b → ‖(F b - F a) / ((b : ℂ) - a)‖ = ‖F a - F b‖ / |a - b| := by
        intro a b _
        rw [norm_div, norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm]
      have h4 : ‖(F y' - F x') / ((y' : ℂ) - x')‖ ≤ M := by
        rw [hpos _ _ hxy', div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hxy'))]
        exact hFM x' hx' y' hy'
      have h5 := (norm_le_norm_add_norm_sub' ((F y - F x) / ((y : ℂ) - x))
        ((F y' - F x') / ((y' : ℂ) - x'))).trans (add_le_add h4 h3)
      rwa [hpos _ _ hxy, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hxy))] at h5
    have hder := hsamp F hF _ hM' hΓ
    have hNle : N ≤ K * (M + τ * ε * N) := by
      have := (lipNorm_le_ofReal_iff (mul_nonneg hK0.le hM')).2 hder
      rw [hNeq] at this
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0.le hM')).1 this
    have hNK : N ≤ K' * M := by
      rw [hK', div_mul_eq_mul_div, le_div_iff₀ hden]
      linarith
    exact fun x ↦ (hFN x).trans hNK
  have h1 := ENNReal.inv_le_inv.2 ((samplingConst_le_ofReal_iff hK'0.le).2 hΛ)
  rw [← ENNReal.ofReal_inv_of_pos hK'0] at h1
  refine le_trans ?_ (add_le_add le_rfl h1)
  rw [← ENNReal.ofReal_add (by positivity) (inv_nonneg.2 hK'0.le)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hK', inv_div]
  field_simp
  ring

/-- The inverse of a sampling constant is finite (it is at most `1`). -/
private theorem inv_samplingConst_ne_top (hτ : 0 ≤ τ) (Λ : Set ℝ) :
    (samplingConst τ Λ)⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.2 (one_pos.trans_le (one_le_samplingConst hτ Λ)).ne'

/-- `inv_samplingConst_le_add` for real numbers. -/
private theorem toReal_inv_samplingConst_le_add (hτ : 0 < τ) (hε : 0 ≤ ε)
    (h : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → ∃ x' ∈ Λ, ∃ y' ∈ Λ, x' ≠ y' ∧ |x - x'| ≤ ε ∧ |y - y'| ≤ ε) :
    (samplingConst τ Γ)⁻¹.toReal ≤ τ * ε + (samplingConst τ Λ)⁻¹.toReal := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, inv_samplingConst_ne_top hτ.le Λ⟩)
    (inv_samplingConst_le_add hτ hε h)
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (inv_samplingConst_ne_top hτ.le Λ),
    ENNReal.toReal_ofReal (mul_nonneg hτ.le hε)] at h1

/-- If each point of `M` is `ε`-close to two different points of `Λ`, then two different points of
`Λ ∪ M` are `ε`-close to two different points of `Λ`. -/
private theorem exists_ne_neighbours {M : Set ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ M, ∃ p ∈ Λ, ∃ q ∈ Λ, p ≠ q ∧ |μ - p| ≤ ε ∧ |μ - q| ≤ ε) :
    ∀ x ∈ Λ ∪ M, ∀ y ∈ Λ ∪ M, x ≠ y →
      ∃ x' ∈ Λ, ∃ y' ∈ Λ, x' ≠ y' ∧ |x - x'| ≤ ε ∧ |y - y'| ≤ ε := by
  have h1 : ∀ μ ∈ M, ∀ t, ∃ p ∈ Λ, p ≠ t ∧ |μ - p| ≤ ε := by
    intro μ hμ t
    obtain ⟨p, hp, q, hq, hpq, hp', hq'⟩ := h μ hμ
    by_cases hpt : p = t
    · exact ⟨q, hq, fun e ↦ hpq (hpt.trans e.symm), hq'⟩
    · exact ⟨p, hp, hpt, hp'⟩
  have h0 : ∀ x : ℝ, |x - x| ≤ ε := fun x ↦ by simpa using hε
  intro x hx y hy hxy
  by_cases hxM : x ∈ M
  · by_cases hyM : y ∈ M
    · obtain ⟨p, hp, -, hp'⟩ := h1 x hxM 0
      obtain ⟨q, hq, hqp, hq'⟩ := h1 y hyM p
      exact ⟨p, hp, q, hq, hqp.symm, hp', hq'⟩
    · obtain ⟨p, hp, hpy, hp'⟩ := h1 x hxM y
      exact ⟨p, hp, y, hy.resolve_right hyM, hpy, hp', h0 y⟩
  · by_cases hyM : y ∈ M
    · obtain ⟨q, hq, hqx, hq'⟩ := h1 y hyM x
      exact ⟨x, hx.resolve_right hxM, q, hq, hqx.symm, h0 x, hq'⟩
    · exact ⟨x, hx.resolve_right hxM, y, hy.resolve_right hyM, hxy, h0 x, h0 y⟩

/-- **Claim 3** (first stability result). If every `μ ∈ M` has two `ε`-neighbours in `Λ \ M`, then
`|K(Λ)⁻¹ - K(Λ ∪ M)⁻¹| < 10 ε`. -/
theorem abs_inv_samplingConst_sub_lt {M : Set ℝ} (hε : 0 < ε)
    (h : ∀ μ ∈ M, 2 ≤ ((Λ \ M) ∩ Icc (μ - ε) (μ + ε)).encard) :
    |(samplingConst Real.pi Λ)⁻¹.toReal - (samplingConst Real.pi (Λ ∪ M))⁻¹.toReal| < 10 * ε := by
  have h1 := ENNReal.toReal_mono (inv_samplingConst_ne_top Real.pi_pos.le (Λ ∪ M))
    (ENNReal.inv_le_inv.2 (samplingConst_anti (τ := Real.pi) (subset_union_left (s := Λ) (t := M))))
  have h2 : (samplingConst Real.pi (Λ ∪ M))⁻¹.toReal ≤
      Real.pi * ε + (samplingConst Real.pi Λ)⁻¹.toReal := by
    refine toReal_inv_samplingConst_le_add Real.pi_pos hε.le
      (exists_ne_neighbours hε.le fun μ hμ ↦ ?_)
    obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_encard_iff.1 (lt_of_lt_of_le (by decide) (h μ hμ))
    have hb : ∀ p ∈ (Λ \ M) ∩ Icc (μ - ε) (μ + ε), |μ - p| ≤ ε := fun p hp ↦
      abs_le.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    exact ⟨p, hp.1.1, q, hq.1.1, hpq, hb p hp, hb q hq⟩
  have h3 : Real.pi * ε < 10 * ε :=
    mul_lt_mul_of_pos_right (Real.pi_lt_four.trans (by norm_num)) hε
  rw [abs_lt]
  constructor <;> linarith

/-- A sampling set `Λ` passes its property to `S` if the pairs of points of `Λ` are close enough to
pairs of points of `S`. -/
private theorem isSampling_of_close (hτ : 0 < τ) (hε : 0 ≤ ε) {S : Set ℝ}
    (hsmall : ENNReal.ofReal (τ * ε) < (samplingConst τ Λ)⁻¹)
    (h : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → ∃ x' ∈ S, ∃ y' ∈ S, x' ≠ y' ∧ |x - x'| ≤ ε ∧ |y - y'| ≤ ε) :
    IsSampling τ S := by
  refine isSampling_iff_samplingConst_ne_top.2 fun htop ↦ ?_
  have := inv_samplingConst_le_add hτ hε h
  rw [htop, ENNReal.inv_top, add_zero] at this
  exact this.not_gt hsmall

/-- For a sampling set there is room for a perturbation. -/
private theorem IsSampling.exists_pos_lt_inv (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ε' ≤ ε, ENNReal.ofReal (τ * ε') < (samplingConst τ Λ)⁻¹ := by
  have htop := isSampling_iff_samplingConst_ne_top.1 h
  set K := (samplingConst τ Λ).toReal
  have hK1 : 1 ≤ K := by
    have := ENNReal.toReal_mono htop (one_le_samplingConst hτ.le Λ)
    rwa [ENNReal.toReal_one] at this
  have hK0 : 0 < K := one_pos.trans_le hK1
  refine ⟨1 / (2 * τ * K), by positivity, fun ε' hε' ↦ ?_⟩
  have hKeq : samplingConst τ Λ = ENNReal.ofReal K := (ENNReal.ofReal_toReal htop).symm
  rw [hKeq, ← ENNReal.ofReal_inv_of_pos hK0,
    ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hK0)]
  refine (mul_le_mul_of_nonneg_left hε' hτ.le).trans_lt ?_
  have : τ * (1 / (2 * τ * K)) = K⁻¹ / 2 := by field_simp
  rw [this]
  exact half_lt_self (inv_pos.2 hK0)

/-- **Corollary 1.** A sampling sequence contains a sampling sequence `S` with at most two points in
each interval `(x, x + ε)`; then `S` is a union of two separated sequences, by
`exists_separated_union_iff`. -/
theorem IsSampling.exists_subset_encard_le_two (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ S ⊆ Λ, IsSampling τ S ∧ ∀ x : ℝ, (S ∩ Ioo x (x + ε)).encard ≤ 2 := by
  obtain ⟨ε, hε, hsmall⟩ := h.exists_pos_lt_inv hτ
  refine ⟨ε, hε, ?_⟩
  set 𝒮 : Set (Set ℝ) := {S | S ⊆ Λ ∧ ∀ x : ℝ, (S ∩ Ioo x (x + ε)).encard ≤ 2}
  obtain ⟨S, hS⟩ : ∃ S, Maximal (· ∈ 𝒮) S := by
    refine zorn_subset 𝒮 fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1,
      fun x ↦ ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    rcases c.eq_empty_or_nonempty with rfl | hne
    · simp
    by_contra! hlt
    obtain ⟨t, ht, ht3⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htfin : t.Finite := finite_of_encard_eq_coe (k := 3) ht3
    obtain ⟨s, hsc, hts⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion hne
      (f := id) (c := c) hchain.directedOn (s := htfin.toFinset) (by
        intro a ha
        have := (ht (htfin.mem_toFinset.1 ha)).1
        simpa [sUnion_eq_biUnion] using this)
    have hsub : t ⊆ s ∩ Ioo x (x + ε) := fun a ha ↦
      ⟨hts (htfin.mem_toFinset.2 ha), (ht ha).2⟩
    have := (encard_le_encard hsub).trans ((hc hsc).2 x)
    rw [ht3] at this
    exact absurd this (by decide)
  obtain ⟨hSΛ, hS2⟩ := hS.prop
  have hclose : ∀ μ ∈ Λ \ S, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ |μ - p| ≤ ε ∧ |μ - q| ≤ ε := by
    intro μ hμ
    have hnot : insert μ S ∉ 𝒮 := fun hm ↦
      hμ.2 (hS.le_of_ge hm (subset_insert _ _) (mem_insert _ _))
    obtain ⟨x, hx⟩ : ∃ x : ℝ, ¬ (insert μ S ∩ Ioo x (x + ε)).encard ≤ 2 := by
      by_contra! hall
      exact hnot ⟨insert_subset hμ.1 hSΛ, hall⟩
    have hμI : μ ∈ Ioo x (x + ε) := by
      by_contra hμI
      rw [insert_inter_of_notMem hμI] at hx
      exact hx (hS2 x)
    rw [insert_inter_of_mem hμI] at hx
    have h1 : 1 < (S ∩ Ioo x (x + ε)).encard := by
      by_contra! hle
      exact hx ((encard_insert_le _ _).trans
        ((add_le_add hle le_rfl).trans_eq one_add_one_eq_two))
    obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_encard_iff.1 h1
    have hb : ∀ p ∈ S ∩ Ioo x (x + ε), |μ - p| ≤ ε := fun p hp ↦
      abs_le.2 ⟨by linarith [hp.2.2, hμI.1], by linarith [hp.2.1, hμI.2]⟩
    exact ⟨p, hp.1, q, hq.1, hpq, hb p hp, hb q hq⟩
  refine ⟨S, hSΛ, isSampling_of_close hτ hε.le (hsmall ε le_rfl) ?_, hS2⟩
  have := exists_ne_neighbours hε.le hclose
  rwa [union_sdiff_cancel hSΛ] at this

/-- Moving the points of `S` injectively by at most `ε` changes `K(S)⁻¹` by at most `π ε`. -/
private theorem abs_inv_samplingConst_image_sub_le {S : Set ℝ} {ψ : ℝ → ℝ} (hε : 0 ≤ ε)
    (hψ : InjOn ψ S) (hd : ∀ x ∈ S, |ψ x - x| ≤ ε) :
    |(samplingConst Real.pi S)⁻¹.toReal - (samplingConst Real.pi (ψ '' S))⁻¹.toReal| ≤
      Real.pi * ε := by
  have h1 : (samplingConst Real.pi (ψ '' S))⁻¹.toReal ≤
      Real.pi * ε + (samplingConst Real.pi S)⁻¹.toReal := by
    refine toReal_inv_samplingConst_le_add Real.pi_pos hε ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact ⟨x, hx, y, hy, fun e ↦ hxy (by rw [e]), hd x hx, hd y hy⟩
  have h2 : (samplingConst Real.pi S)⁻¹.toReal ≤
      Real.pi * ε + (samplingConst Real.pi (ψ '' S))⁻¹.toReal := by
    refine toReal_inv_samplingConst_le_add Real.pi_pos hε fun x hx y hy hxy ↦
      ⟨ψ x, mem_image_of_mem _ hx, ψ y, mem_image_of_mem _ hy, hψ.ne hx hy hxy, ?_, ?_⟩
    · rw [abs_sub_comm]; exact hd x hx
    · rw [abs_sub_comm]; exact hd y hy
  rw [abs_le]
  constructor <;> linarith

/-- **Claim 4** (second stability result), corrected: the points of `Γ₂` are moved by at most `ε`,
injectively. For the Hausdorff distance alone, as printed, the claim is false. -/
theorem abs_inv_samplingConst_union_sub_le {Γ₁ Γ₂ : Set ℝ} {φ : ℝ → ℝ} (hε : 0 < ε)
    (hφ : InjOn φ Γ₂) (hd : ∀ x ∈ Γ₂, |φ x - x| ≤ ε) (h₁ : Disjoint Γ₁ Γ₂)
    (h₂ : Disjoint Γ₁ (φ '' Γ₂)) :
    |(samplingConst Real.pi (Γ₁ ∪ Γ₂))⁻¹.toReal -
      (samplingConst Real.pi (Γ₁ ∪ φ '' Γ₂))⁻¹.toReal| ≤ 10 * ε := by
  classical
  set ψ : ℝ → ℝ := fun x ↦ if x ∈ Γ₁ then x else φ x
  have hψ1 : EqOn ψ id Γ₁ := fun x hx ↦ ite_eq_left hx
  have hψ2 : EqOn ψ φ Γ₂ := fun x hx ↦ ite_eq_right (h₁.notMem_of_mem_right hx)
  have hinj : InjOn ψ (Γ₁ ∪ Γ₂) := by
    refine (injOn_union h₁).2 ⟨injOn_id _ |>.congr hψ1.symm, hφ.congr hψ2.symm, ?_⟩
    intro x hx y hy
    rw [hψ1 hx, hψ2 hy]
    exact h₂.ne_of_mem hx (mem_image_of_mem _ hy)
  have himage : ψ '' (Γ₁ ∪ Γ₂) = Γ₁ ∪ φ '' Γ₂ := by
    rw [image_union, hψ1.image_eq, image_id, hψ2.image_eq]
  have hmove : ∀ x ∈ Γ₁ ∪ Γ₂, |ψ x - x| ≤ ε := by
    rintro x (hx | hx)
    · simpa [hψ1 hx] using hε.le
    · rw [hψ2 hx]; exact hd x hx
  have h := abs_inv_samplingConst_image_sub_le hε.le hinj hmove
  rw [himage] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.pi_lt_four.le.trans (by norm_num)) hε.le)

/-- **Claim 4** with the Hausdorff distance, for `ε` smaller than half of the separation of `Γ₂` and
of `Γ₂'`. -/
theorem abs_inv_samplingConst_union_sub_le_of_hausdorffClose {Γ₁ Γ₂ Γ₂' : Set ℝ} (hε : 0 < ε)
    (hs : ∀ x ∈ Γ₂, ∀ y ∈ Γ₂, x ≠ y → 2 * ε < |x - y|)
    (hs' : ∀ x ∈ Γ₂', ∀ y ∈ Γ₂', x ≠ y → 2 * ε < |x - y|) (hH : HausdorffClose Γ₂ Γ₂' ε)
    (h₁ : Disjoint Γ₁ Γ₂) (h₂ : Disjoint Γ₁ Γ₂') :
    |(samplingConst Real.pi (Γ₁ ∪ Γ₂))⁻¹.toReal -
      (samplingConst Real.pi (Γ₁ ∪ Γ₂'))⁻¹.toReal| ≤ 10 * ε := by
  choose! φ hφmem hφ using hH.2
  have hinj : InjOn φ Γ₂ := fun a ha b hb hab ↦ by
    by_contra hne
    have h3 := abs_sub_le a (φ a) b
    have h4 := hφ b hb
    rw [← hab, abs_sub_comm] at h4
    linarith [hs a ha b hb hne, hφ a ha]
  have himage : φ '' Γ₂ = Γ₂' := by
    refine Subset.antisymm (image_subset_iff.2 hφmem) fun y hy ↦ ?_
    obtain ⟨x, hx, hxy⟩ := hH.1 y hy
    refine ⟨x, hx, ?_⟩
    by_contra hne
    have h3 := abs_sub_le (φ x) x y
    rw [abs_sub_comm (φ x) x] at h3
    linarith [hs' _ (hφmem x hx) y hy hne, hφ x hx]
  have h := abs_inv_samplingConst_union_sub_le (Γ₁ := Γ₁) hε hinj
    (fun x hx ↦ (abs_sub_comm _ _).trans_le (hφ x hx)) h₁ (himage.symm ▸ h₂)
  rwa [himage] at h

/-- **Corollary 2.** If a sampling sequence is a union of two separated sequences, moving its points
injectively by at most `ε` gives a separated sampling sequence; `ε` can be as small as we want. -/
theorem IsSampling.exists_separated_image (hτ : 0 < τ) (h : IsSampling τ Λ) {η : ℝ} (hη : 0 < η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + η)).encard ≤ 2) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ φ : ℝ → ℝ, InjOn φ Λ ∧ (∀ x ∈ Λ, |φ x - x| ≤ ε₀) ∧ IsSeparated (φ '' Λ) ∧
      IsSampling τ (φ '' Λ) := by
  classical
  obtain ⟨ε₁, hε₁, hsmall⟩ := h.exists_pos_lt_inv hτ
  set ε := min ε₀ (min (η / 8) ε₁)
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) hε₁)
  have hεε₀ : ε ≤ ε₀ := min_le_left _ _
  have hεη : ε ≤ η / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεε₁ : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hfirst, hsecond⟩ := separated_diff_secondPoints (Λ := Λ) (η := ε) fun x ↦
    (encard_le_encard (inter_subset_inter_right _ (Ioo_subset_Ioo_right (by linarith)))).trans
      (h2 x)
  set φ : ℝ → ℝ := fun y ↦ if y ∈ secondPoints Λ ε then y + ε else y with hφ
  have hmove : ∀ x, |φ x - x| ≤ ε := fun x ↦ by
    simp only [hφ]
    split_ifs
    · rw [add_sub_cancel_left, abs_of_pos hε]
    · simpa using hε.le
  have hmixed : ∀ y ∈ secondPoints Λ ε, ∀ z ∈ Λ, z ∉ secondPoints Λ ε →
      ε ≤ |y + ε - z| := by
    intro y hy z hz hz2
    obtain ⟨hyΛ, x, hx, hx1, hx2⟩ := hy
    by_cases hzy : y - ε < z ∧ z < y
    · exact le_trans (by linarith [hzy.2]) (le_abs_self _)
    have hzne : z ≠ y := fun e ↦ hz2 (e ▸ ⟨hyΛ, x, hx, hx1, hx2⟩)
    have hzx : z ≠ x := fun e ↦ hzy (e ▸ ⟨hx1, hx2⟩)
    have hfar : η / 2 ≤ |z - y| := by
      by_contra! hlt
      rw [abs_lt] at hlt
      obtain ⟨u, hu1, hu2⟩ : ∃ u, max y z - η < u ∧ u < min x z := by
        refine exists_between (lt_min ?_ ?_)
        · rw [sub_lt_iff_lt_add]
          exact max_lt (by linarith) (by linarith)
        · rw [sub_lt_iff_lt_add]
          exact max_lt (by linarith) (by linarith)
      have hsub : ({x, y, z} : Set ℝ) ⊆ Λ ∩ Ioo u (u + η) := by
        have h3 := le_max_left y z
        have h4 := le_max_right y z
        have h5 := min_le_left x z
        have h6 := min_le_right x z
        rintro w (rfl | rfl | rfl)
        · exact ⟨hx, by linarith, by linarith⟩
        · exact ⟨hyΛ, by linarith, by linarith⟩
        · exact ⟨hz, by linarith, by linarith⟩
      have := (encard_le_encard hsub).trans (h2 u)
      rw [encard_eq_three.2 ⟨x, y, z, hx2.ne, hzx.symm, hzne.symm, rfl⟩] at this
      exact absurd this (by decide)
    have h3 := abs_sub_le z (y + ε) y
    rw [add_sub_cancel_left, abs_of_pos hε, abs_sub_comm z (y + ε)] at h3
    linarith
  have hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ε ≤ |φ a - φ b| := by
    intro a ha b hb hab
    simp only [hφ]
    split_ifs with ha2 hb2 hb2
    · rw [add_sub_add_right_eq_sub]
      exact hsecond a ha2 b hb2 hab
    · exact hmixed a ha2 b hb hb2
    · rw [abs_sub_comm]
      exact hmixed b hb2 a ha ha2
    · exact hfirst a ⟨ha, ha2⟩ b ⟨hb, hb2⟩ hab
  have hinj : InjOn φ Λ := fun a ha b hb hab ↦ by
    by_contra hne
    have := hsep a ha b hb hne
    rw [hab, sub_self, abs_zero] at this
    exact this.not_gt hε
  refine ⟨φ, hinj, fun x _ ↦ (hmove x).trans hεε₀, ⟨ε, hε, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hsep a ha b hb fun e ↦ hab (by rw [e])
  · refine isSampling_of_close hτ hε.le (hsmall ε hεε₁) fun x hx y hy hxy ↦
      ⟨φ x, mem_image_of_mem _ hx, φ y, mem_image_of_mem _ hy, hinj.ne hx hy hxy, ?_, ?_⟩
    · rw [abs_sub_comm]; exact hmove x
    · rw [abs_sub_comm]; exact hmove y

/-- **Theorem 2, necessity.** -/
theorem IsSampling.exists_subset_lt_lowerDensity (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ S ⊆ Λ, (∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (S ∩ Ioo x (x + ε)).encard ≤ 2) ∧
      ENNReal.ofReal (τ / Real.pi) < lowerDensity S := by
  obtain ⟨η, hη, S, hSΛ, hS, hS2⟩ := h.exists_subset_encard_le_two hτ
  obtain ⟨φ, hinj, hmove, hsep, hsamp⟩ := hS.exists_separated_image hτ hη hS2 one_pos
  refine ⟨S, hSΛ, ⟨η, hη, hS2⟩, ?_⟩
  rw [← lowerDensity_image_of_abs_sub_le hinj hmove]
  exact hsamp.lt_lowerDensity_of_isSeparated hτ hsep

/-! ### Sufficiency -/

/-- **Uniqueness for a weak limit**, with multiplicities. Let `s` be a non-decreasing sequence,
at most two consecutive terms being equal, with `s (k + m) - s k ≤ m / D + C` and `τ < π D`. If
`G ∈ B¹_τ` is real on `ℝ`, is constant on `s`, and `G' = 0` at the double points, then `G' = 0`. -/
theorem deriv_eq_zero_of_const_on {D C : ℝ} (hτ : 0 ≤ τ) (hD : τ < Real.pi * D) {s : ℤ → ℝ}
    (hs : Monotone s) (hs2 : ∀ k, s k < s (k + 2)) (hgap : ∀ (k : ℤ) (m : ℕ),
      s (k + m) - s k ≤ m / D + C) {G : ℂ → ℂ} (hG : MemLip τ G) (hr : ∀ x : ℝ, (G x).im = 0)
    (hconst : ∀ k, G (s k) = G (s 0)) (hdouble : ∀ k, s k = s (k + 1) → deriv G (s k) = 0) :
    deriv G = 0 := by
  have hD0 : 0 < D := pos_of_mul_pos_right (hτ.trans_lt hD) Real.pi_pos.le
  have hC : 0 ≤ C := by simpa using hgap 0 0
  -- `G'` is real on `ℝ`
  have hder : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ G y) (deriv G x) x := fun x ↦
    (hG.1 x).hasDerivAt.comp_ofReal
  have him : ∀ x : ℝ, (deriv G x).im = 0 := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (G y).im) (deriv G x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hder x)
    simp only [hr] at h1
    exact h1.unique (hasDerivAt_const x 0)
  have hxi : ∀ k : ℤ, ∃ ξ : ℝ, deriv G ξ = 0 ∧ s k ≤ ξ ∧ ξ ≤ s (k + 1) ∧
      (s k < s (k + 1) → s k < ξ ∧ ξ < s (k + 1)) := by
    intro k
    rcases (hs (by omega : k ≤ k + 1)).eq_or_lt with heq | hlt
    · exact ⟨s k, hdouble k heq, le_rfl, heq.le, fun h ↦ absurd heq h.ne⟩
    have hre : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (G y).re) (deriv G x).re x := fun x ↦
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hder x)
    obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun x _ ↦ (hre x).continuousAt.continuousWithinAt)
      (by rw [hconst k, hconst (k + 1)]) (fun x _ ↦ hre x)
    exact ⟨ξ, Complex.ext h0 (him ξ), hξ.1.le, hξ.2.le, fun _ ↦ hξ⟩
  choose ξ hξ0 hξ1 hξ2 hξ3 using hxi
  have hmono : StrictMono ξ := by
    refine strictMono_int_of_lt_succ fun k ↦ ((hξ2 k).trans (hξ1 (k + 1))).lt_of_ne fun heq ↦ ?_
    have h1 : ξ k = s (k + 1) := le_antisymm (hξ2 k) (heq ▸ hξ1 (k + 1))
    have h2 : ξ (k + 1) = s (k + 1) := heq ▸ h1
    have h3 : s k = s (k + 1) := (hs (by omega : k ≤ k + 1)).eq_of_not_lt fun hlt ↦
      (hξ3 k hlt).2.ne h1
    have h4 : s (k + 1) = s (k + 1 + 1) :=
      (hs (by omega : k + 1 ≤ k + 1 + 1)).eq_of_not_lt fun hlt ↦ (hξ3 (k + 1) hlt).1.ne' h2
    have h5 := hs2 k
    rw [show k + 2 = k + 1 + 1 by ring, ← h4, ← h3] at h5
    exact lt_irrefl _ h5
  set L : ℝ := |s 0| + 1 / D + C with hL
  have hbound : ∀ k : ℤ, |ξ k| ≤ |(k : ℝ)| / D + L := by
    intro k
    have h0 := abs_le.1 (le_refl |s 0|)
    have hD1 : 0 ≤ 1 / D := by positivity
    rw [abs_le, hL]
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · have h1 := hgap 0 (n + 1)
      rw [zero_add] at h1
      have h2 := hs (show (0 : ℤ) ≤ n by omega)
      have h3 := hξ1 n
      have h4 := hξ2 n
      push_cast at h1 ⊢
      rw [add_div] at h1
      rw [Nat.abs_cast]
      have : (0 : ℝ) ≤ n / D := by positivity
      constructor <;> linarith
    · have h1 := hgap (-n) n
      rw [neg_add_cancel] at h1
      have h2 : s (-n + 1) ≤ s 0 + (1 / D + C) := by
        rcases n.eq_zero_or_pos with rfl | hn
        · have := hgap 0 1
          simp only [zero_add, Nat.cast_one] at this
          simp only [Nat.cast_zero, neg_zero, zero_add]
          linarith
        · have := hs (show -(n : ℤ) + 1 ≤ 0 by omega)
          linarith
      have h3 := hξ1 (-n)
      have h4 := hξ2 (-n)
      push_cast
      rw [abs_neg, Nat.abs_cast]
      have : (0 : ℝ) ≤ n / D := by positivity
      constructor <;> linarith
  -- enumerate the zeros as `ξ 0, ξ 1, ξ (-1), ξ 2, …`
  set e : ℕ → ℤ := fun j ↦ if j % 2 = 0 then -((j / 2 : ℕ) : ℤ) else (((j + 1) / 2 : ℕ) : ℤ)
    with he
  have heinj : Function.Injective e := fun a b hab ↦ by
    simp only [he] at hab
    split_ifs at hab <;> omega
  have heabs : ∀ j : ℕ, |((e j : ℤ) : ℝ)| ≤ (j + 1) / 2 := fun j ↦ by
    have h : 2 * |e j| ≤ (j : ℤ) + 1 := by
      simp only [he]
      split_ifs <;> rcases abs_cases (-((j / 2 : ℕ) : ℤ)) <;>
        rcases abs_cases (((j + 1) / 2 : ℕ) : ℤ) <;> omega
    have h' : (2 : ℝ) * |((e j : ℤ) : ℝ)| ≤ (j : ℝ) + 1 := by exact_mod_cast h
    linarith
  refine eq_zero_of_mem_paleyWienerLp_top_of_forall_exists_zeros (t := τ) (D := D) (C := L)
    (mem_paleyWienerLp_top_iff.2 hG.2) hD fun J ↦
      ⟨fun j ↦ (ξ (e j) : ℂ), (Complex.ofReal_injective.comp
        (hmono.injective.comp heinj)).injOn, fun j _ ↦ ⟨hξ0 _, ?_⟩⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (hbound (e j)).trans (add_le_add ?_ le_rfl)
  rw [← div_div]
  gcongr
  exact heabs j

/-- Three points of `Λ` in an increasing order do not fit in a short interval. -/
private theorem le_sub_of_encard_le_two {η a b c : ℝ}
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + η)).encard ≤ 2) (ha : a ∈ Λ) (hb : b ∈ Λ) (hc : c ∈ Λ)
    (hab : a < b) (hbc : b < c) : η ≤ c - a := by
  by_contra! hlt
  obtain ⟨u, hu1, hu2⟩ := exists_between (show c - η < a by linarith)
  have hsub : ({a, b, c} : Set ℝ) ⊆ Λ ∩ Ioo u (u + η) := by
    rintro w (rfl | rfl | rfl)
    · exact ⟨ha, hu2, by linarith⟩
    · exact ⟨hb, by linarith, by linarith⟩
    · exact ⟨hc, by linarith, by linarith⟩
  have := (encard_le_encard hsub).trans (h2 u)
  rw [encard_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩] at this
  exact absurd this (by decide)

/-- If `Λ` is not sampling, there are normalized real functions that are almost constant on
`Λ`. -/
private theorem exists_almost_const (hτ : 0 ≤ τ) (h : ¬ IsSampling τ Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x₀ : ℝ) (G : ℂ → ℂ), MemLip τ G ∧ (∀ x : ℝ, ‖deriv G x‖ ≤ 2) ∧ G 0 = 0 ∧
      deriv G 0 = 1 ∧ (∀ x : ℝ, (G x).im = 0) ∧
      ∀ a ∈ Λ, ∀ b ∈ Λ, ‖G ((a - x₀ : ℝ) : ℂ) - G ((b - x₀ : ℝ) : ℂ)‖ ≤ δ * |a - b| := by
  have hns : ¬ SampWith τ Λ δ⁻¹ := fun hs ↦
    h (isSampling_iff_exists_sampWith.2 ⟨_, (inv_pos.2 hδ).le, hs⟩)
  simp only [SampWith, not_forall, not_le] at hns
  obtain ⟨F, hF, M, hM, hFM, x₁, hx₁⟩ := hns
  set N := (lipNorm F).toReal
  have hNeq : lipNorm F = ENNReal.ofReal N := (ENNReal.ofReal_toReal hF.lipNorm_ne_top).symm
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hFN : ∀ x : ℝ, ‖deriv F x‖ ≤ N := (lipNorm_le_ofReal_iff hN0).1 hNeq.le
  have hMN : δ⁻¹ * M < N := hx₁.trans_le (hFN x₁)
  have hN' : 0 < N := (mul_nonneg (inv_pos.2 hδ).le hM).trans_lt hMN
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, max (N / 2) (δ⁻¹ * M) < ‖deriv F x₀‖ := by
    by_contra! hle
    have h0 : 0 ≤ max (N / 2) (δ⁻¹ * M) := le_max_of_le_left (by positivity)
    have := (lipNorm_le_ofReal_iff h0).2 hle
    rw [hNeq, ENNReal.ofReal_le_ofReal_iff h0] at this
    exact this.not_gt (max_lt (half_lt_self hN') hMN)
  set d := deriv F x₀ with hd
  have hd0 : 0 < ‖d‖ := (le_max_of_le_left (by positivity : (0 : ℝ) ≤ N / 2)).trans_lt hx₀
  have hdne : d ≠ 0 := norm_pos_iff.1 hd0
  have hinv2 : ‖d⁻¹‖ * N ≤ 2 := by
    rw [norm_inv, inv_mul_le_iff₀ hd0]
    linarith [(le_max_left _ _).trans_lt hx₀]
  have hinvM : ‖d⁻¹‖ * M ≤ δ := by
    rw [norm_inv, inv_mul_le_iff₀ hd0]
    have h1 := (le_max_right _ _).trans_lt hx₀
    rw [inv_mul_eq_div, div_lt_iff₀ hδ] at h1
    exact h1.le
  set A : ℂ → ℂ := fun z ↦ d⁻¹ * F z with hA
  set B : ℂ → ℂ := fun z ↦ (starRingEnd ℂ) (A ((starRingEnd ℂ) z)) with hB
  set H : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * (A z + B z) with hH
  have hAmem : MemLip τ A := hF.const_mul _
  have hBmem : MemLip τ B := hAmem.conj_conj
  have hHmem : MemLip τ H := (hAmem.add hBmem).const_mul _
  have hHr : ∀ x : ℝ, H x = ((A x).re : ℂ) := fun x ↦ by
    simp only [hH, hB, Complex.conj_ofReal, Complex.add_conj]
    push_cast
    ring
  have hHd : ∀ x : ℝ, deriv H x = ((deriv A x).re : ℂ) := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ H y) (deriv H x) x := (hHmem.1 x).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ ↦ (A y).re) (deriv A x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hAmem.1 x).hasDerivAt.comp_ofReal
    simp only [hHr] at h1
    exact h1.unique h2.ofReal_comp
  have hAd : ∀ x : ℝ, deriv A x = d⁻¹ * deriv F x := fun x ↦ by
    simp only [hA, deriv_const_mul _ (hF.1 _)]
  set G : ℂ → ℂ := fun z ↦ H (z + x₀) + -H x₀ with hG
  have hGmem : MemLip τ G := by
    have h1 : MemLip τ (fun z ↦ H (z + x₀)) := by
      have := hHmem.comp_affine one_pos x₀
      simpa using this
    exact h1.add (memLip_const hτ _)
  have hGd : ∀ z : ℂ, deriv G z = deriv H (z + x₀) := fun z ↦ by
    simp only [hG, deriv_add_const, deriv_comp_add_const]
  have hGdr : ∀ x : ℝ, deriv G x = ((d⁻¹ * deriv F ((x + x₀ : ℝ) : ℂ)).re : ℂ) := fun x ↦ by
    rw [hGd, ← Complex.ofReal_add, hHd, hAd]
  have hGr : ∀ x : ℝ, G x = (((A ((x + x₀ : ℝ) : ℂ)).re - (A x₀).re : ℝ) : ℂ) := fun x ↦ by
    simp only [hG]
    rw [← Complex.ofReal_add, hHr, hHr]
    push_cast
    ring
  refine ⟨x₀, G, hGmem, fun x ↦ ?_, by simp [hG], ?_, fun x ↦ by rw [hGr, Complex.ofReal_im],
    fun a ha b hb ↦ ?_⟩
  · rw [hGdr, Complex.norm_real]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hFN _) (norm_nonneg _)).trans hinv2
  · have := hGdr 0
    rw [Complex.ofReal_zero, zero_add, ← hd, inv_mul_cancel₀ hdne] at this
    simpa using this
  · rw [hGr, hGr, sub_add_cancel, sub_add_cancel, ← Complex.ofReal_sub, Complex.norm_real,
      sub_sub_sub_cancel_right, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [hA, ← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hFM a ha b hb) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hinvM (abs_nonneg _)

/-! #### Enumeration of `Λ` and passage to the limit -/

/-- A set with at most two points in each short interval is locally finite. -/
private lemma finite_inter_Icc_of_encard_le_two {η : ℝ} (hη : 0 < η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + η)).encard ≤ 2) (x y : ℝ) : (Λ ∩ Icc x y).Finite := by
  have key : ∀ (n : ℕ) (x : ℝ), (Λ ∩ Ico x (x + n * (η / 2))).Finite := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (Λ ∩ Ioo (x + n * (η / 2) - η / 4) (x + n * (η / 2) - η / 4 + η)).Finite :=
        finite_of_encard_le_coe (k := 2) (h2 _)
      refine (ih.union h1).subset fun z hz ↦ ?_
      rcases lt_or_ge z (x + n * (η / 2)) with h | h
      · exact Or.inl ⟨hz.1, hz.2.1, h⟩
      · have h3 := hz.2.2
        push_cast at h3
        exact Or.inr ⟨hz.1, by linarith, by linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (η / 2))
  rw [div_lt_iff₀ (half_pos hη)] at hn
  exact (key n x).subset fun z hz ↦ ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩

/-- A sequence with at most two points in short intervals and a point in every interval of length
`G` has an increasing enumeration. -/
private lemma exists_strictMono_range_eq_of_dense {η G : ℝ} (hη : 0 < η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + η)).encard ≤ 2)
    (hne : ∀ x : ℝ, (Λ ∩ Ioo x (x + G)).Nonempty) : ∃ l : ℤ → ℝ, StrictMono l ∧ range l = Λ :=
  exists_strictMono_range_eq (finite_inter_Icc_of_encard_le_two hη h2)
    (fun ⟨b, hb⟩ ↦ by
      obtain ⟨z, hz, hz1, -⟩ := hne b
      exact (hb hz).not_gt hz1)
    (fun ⟨b, hb⟩ ↦ by
      obtain ⟨z, hz, -, hz2⟩ := hne (b - G)
      rw [sub_add_cancel] at hz2
      exact (hb hz).not_gt hz2)

/-- Each point of the line lies between two consecutive points of the enumeration. -/
private lemma exists_le_lt_succ {G : ℝ} {l : ℤ → ℝ} (hl : StrictMono l)
    (hne : ∀ x : ℝ, (range l ∩ Ioo x (x + G)).Nonempty) (x : ℝ) :
    ∃ k : ℤ, l k ≤ x ∧ x < l (k + 1) := by
  have hex : ∀ y : ℝ, ∃ k, y < l k ∧ l k < y + G := fun y ↦ by
    obtain ⟨_, ⟨k, rfl⟩, hz1, hz2⟩ := hne y
    exact ⟨k, hz1, hz2⟩
  obtain ⟨a, -, ha⟩ := hex (x - G)
  obtain ⟨b, hb, -⟩ := hex x
  rw [sub_add_cancel] at ha
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k ↦ l k ≤ x)
    ⟨b, fun z hz ↦ (hl.lt_iff_lt.1 (hz.trans_lt hb)).le⟩ ⟨a, ha.le⟩
  refine ⟨k, hk, ?_⟩
  by_contra! h
  have := hmax _ h
  omega

/-- If long intervals have at least `D R` points of the sequence, then `m` consecutive gaps have
total length at most `m / D + R₀`. -/
private lemma sub_le_div_add_of_le_encard {D R₀ : ℝ} {l : ℤ → ℝ} (hl : StrictMono l)
    (hD : 0 < D) (hR₀ : 0 < R₀) (hcount : ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ,
      ENNReal.ofReal (D * R) ≤ ((range l ∩ Ioo x (x + R)).encard : ℝ≥0∞)) (j : ℤ) (m : ℕ) :
    l (j + m) - l j ≤ m / D + R₀ := by
  set R := l (j + m) - l j with hR
  have hm : (0 : ℝ) ≤ m / D := by positivity
  rcases le_or_gt R₀ R with hbig | hsmall
  swap
  · linarith
  have h3 := hcount R hbig (l j)
  have h4 : range l ∩ Ioo (l j) (l j + R) ⊆ l '' Ioo j (j + m) := by
    rintro _ ⟨⟨i, rfl⟩, hz1, hz2⟩
    rw [hR, add_sub_cancel] at hz2
    exact ⟨i, ⟨hl.lt_iff_lt.1 hz1, hl.lt_iff_lt.1 hz2⟩, rfl⟩
  have h5 : (range l ∩ Ioo (l j) (l j + R)).encard ≤ (m : ℕ∞) := by
    refine (encard_le_encard h4).trans ((encard_image_le _ _).trans ?_)
    rw [← Finset.coe_Ioo, encard_coe_eq_coe_finsetCard, Int.card_Ioo]
    exact_mod_cast (by omega : (j + m - j - 1).toNat ≤ m)
  have h6 := h3.trans (ENat.toENNReal_le.2 h5)
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), ← le_div_iff₀' hD] at h6
  linarith

/-- Non-decreasing sequences with `s n 0 ≤ 0 < s n 1` and uniformly controlled gaps are bounded in
`n`, for each index. -/
private lemma exists_forall_mem_Icc_of_gap {D C : ℝ} {s : ℕ → ℤ → ℝ} (hs : ∀ n, Monotone (s n))
    (h0 : ∀ n, s n 0 ≤ 0) (h1 : ∀ n, 0 < s n 1)
    (hgap : ∀ n (k : ℤ) (m : ℕ), s n (k + m) - s n k ≤ m / D + C) (k : ℤ) :
    ∃ B : ℝ, ∀ n, s n k ∈ Icc (-B) B := by
  refine ⟨(1 / D + C) + (k.natAbs / D + C), fun n ↦ ?_⟩
  have h00 := h0 n
  have h10 := h1 n
  have h01 : s n 1 - s n 0 ≤ 1 / D + C := by simpa using hgap n 0 1
  have h3 : |s n k - s n 0| ≤ k.natAbs / D + C := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · have := hgap n 0 m
      rw [zero_add] at this
      have h4 := hs n (show (0 : ℤ) ≤ m by omega)
      rw [abs_of_nonneg (sub_nonneg.2 h4)]
      simpa using this
    · have := hgap n (-m) m
      rw [neg_add_cancel] at this
      have h4 := hs n (show -(m : ℤ) ≤ 0 by omega)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h4)]
      simpa using this
  rw [abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]

/-- Countably many bounded real sequences converge along an ultrafilter. -/
private lemma exists_forall_tendsto_of_mem_Icc {ι : Type*} (𝒰 : Ultrafilter ℕ) {s : ℕ → ι → ℝ}
    (hbdd : ∀ k, ∃ B : ℝ, ∀ n, s n k ∈ Icc (-B) B) :
    ∃ t : ι → ℝ, ∀ k, Tendsto (fun n ↦ s n k) 𝒰 (𝓝 (t k)) := by
  suffices ∀ k, ∃ a : ℝ, Tendsto (fun n ↦ s n k) 𝒰 (𝓝 a) by
    choose t ht using this
    exact ⟨t, ht⟩
  intro k
  obtain ⟨B, hB⟩ := hbdd k
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds
    (𝒰.map fun n ↦ s n k) (by
      rw [le_principal_iff]
      exact Filter.mem_map.2 (univ_mem' hB))
  exact ⟨a, ha⟩

/-- Locally uniform convergence along a filter at moving points. -/
private lemma tendsto_apply_ofReal {ι : Type*} {𝒰 : Filter ι} {G : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly G g 𝒰) (hg : Continuous g) {z : ι → ℝ} {w : ℝ}
    (hz : Tendsto z 𝒰 (𝓝 w)) : Tendsto (fun n ↦ G n (z n)) 𝒰 (𝓝 (g w)) :=
  hconv.tendsto_comp hg.continuousAt ((Complex.continuous_ofReal.tendsto w).comp hz)

/-- If the derivative in the real direction of the real parts tends to zero between two points which
merge, then the derivative of the limit vanishes there. -/
private lemma deriv_eq_zero_of_tendsto_merging {ι : Type*} {𝒰 : Filter ι} [𝒰.NeBot]
    {G : ι → ℂ → ℂ} {g : ℂ → ℂ} (hG : ∀ n, Differentiable ℂ (G n)) (hg : Differentiable ℂ g)
    (hconv : TendstoLocallyUniformly (fun n ↦ deriv (G n)) (deriv g) 𝒰)
    (hg' : Continuous (deriv g)) (hreal : ∀ y : ℝ, (g y).im = 0) {a b ε : ι → ℝ} {p : ℝ}
    (ha : Tendsto a 𝒰 (𝓝 p)) (hb : Tendsto b 𝒰 (𝓝 p)) (hε : Tendsto ε 𝒰 (𝓝 0))
    (hab : ∀ n, a n < b n) (hsmall : ∀ n, ‖G n (b n) - G n (a n)‖ ≤ ε n * (b n - a n)) :
    deriv g p = 0 := by
  have hmv : ∀ n, ∃ θ ∈ Ioo (a n) (b n),
      (deriv (G n) θ).re = ((G n (b n)).re - (G n (a n)).re) / (b n - a n) := fun n ↦ by
    have hre : ∀ y : ℝ, HasDerivAt (fun y : ℝ ↦ (G n y).re) (deriv (G n) y).re y := fun y ↦
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hG n y).hasDerivAt.comp_ofReal
    exact exists_hasDerivAt_eq_slope _ _ (hab n)
      (fun y _ ↦ (hre y).continuousAt.continuousWithinAt) (fun y _ ↦ hre y)
  choose θ hθ hθd using hmv
  have hθlim : Tendsto θ 𝒰 (𝓝 p) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb (fun n ↦ (hθ n).1.le) (fun n ↦ (hθ n).2.le)
  have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_apply_ofReal hconv hg' hθlim)
  have h3 : Tendsto (fun n ↦ (deriv (G n) (θ n)).re) 𝒰 (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hε
    have hpos : 0 < b n - a n := sub_pos.2 (hab n)
    rw [hθd, norm_div, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hsmall n)
  have him0 : (deriv g p).im = 0 := by
    have h4 : HasDerivAt (fun y : ℝ ↦ (g y).im) (deriv g p).im p :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ (hg _).hasDerivAt.comp_ofReal
    simp only [hreal] at h4
    exact h4.unique (hasDerivAt_const _ 0)
  exact Complex.ext (tendsto_nhds_unique h1 h3) him0

/-- **Theorem 2, sufficiency.** A union of two separated sequences with `D⁻ > τ/π` is sampling. -/
theorem isSampling_of_lt_lowerDensity (hτ : 0 < τ) {η : ℝ} (hη : 0 < η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + η)).encard ≤ 2)
    (hD : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ) : IsSampling τ Λ := by
  by_contra hns
  have hd0 : 0 ≤ τ / Real.pi := (div_pos hτ Real.pi_pos).le
  obtain ⟨G₀, -, hne⟩ := exists_nonempty_inter_Ioo_of_lowerDensity_pos (pos_of_gt hD)
  obtain ⟨D, hD, R₀, hR₀, hcount⟩ := (lt_lowerDensity_iff hd0).1 hD
  have hD0 : 0 < D := hd0.trans_lt hD
  have hτD : τ < Real.pi * D := by rwa [div_lt_iff₀' Real.pi_pos] at hD
  obtain ⟨l, hl, hrange⟩ := exists_strictMono_range_eq_of_dense hη h2 hne
  subst hrange
  have hlΛ : ∀ k, l k ∈ range l := mem_range_self
  -- the functions, and the translated enumerations
  choose x G hG hG2 hG0 hG1 hGr hGlip using fun n : ℕ ↦
    exists_almost_const hτ.le hns (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  choose κ hκ1 hκ2 using fun n ↦ exists_le_lt_succ hl hne (x n)
  set s : ℕ → ℤ → ℝ := fun n k ↦ l (κ n + k) - x n with hs
  have hsmono : ∀ n, StrictMono (s n) := fun n a b hab ↦ sub_lt_sub_right (hl (by omega)) _
  have hs2 : ∀ n k, η ≤ s n (k + 2) - s n k := fun n k ↦ by
    simp only [hs, sub_sub_sub_cancel_right]
    exact le_sub_of_encard_le_two h2 (hlΛ _) (hlΛ (κ n + k + 1)) (hlΛ _)
      (hl (by omega)) (hl (by omega))
  have hgap : ∀ n (k : ℤ) (m : ℕ), s n (k + m) - s n k ≤ m / D + R₀ := fun n k m ↦ by
    simp only [hs, sub_sub_sub_cancel_right, ← add_assoc]
    exact sub_le_div_add_of_le_encard hl hD0 hR₀ hcount _ m
  -- the limits
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨t, ht⟩ := exists_forall_tendsto_of_mem_Icc 𝒰 (s := s)
    (exists_forall_mem_Icc_of_gap (fun n ↦ (hsmono n).monotone)
      (fun n ↦ by simpa [hs] using hκ1 n) (fun n ↦ by simpa [hs] using hκ2 n) hgap)
  obtain ⟨g, hg, -, hconv, hconv'⟩ := MemLip.exists_tendstoLocallyUniformly 𝒰 hτ.le hG
    (M := 2) (A := 0) hG2 (fun n ↦ by simp [hG0])
  have hreal : ∀ y : ℝ, (g y).im = 0 := fun y ↦ by
    have h1 := (Complex.continuous_im.tendsto _).comp
      (tendsto_apply_ofReal hconv hg.1.continuous (tendsto_const_nhds (x := y)))
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ (hGr n y).symm)
  have hg1 : deriv g 0 = 1 :=
    tendsto_nhds_unique (by simpa using
        tendsto_apply_ofReal hconv' hg.2.1.continuous (tendsto_const_nhds (x := (0 : ℝ))))
      (tendsto_const_nhds.congr fun n ↦ (hG1 n).symm)
  have htmono : Monotone t := fun a b hab ↦
    le_of_tendsto_of_tendsto' (ht a) (ht b) fun n ↦ (hsmono n).monotone hab
  have htsep : ∀ k, t k < t (k + 2) := fun k ↦ by
    have : η ≤ t (k + 2) - t k := ge_of_tendsto' ((ht (k + 2)).sub (ht k)) fun n ↦ hs2 n k
    linarith
  have htgap : ∀ (k : ℤ) (m : ℕ), t (k + m) - t k ≤ m / D + R₀ := fun k m ↦
    le_of_tendsto' ((ht (k + m)).sub (ht k)) fun n ↦ hgap n k m
  have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 𝒰 (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hsmall : ∀ n k, ‖G n (s n (k + 1)) - G n (s n k)‖ ≤
      1 / ((n : ℝ) + 1) * (s n (k + 1) - s n k) := fun n k ↦ by
    have h3 := hGlip n _ (hlΛ (κ n + (k + 1))) _ (hlΛ (κ n + k))
    have h4 : s n (k + 1) - s n k = l (κ n + (k + 1)) - l (κ n + k) :=
      sub_sub_sub_cancel_right _ _ _
    rwa [abs_of_nonneg (sub_nonneg.2 (hl.monotone (by omega))), ← h4] at h3
  have hstep : ∀ k, g (t (k + 1)) = g (t k) := fun k ↦ by
    have h1 := (tendsto_apply_ofReal hconv hg.1.continuous (ht (k + 1))).sub
      (tendsto_apply_ofReal hconv hg.1.continuous (ht k))
    have h3 : Tendsto (fun n ↦ G n (s n (k + 1)) - G n (s n k)) 𝒰 (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ hsmall n k) ?_
      simpa using hzero.mul ((ht (k + 1)).sub (ht k))
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h3)
  have hconst : ∀ k, g (t k) = g (t 0) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih =>
      have := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  have hdouble : ∀ k, t k = t (k + 1) → deriv g (t k) = 0 := fun k hk ↦
    deriv_eq_zero_of_tendsto_merging (fun n ↦ (hG n).1) hg.1 hconv' hg.2.1.continuous hreal
      (ht k) (hk ▸ ht (k + 1)) hzero (fun n ↦ hsmono n (lt_add_one k)) fun n ↦ hsmall n k
  have h0 := deriv_eq_zero_of_const_on hτ.le hτD htmono htsep htgap hg hreal hconst hdouble
  rw [h0] at hg1
  exact zero_ne_one hg1

/-- **Theorem 2** (also Theorem 3), for every type `τ`. -/
theorem isSampling_iff (hτ : 0 < τ) :
    IsSampling τ Λ ↔ ∃ Λ₁ Λ₂ : Set ℝ, Λ₁ ⊆ Λ ∧ Λ₂ ⊆ Λ ∧ IsSeparated Λ₁ ∧ IsSeparated Λ₂ ∧
      Disjoint Λ₁ Λ₂ ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity (Λ₁ ∪ Λ₂) := by
  constructor
  · intro h
    obtain ⟨S, hSΛ, hS2, hD⟩ := h.exists_subset_lt_lowerDensity hτ
    obtain ⟨Λ₁, Λ₂, h1, h2, hdisj, rfl⟩ := exists_separated_union_iff.2 hS2
    exact ⟨Λ₁, Λ₂, subset_union_left.trans hSΛ, subset_union_right.trans hSΛ, h1, h2, hdisj, hD⟩
  · rintro ⟨Λ₁, Λ₂, h1, h2, hs1, hs2, hdisj, hD⟩
    obtain ⟨η, hη, hshort⟩ := exists_separated_union_iff.1 ⟨Λ₁, Λ₂, hs1, hs2, hdisj, rfl⟩
    exact (isSampling_of_lt_lowerDensity hτ hη hshort hD).mono (union_subset h1 h2)

/-- A dilation of a separated set is separated. -/
private theorem IsSeparated.image_const_mul (h : IsSeparated Λ) {r : ℝ} (hr : 0 < r) :
    IsSeparated ((fun x ↦ r * x) '' Λ) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨r * δ, mul_pos hr hδ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [← mul_sub, abs_mul, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (h x hx y hy fun e ↦ hxy (by rw [e])) hr.le

/-- **Corollary 3.** If `Λ` is sampling, so is `(1 + ε) Λ` for some `ε > 0`. -/
theorem IsSampling.exists_isSampling_dilation (hτ : 0 < τ) (h : IsSampling τ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ IsSampling τ ((fun x ↦ (1 + ε) * x) '' Λ) := by
  obtain ⟨Λ₁, Λ₂, h1, h2, hs1, hs2, hdisj, hD⟩ := (isSampling_iff hτ).1 h
  have hd0 : 0 < τ / Real.pi := div_pos hτ Real.pi_pos
  obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hD
  have hb : τ / Real.pi < b := (ENNReal.ofReal_lt_ofReal_iff'.1 hb1).1
  set ε := b / (τ / Real.pi) - 1 with hε
  have hε0 : 0 < ε := by rwa [hε, sub_pos, one_lt_div hd0]
  have hr : 0 < 1 + ε := by linarith
  refine ⟨ε, hε0, ?_⟩
  have hinj : Function.Injective fun x : ℝ ↦ (1 + ε) * x := mul_right_injective₀ hr.ne'
  refine (isSampling_iff hτ).2 ⟨_, _, image_mono h1, image_mono h2, hs1.image_const_mul hr,
    hs2.image_const_mul hr, (disjoint_image_iff hinj).2 hdisj, ?_⟩
  rw [← image_union, lowerDensity_image_const_mul hr,
    ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hr).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hd0.le]
  have : τ / Real.pi * (1 + ε) = b := by
    rw [hε, add_sub_cancel, mul_div_cancel₀ _ hd0.ne']
  rwa [this]

end BandLip
