/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.LogPotential

/-!
# The distributional Laplacian of `|Im z|`

`∫_ℂ |Im z| Δχ(z) = 2 ∫_ℝ χ(x) dx` for a smooth test function `χ`.
-/

open Set Complex MeasureTheory Filter Topology InnerProductSpace
open scoped Laplacian ContDiff

@[expose] public noncomputable section

namespace BandLip.Multiplier

/-- `∫ |y| g''(y) dy = 2 g(0)` for a smooth function `g` with compact support. -/
private theorem integral_abs_mul_deriv_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ∫ y, |y| * deriv (deriv g) y = 2 * g 0 := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hg'' : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.1 hg').2
  have hint : Integrable fun y ↦ |y| * deriv (deriv g) y :=
    (continuous_abs.mul hg''.continuous).integrable_of_hasCompactSupport
      (hc.deriv.deriv.mul_left)
  set F : ℝ → ℝ := fun y ↦ y * deriv g y - g y with hF
  have hd (y : ℝ) : HasDerivAt F (y * deriv (deriv g) y) y := by
    have h1 := (hg.differentiable (by simp) y).hasDerivAt
    have h2 := (hg'.differentiable (by simp) y).hasDerivAt
    exact (((hasDerivAt_id y).mul h2).sub h1).congr_deriv (by simp)
  have hlim : Tendsto F (cocompact ℝ) (𝓝 0) :=
    ((hc.deriv.mul_left (f := id)).sub hc).is_zero_at_infty
  have hF0 : F 0 = -g 0 := by simp [hF]
  have h1 : ∫ y in Ioi (0 : ℝ), |y| * deriv (deriv g) y = 0 - F 0 := by
    have e : EqOn (fun y ↦ |y| * deriv (deriv g) y) (fun y ↦ y * deriv (deriv g) y) (Ioi 0) :=
      fun y hy ↦ by simp only [abs_of_pos (mem_Ioi.1 hy)]
    rw [setIntegral_congr_fun measurableSet_Ioi e]
    exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ ↦ hd y)
      (hint.integrableOn.congr_fun e measurableSet_Ioi) (hlim.mono_left atTop_le_cocompact)
  have h2 : ∫ y in Iic (0 : ℝ), |y| * deriv (deriv g) y = -F 0 - -0 := by
    have e : EqOn (fun y ↦ |y| * deriv (deriv g) y) (fun y ↦ -(y * deriv (deriv g) y))
        (Iic 0) := fun y hy ↦ by simp only [abs_of_nonpos (mem_Iic.1 hy), neg_mul]
    rw [setIntegral_congr_fun measurableSet_Iic e]
    exact integral_Iic_of_hasDerivAt_of_tendsto' (f := fun y ↦ -F y) (fun y _ ↦ (hd y).neg)
      (hint.integrableOn.congr_fun e measurableSet_Iic) (hlim.neg.mono_left atBot_le_cocompact)
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := 0),
    h1, h2, hF0]
  ring

/-- The second derivative of `χ` in the direction `v`. -/
private def dirTwo (χ : ℂ → ℝ) (v z : ℂ) : ℝ := fderiv ℝ (fun w ↦ fderiv ℝ χ w v) z v

/-- A directional derivative of a smooth function is smooth. -/
private theorem contDiff_fderiv_apply_dir {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : ℂ) :
    ContDiff ℝ ∞ fun w ↦ fderiv ℝ χ w v :=
  (hχ.fderiv_right (by simp)).clm_apply contDiff_const

/-- The second directional derivative of a smooth function is continuous. -/
private theorem continuous_dirTwo {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : ℂ) :
    Continuous (dirTwo χ v) :=
  (contDiff_fderiv_apply_dir (contDiff_fderiv_apply_dir hχ v) v).continuous

/-- The second directional derivative keeps the compact support. -/
private theorem hasCompactSupport_dirTwo {χ : ℂ → ℝ} (hc : HasCompactSupport χ) (v : ℂ) :
    HasCompactSupport (dirTwo χ v) :=
  (hc.fderiv_apply ℝ v).fderiv_apply ℝ v

/-- The Laplacian in the plane is the sum of the second derivatives in the directions `1` and `I`.
-/
private theorem laplacian_eq_dirTwo {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (z : ℂ) :
    Δ χ z = dirTwo χ 1 z + dirTwo χ I z := by
  have h (v : ℂ) : iteratedFDeriv ℝ 2 χ z ![v, v] = dirTwo χ v z := by
    rw [iteratedFDeriv_two_apply, dirTwo, fderiv_clm_apply
      ((hχ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const v)]
    simp
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [h]

/-- The derivative along a line is the directional derivative. -/
private theorem deriv_comp_line {f : ℂ → ℝ} (hf : Differentiable ℝ f) (a v : ℂ) :
    deriv (fun t : ℝ ↦ f (a + t * v)) = fun t : ℝ ↦ fderiv ℝ f (a + t * v) v := by
  funext t
  have h : HasDerivAt (fun t : ℝ ↦ a + t * v) v t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const v).const_add a
  exact ((hf _).hasFDerivAt.comp_hasDerivAt t h).deriv

/-- The second derivative along a line is the second directional derivative. -/
private theorem deriv_deriv_comp_line {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (a v : ℂ) :
    deriv (deriv fun t : ℝ ↦ χ (a + t * v)) = fun t : ℝ ↦ dirTwo χ v (a + t * v) := by
  rw [deriv_comp_line (hχ.differentiable (by simp)),
    deriv_comp_line (f := fun w ↦ fderiv ℝ χ w v)
      ((contDiff_fderiv_apply_dir hχ v).differentiable (by simp))]
  rfl

/-- The restriction of a function with compact support to a line has compact support. -/
private theorem hasCompactSupport_comp_line {χ : ℂ → ℝ} (hc : HasCompactSupport χ) (a : ℂ) {v : ℂ}
    (hv : ‖v‖ = 1) : HasCompactSupport fun t : ℝ ↦ χ (a + t * v) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (R + ‖a‖)) fun t ht ↦ ?_
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ ht ?_
  have h1 := hR _ hm
  have h2 : ‖(t : ℂ) * v‖ = |t| := by rw [norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs]
  have h3 := norm_le_add_norm_add ((t : ℂ) * v) a
  rw [add_comm ((t : ℂ) * v)] at h3
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  linarith

/-- Fubini for the plane, in the coordinates `z = x + y I`. -/
private theorem integral_complex_eq_integral_integral {F : ℂ → ℝ} (hF : Integrable F) :
    Integrable (fun p : ℝ × ℝ ↦ F (p.1 + p.2 * I)) (volume.prod volume) ∧
      ∫ z, F z = ∫ p : ℝ × ℝ, F (p.1 + p.2 * I) ∂(volume.prod volume) := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have e : (fun p : ℝ × ℝ ↦ F (p.1 + p.2 * I)) =
      F ∘ Complex.measurableEquivRealProd.symm := by
    funext p
    simp [Complex.measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
  rw [← Measure.volume_eq_prod, e]
  exact ⟨(hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF,
    (hmp.integral_comp' F).symm⟩

/-- **The Laplacian of `|Im z|`** in the sense of distributions. -/
theorem integral_abs_im_mul_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : ∫ z, |z.im| * Δ χ z = 2 * ∫ x : ℝ, χ x := by
  have hint (v : ℂ) : Integrable fun z : ℂ ↦ |z.im| * dirTwo χ v z :=
    ((continuous_abs.comp continuous_im).mul
      (continuous_dirTwo hχ v)).integrable_of_hasCompactSupport
      (hasCompactSupport_dirTwo hc v).mul_left
  have h1 : ∫ z : ℂ, |z.im| * dirTwo χ 1 z = 0 := by
    obtain ⟨hi, e⟩ := integral_complex_eq_integral_integral (hint 1)
    rw [e, integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    set g : ℝ → ℝ := fun t ↦ χ (y * I + t * 1) with hg
    have hgs : ContDiff ℝ ∞ g :=
      hχ.comp (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const))
    have hgc : HasCompactSupport g := hasCompactSupport_comp_line hc _ norm_one
    have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hgs).2
    have e2 (x : ℝ) : |((x : ℂ) + y * I).im| * dirTwo χ 1 (x + y * I) =
        |y| * deriv (deriv g) x := by
      rw [hg, deriv_deriv_comp_line hχ]
      simp [add_comm]
    simp only [e2, Pi.zero_apply]
    rw [integral_const_mul, integral_eq_zero_of_hasDerivAt_of_integrable
      (f := deriv g) (f' := deriv (deriv g))
      (fun x ↦ (hg'.differentiable (by simp) x).hasDerivAt)
      ((contDiff_infty_iff_deriv.1 hg').2.continuous.integrable_of_hasCompactSupport
        hgc.deriv.deriv)
      (hg'.continuous.integrable_of_hasCompactSupport hgc.deriv), mul_zero]
  have h2 : ∫ z : ℂ, |z.im| * dirTwo χ I z = 2 * ∫ x : ℝ, χ x := by
    obtain ⟨hi, e⟩ := integral_complex_eq_integral_integral (hint I)
    rw [e, integral_prod _ hi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    set g : ℝ → ℝ := fun t ↦ χ (x + t * I) with hg
    have hgs : ContDiff ℝ ∞ g :=
      hχ.comp (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const))
    have hgc : HasCompactSupport g := hasCompactSupport_comp_line hc _ norm_I
    have e2 (y : ℝ) : |((x : ℂ) + y * I).im| * dirTwo χ I (x + y * I) =
        |y| * deriv (deriv g) y := by
      rw [hg, deriv_deriv_comp_line hχ]
      simp
    simp only [e2]
    rw [integral_abs_mul_deriv_deriv hgs hgc, hg]
    simp
  have e (z : ℂ) : |z.im| * Δ χ z = |z.im| * dirTwo χ 1 z + |z.im| * dirTwo χ I z := by
    rw [laplacian_eq_dirTwo hχ, mul_add]
  simp_rw [e]
  rw [integral_add (hint 1) (hint I), h1, h2, zero_add]

end BandLip.Multiplier
