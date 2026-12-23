/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.PaleyWiener.Theorem

/-!
# The function `sin w / w` and Bernstein's inequality with the sharp constant

`BandLip.csinc` is the entire function `sin w / w`.

`BandLip.BernsteinPi.norm_deriv_le`: an entire function of exponential type at most `π`, bounded by
`M` on the real line, has `|f'| ≤ π M` there. The proof goes through the Fourier series behind the
interpolation formula of M. Riesz. It is used by `Basic.lean`.

**Provenance.** Lines 1–554 of `PointEvaluation/Variation/Bernstein.lean` of the companion project
`../MR4802989` (same author, Apache-2.0); namespace `PointEval` → `BandLip.BernsteinPi`, and
`csinc` with its lemmas in `BandLip`.
-/

public section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal

namespace BandLip

/-! ### `sin w / w` -/

/-- The entire function `sin w / w`, with the value `1` at `0`. Provenance: `csinc` of
MR4802989, `PointEvaluation/Variation/Bernstein.lean` (Apache-2.0), with the lemmas below. -/
@[expose] noncomputable def csinc : ℂ → ℂ := dslope Complex.sin 0

/-- `sin w / w` is entire. -/
theorem differentiable_csinc : Differentiable ℂ csinc := by
  rw [← differentiableOn_univ, csinc, Complex.differentiableOn_dslope Filter.univ_mem]
  exact Complex.differentiable_sin.differentiableOn

/-- The value of `sin w / w` at `0` is `1`. -/
theorem csinc_zero : csinc 0 = 1 := by
  rw [csinc, dslope_same, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]

/-- On the real line `csinc` is `Real.sinc`. -/
theorem csinc_ofReal (y : ℝ) : csinc y = (Real.sinc y : ℂ) := by
  by_cases hy : y = 0
  · simp [hy, csinc_zero]
  · have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    rw [csinc, dslope_of_ne _ hy', slope_def_field, Real.sinc_of_ne_zero hy]
    simp

/-- `sin w / w` has exponential type at most `1`. -/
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

/-- `|sin x / x| ≤ 1` for real `x`. -/
private lemma norm_csinc_ofReal_le (y : ℝ) : ‖csinc y‖ ≤ 1 := by
  rw [csinc_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sinc_le_one y

namespace BernsteinPi

variable {f : ℂ → ℂ}

/-! ### The Fourier series behind the inequalities of Bernstein, Riesz and Duffin–Schaeffer -/

/-- The Fourier coefficients of `λ ↦ (iλ sin θ - π cos θ) e^{iλθ/π}` on `[-π, π]`. -/
private noncomputable def rieszCoeff (θ : ℝ) (n : ℤ) : ℝ :=
  -(-1) ^ n * Real.pi * Real.sin θ ^ 2 / (θ - Real.pi * n) ^ 2

/-- The function `λ ↦ (iλ sin θ - π cos θ) e^{iλθ/π}`, whose Fourier coefficients are
`rieszCoeff`. -/
private noncomputable def rieszFun (θ lam : ℝ) : ℂ :=
  (Complex.I * lam * Real.sin θ - Real.pi * Real.cos θ) *
    Complex.exp (Complex.I * lam * θ / Real.pi)

/-- No multiple of `π` is equal to `θ ∈ (0, π)`. -/
private lemma theta_sub_ne_zero {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (n : ℤ) :
    θ - Real.pi * n ≠ 0 := by
  intro h
  have := Real.pi_pos
  have : θ = Real.pi * n := by linarith
  have h3 : (0 : ℝ) < n := by
    rcases lt_or_ge (0 : ℝ) n with h | h
    · exact h
    · nlinarith
  have h4 : (n : ℝ) < 1 := by
    by_contra h
    nlinarith
  have h5 : 0 < n := by exact_mod_cast h3
  have h6 : n < 1 := by exact_mod_cast h4
  omega

/-- The integral of `(α x + β) e^{iax}` over `[-π, π]`. -/
private lemma integral_linear_mul_cexp (α β : ℂ) {a : ℝ} (ha : a ≠ 0) :
    ∫ x in (-Real.pi)..Real.pi, (α * x + β) * Complex.exp (Complex.I * a * x) =
      (α / (Complex.I * a) * Real.pi + (β / (Complex.I * a) + α / a ^ 2)) *
          Complex.exp (Complex.I * a * Real.pi) -
        (α / (Complex.I * a) * (-Real.pi) + (β / (Complex.I * a) + α / a ^ 2)) *
          Complex.exp (Complex.I * a * (-Real.pi)) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hI := Complex.I_ne_zero
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦
      (α / (Complex.I * a) * x + (β / (Complex.I * a) + α / a ^ 2)) *
        Complex.exp (Complex.I * a * x))
      ((α * x + β) * Complex.exp (Complex.I * a * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have h2 := ((h1.const_mul (α / (Complex.I * a))).add_const
      (β / (Complex.I * a) + α / a ^ 2)).mul (h1.const_mul (Complex.I * a)).cexp
    refine h2.congr_deriv ?_
    field_simp
    linear_combination α * Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  push_cast
  ring


/-- The period `2π` is positive. -/
private instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The Fourier coefficients of `rieszFun θ` are `rieszCoeff θ`. -/
private lemma fourierCoeff_rieszFun {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (n : ℤ) :
    AddCircle.fourierCoeff (AddCircle.liftIco (2 * Real.pi) (-Real.pi) (rieszFun θ)) n =
      (rieszCoeff θ n : ℂ) := by
  have hpi := Real.pi_pos
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hne := theta_sub_ne_zero h0 h1 n
  set a : ℝ := (θ - Real.pi * n) / Real.pi with ha
  have ha0 : a ≠ 0 := div_ne_zero hne hpi.ne'
  have hint : ∀ x : ℝ, @AddCircle.fourier (2 * Real.pi) (-n) x • rieszFun θ x =
      ((Complex.I * Real.sin θ) * x + (-(Real.pi * Real.cos θ))) *
        Complex.exp (Complex.I * a * x) := by
    intro x
    have he : Complex.exp (Complex.I * a * x) =
        @AddCircle.fourier (2 * Real.pi) (-n) x * Complex.exp (Complex.I * x * θ / Real.pi) := by
      rw [AddCircle.fourier_coe_apply, ← Complex.exp_add, ha]
      congr 1
      push_cast
      field_simp
      ring
    rw [he, rieszFun, smul_eq_mul]
    ring
  rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
  have hab : -Real.pi + 2 * Real.pi - -Real.pi = 2 * Real.pi := by ring
  have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hab, hb]
  rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦
      ((Complex.I * Real.sin θ) * x + (-(Real.pi * Real.cos θ))) *
        Complex.exp (Complex.I * a * x)) (fun x _ ↦ hint x),
    integral_linear_mul_cexp _ _ ha0]
  have haπ : a * Real.pi = θ - n * Real.pi := by rw [ha]; field_simp
  have hcos : Real.cos (a * Real.pi) = (-1) ^ n * Real.cos θ := by
    rw [haπ, Real.cos_sub_int_mul_pi]
  have hsin : Real.sin (a * Real.pi) = (-1) ^ n * Real.sin θ := by
    rw [haπ, Real.sin_sub_int_mul_pi]
  have e1 : Complex.exp (Complex.I * a * Real.pi) =
      (-1) ^ n * (Real.cos θ + Real.sin θ * Complex.I) := by
    rw [show Complex.I * a * Real.pi = ((a * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast
    ring
  have e2 : Complex.exp (Complex.I * a * (-Real.pi)) =
      (-1) ^ n * (Real.cos θ - Real.sin θ * Complex.I) := by
    rw [show Complex.I * a * (-Real.pi) = ((-(a * Real.pi) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, hcos, hsin]
    push_cast
    ring
  have hq : (θ : ℂ) - Real.pi * n = a * Real.pi := by
    rw [ha]; push_cast; field_simp
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  rw [e1, e2, rieszCoeff, Complex.real_smul]
  push_cast
  rw [hq]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_pow_three]
  ring

/-- The value of `rieszFun θ` at `π` is `-π`. -/
private lemma rieszFun_pi (θ : ℝ) : rieszFun θ Real.pi = -Real.pi := by
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h : Complex.I * Real.pi * θ / Real.pi = (θ : ℂ) * Complex.I := by field_simp
  rw [rieszFun, h, Complex.exp_mul_I]
  have h2 := Complex.sin_sq_add_cos_sq (θ : ℂ)
  push_cast
  linear_combination (-(Real.pi : ℂ)) * h2 +
    (Real.pi : ℂ) * Complex.sin θ ^ 2 * Complex.I_sq

/-- The value of `rieszFun θ` at `-π` is `-π`, so it is continuous on the circle. -/
private lemma rieszFun_neg_pi (θ : ℝ) : rieszFun θ (-Real.pi) = -Real.pi := by
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h : Complex.I * ((-Real.pi : ℝ) : ℂ) * θ / Real.pi = (-θ : ℂ) * Complex.I := by
    push_cast; field_simp
  rw [rieszFun, h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have h2 := Complex.sin_sq_add_cos_sq (θ : ℂ)
  push_cast
  linear_combination (-(Real.pi : ℂ)) * h2 +
    (Real.pi : ℂ) * Complex.sin θ ^ 2 * Complex.I_sq

/-- The absolute value of the Fourier coefficients. -/
private lemma norm_rieszCoeff (θ : ℝ) (n : ℤ) :
    ‖(rieszCoeff θ n : ℂ)‖ = Real.pi * Real.sin θ ^ 2 / (θ - Real.pi * n) ^ 2 := by
  rw [Complex.norm_real, rieszCoeff, norm_div, norm_mul, norm_mul, norm_neg, norm_zpow,
    norm_neg, norm_one, one_zpow, one_mul, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]

/-- The Fourier coefficients are summable. -/
private lemma summable_rieszCoeff (θ : ℝ) : Summable fun n : ℤ ↦ (rieszCoeff θ n : ℂ) := by
  have := Real.pi_pos
  refine Summable.of_norm ?_
  have h := (Real.summable_one_div_int_add_rpow (-(θ / Real.pi)) 2).mpr one_lt_two
  refine (h.mul_left (Real.sin θ ^ 2 / Real.pi)).congr fun n ↦ ?_
  rw [norm_rieszCoeff, Real.rpow_two, sq_abs,
    show θ - Real.pi * n = -(Real.pi * ((n : ℝ) + -(θ / Real.pi))) by field_simp; ring]
  rw [neg_sq, mul_pow]
  field_simp

/-- The Fourier series of `rieszFun θ` converges to it on `[-π, π]`. -/
private lemma hasSum_rieszFun {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) {lam : ℝ}
    (hlam : lam ∈ Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℤ ↦ (rieszCoeff θ n : ℂ) * Complex.exp (Complex.I * n * lam))
      (rieszFun θ lam) := by
  have := Real.pi_pos
  have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hper : rieszFun θ (-Real.pi) = rieszFun θ (-Real.pi + 2 * Real.pi) := by
    rw [hb, rieszFun_pi, rieszFun_neg_pi]
  have hc : Continuous (rieszFun θ) := by unfold rieszFun; fun_prop
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) (-Real.pi) (rieszFun θ),
      AddCircle.liftIco_continuous hper hc.continuousOn⟩
  have hF : ∀ n, AddCircle.fourierCoeff F n = (rieszCoeff θ n : ℂ) := fourierCoeff_rieszFun h0 h1
  have hsum : Summable (AddCircle.fourierCoeff F) :=
    (summable_rieszCoeff θ).congr fun n ↦ (hF n).symm
  have hval : F (lam : AddCircle (2 * Real.pi)) = rieszFun θ lam := by
    change AddCircle.liftIco (2 * Real.pi) (-Real.pi) (rieszFun θ) lam = _
    rcases hlam.2.lt_or_eq with h | h
    · exact AddCircle.liftIco_coe_apply ⟨hlam.1, by rw [hb]; exact h⟩
    · have : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = ((-Real.pi : ℝ) : AddCircle _) := by
        exact (congrArg (fun y : ℝ ↦ (y : AddCircle (2 * Real.pi))) hb.symm).trans
          (AddCircle.coe_add_period _ _)
      rw [h, this, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, rieszFun_pi,
        rieszFun_neg_pi]
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hsum (lam : AddCircle (2 * Real.pi))
  rw [hval] at h
  refine h.congr_fun fun n ↦ ?_
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [hF, smul_eq_mul, AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  field_simp

/-- The absolute values of the Fourier coefficients add up to `π`: the series at `λ = π`. -/
private lemma hasSum_norm_rieszCoeff {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    HasSum (fun n : ℤ ↦ ‖(rieszCoeff θ n : ℂ)‖) Real.pi := by
  have := Real.pi_pos
  have h := (hasSum_rieszFun h0 h1 (lam := Real.pi) ⟨by linarith, le_rfl⟩).neg
  rw [rieszFun_pi, neg_neg] at h
  have h' : HasSum (fun n : ℤ ↦ ((‖(rieszCoeff θ n : ℂ)‖ : ℝ) : ℂ)) (Real.pi : ℂ) := by
    refine h.congr_fun fun n ↦ ?_
    have he : Complex.exp (Complex.I * n * Real.pi) = (-1) ^ n := by
      rw [show Complex.I * n * Real.pi = n * (Real.pi * Complex.I) by ring,
        Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_zpow]; simp
    rw [he, norm_rieszCoeff, rieszCoeff]
    push_cast
    linear_combination (-(Real.pi : ℂ) * Complex.sin θ ^ 2 / (θ - Real.pi * n) ^ 2) * hsq
  exact_mod_cast h'

/-- Differentiation under the integral sign in the Paley–Wiener transform, at a real point. -/
private lemma hasDerivAt_paleyWienerFunction {a : ℝ} (ha : 0 ≤ a) {ψ : ℝ → ℂ}
    (hψ : IntervalIntegrable ψ volume (-a) a) (x : ℝ) :
    HasDerivAt (TauCeti.paleyWienerFunction a ψ)
      (∫ s in (-a)..a, ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x)) x := by
  have hle : -a ≤ a := by linarith
  have hexp : ∀ z : ℂ, Continuous fun s : ℝ ↦ Complex.exp (Complex.I * s * z) := by
    intro z; fun_prop
  have hint : ∀ z : ℂ, IntervalIntegrable (fun s : ℝ ↦ ψ s * Complex.exp (Complex.I * s * z))
      volume (-a) a := fun z ↦ hψ.mul_continuousOn (hexp z).continuousOn
  have hi1 : IntervalIntegrable (fun s : ℝ ↦
      ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x)) volume (-a) a := by
    have := hψ.mul_continuousOn
      (g := fun s : ℝ ↦ Complex.I * s * Complex.exp (Complex.I * s * x))
      (by apply Continuous.continuousOn; fun_prop)
    simpa only [mul_assoc] using this
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -a) (b := a) (x₀ := (x : ℂ)) (s := Metric.ball (x : ℂ) 1)
    (F := fun z s ↦ ψ s * Complex.exp (Complex.I * s * z))
    (F' := fun z s ↦ ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * z))
    (bound := fun s ↦ ‖ψ s‖ * (a * Real.exp a))
    (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun z ↦ (hint z).def'.aestronglyMeasurable)
    (hint _)
    hi1.def'.aestronglyMeasurable
    (.of_forall fun s hs z hz ↦ by
      have hs' : |s| ≤ a := by
        rw [uIoc_of_le hle] at hs
        exact abs_le.mpr ⟨hs.1.le, hs.2⟩
      have him : |z.im| ≤ 1 := by
        have h2 := Complex.abs_im_le_norm (z - x)
        rw [Metric.mem_ball, dist_eq_norm] at hz
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
        linarith
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_exp, Real.norm_eq_abs, mul_assoc]
      gcongr
      have hre : (Complex.I * s * z).re = -(s * z.im) := by simp
      rw [hre]
      calc -(s * z.im) ≤ |s * z.im| := neg_le_abs _
        _ = |s| * |z.im| := abs_mul _ _
        _ ≤ a * 1 := by gcongr
        _ = a := mul_one _)
    (hψ.norm.mul_const _)
    (.of_forall fun s _ z _ ↦ by
      have h2 := (((hasDerivAt_id z).const_mul (Complex.I * s)).cexp).const_mul (ψ s)
      refine h2.congr_deriv ?_
      simp only [id_eq]
      ring)
  have hpw : TauCeti.paleyWienerFunction a ψ =
      fun z ↦ ∫ s in (-a)..a, ψ s * Complex.exp (Complex.I * s * z) :=
    funext fun z ↦ TauCeti.paleyWienerFunction_def _ _ _
  rw [hpw]
  exact key.2

/-- The Fourier series identity for `f ∈ PW^2`. -/
private lemma hasSum_rieszCoeff_of_memLp {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (hL : MemLp (fun x : ℝ ↦ f x) 2)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (x : ℝ) :
    HasSum (fun n : ℤ ↦ (rieszCoeff θ n : ℂ) * f ((x + n - θ / Real.pi : ℝ) : ℂ))
      (deriv f x * Real.sin θ - Real.pi * f x * Real.cos θ) := by
  have hpi := Real.pi_pos
  obtain ⟨ψ, hψ, rfl⟩ := ht.exists_paleyWienerFunction hf hpi.le hL
  have hle : -Real.pi ≤ Real.pi := by linarith
  have hψi : IntervalIntegrable ψ volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hψ.integrable one_le_two
  have hexp : ∀ z : ℂ, Continuous fun s : ℝ ↦ Complex.exp (Complex.I * s * z) := by
    intro z; fun_prop
  have hint : ∀ z : ℂ, IntervalIntegrable (fun s : ℝ ↦ ψ s * Complex.exp (Complex.I * s * z))
      volume (-Real.pi) Real.pi := fun z ↦ hψi.mul_continuousOn (hexp z).continuousOn
  have hi1 : IntervalIntegrable (fun s : ℝ ↦
      ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x)) volume (-Real.pi) Real.pi := by
    have := hψi.mul_continuousOn
      (g := fun s : ℝ ↦ Complex.I * s * Complex.exp (Complex.I * s * x))
      (by apply Continuous.continuousOn; fun_prop)
    simpa only [mul_assoc] using this
  have hder := hasDerivAt_paleyWienerFunction hpi.le hψi x
  have hsumn := hasSum_norm_rieszCoeff h0 h1
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := -Real.pi) (b := Real.pi)
    (F := fun (n : ℤ) (s : ℝ) ↦ (rieszCoeff θ n : ℂ) *
      (ψ s * Complex.exp (Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ))))
    (f := fun s ↦ ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x) * Real.sin θ -
      Real.pi * (ψ s * Complex.exp (Complex.I * s * x)) * Real.cos θ)
    (fun n s ↦ ‖(rieszCoeff θ n : ℂ)‖ * ‖ψ s‖)
    (fun n ↦ ((hint _).const_mul _).def'.aestronglyMeasurable)
    (fun n ↦ Filter.Eventually.of_forall fun s _ ↦ by
      rw [norm_mul, norm_mul,
        show Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ) =
          ((s * (x + n - θ / Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
    (Filter.Eventually.of_forall fun s _ ↦ hsumn.summable.mul_right _)
    (by
      simp_rw [tsum_mul_right]
      exact hψi.norm.const_mul _)
    (Filter.Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hle] at hs
      have h := (hasSum_rieszFun h0 h1 (lam := s) ⟨hs.1.le, hs.2⟩).mul_left
        (ψ s * Complex.exp (Complex.I * s * x) *
          Complex.exp (-(Complex.I * s * θ / Real.pi)))
      have hE : Complex.exp (-(Complex.I * s * θ / Real.pi)) *
          Complex.exp (Complex.I * s * θ / Real.pi) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have hval : ψ s * Complex.exp (Complex.I * s * x) *
            Complex.exp (-(Complex.I * s * θ / Real.pi)) * rieszFun θ s =
          ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x) * Real.sin θ -
            Real.pi * (ψ s * Complex.exp (Complex.I * s * x)) * Real.cos θ := by
        unfold rieszFun
        linear_combination (ψ s * Complex.exp (Complex.I * s * x) *
          (Complex.I * s * Real.sin θ - Real.pi * Real.cos θ)) * hE
      rw [hval] at h
      refine h.congr_fun fun n ↦ ?_
      have hsplit : Complex.exp (Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * s * x) *
            Complex.exp (-(Complex.I * s * θ / Real.pi)) * Complex.exp (Complex.I * n * s) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsplit]
      ring)
  have hsum_eq : ∀ n : ℤ, (rieszCoeff θ n : ℂ) *
        TauCeti.paleyWienerFunction Real.pi ψ ((x + n - θ / Real.pi : ℝ) : ℂ) =
      ∫ s in (-Real.pi)..Real.pi, (rieszCoeff θ n : ℂ) *
        (ψ s * Complex.exp (Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ))) := by
    intro n
    rw [intervalIntegral.integral_const_mul, TauCeti.paleyWienerFunction_def]
  have hval : deriv (TauCeti.paleyWienerFunction Real.pi ψ) x * Real.sin θ -
        Real.pi * TauCeti.paleyWienerFunction Real.pi ψ x * Real.cos θ =
      ∫ s in (-Real.pi)..Real.pi,
        (ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x) * Real.sin θ -
          Real.pi * (ψ s * Complex.exp (Complex.I * s * x)) * Real.cos θ) := by
    rw [intervalIntegral.integral_sub (hi1.mul_const _) (((hint x).const_mul _).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, hder.deriv, TauCeti.paleyWienerFunction_def]
  rw [hval]
  exact hswap.congr_fun hsum_eq

/-! ### Reduction of bounded functions to `PW^2` -/

/-- The approximation `f((1 - δ) z) sinc(π δ z)` of a bounded function by functions of `PW^2`. -/
private noncomputable def damp (f : ℂ → ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  f (((1 - δ : ℝ) : ℂ) * z) * csinc (((Real.pi * δ : ℝ) : ℂ) * z)

/-- The approximations `damp f δ` are entire. -/
private lemma differentiable_damp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (δ : ℝ) :
    Differentiable ℂ (damp f δ) :=
  (hf.comp (differentiable_id.const_mul _)).mul
    (differentiable_csinc.comp (differentiable_id.const_mul _))

/-- The approximations `damp f δ` have type at most `π`. -/
private lemma isExpTypeLE_damp {f : ℂ → ℂ} (ht : AnalysisToolkit.IsExpTypeLE Real.pi f)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : AnalysisToolkit.IsExpTypeLE Real.pi (damp f δ) := by
  have h := (ht.comp_const_mul ((1 - δ : ℝ) : ℂ)).mul
    (isExpTypeLE_csinc.comp_const_mul ((Real.pi * δ : ℝ) : ℂ))
  have hπ := Real.pi_pos
  rw [Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg (by positivity)] at h
  exact h.mono (le_of_eq (by ring))

/-- The approximations `damp f δ` have the same bound on `ℝ` as `f`. -/
private lemma norm_damp_le {f : ℂ → ℂ} {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (δ x : ℝ) :
    ‖damp f δ x‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [damp, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  calc _ ≤ M * 1 := mul_le_mul (hM _) (norm_csinc_ofReal_le _) (norm_nonneg _) hM0
    _ = M := mul_one M

/-- The approximations `damp f δ` of a bounded function are in `L²`. -/
private lemma memLp_damp {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {δ : ℝ} (h0 : 0 < δ) :
    MemLp (fun x : ℝ ↦ damp f δ x) 2 := by
  have hπ := Real.pi_pos
  have hc : Continuous fun x : ℝ ↦ damp f δ x :=
    (differentiable_damp hf δ).continuous.comp Complex.continuous_ofReal
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hs : Integrable fun x : ℝ ↦ 2 * M ^ 2 * (1 + (Real.pi * δ * x) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (mul_pos hπ h0).ne').const_mul _
  refine hs.mono' (hc.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set y : ℝ := Real.pi * δ * x with hy
  have hsinc : Real.sinc y ^ 2 * (1 + y ^ 2) ≤ 2 := by
    have h1 : Real.sinc y ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    have h2 : (Real.sinc y * y) ^ 2 ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [Real.sinc_of_ne_zero hy0, div_mul_cancel₀ _ hy0]
        exact Real.sin_sq_le_one y
    nlinarith
  have hn : ‖damp f δ x‖ ≤ M * |Real.sinc y| := by
    rw [damp, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, csinc_ofReal,
      Complex.norm_real, Real.norm_eq_abs, ← hy]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖damp f δ x‖ ^ 2 * (1 + y ^ 2) ≤ (M * |Real.sinc y|) ^ 2 * (1 + y ^ 2) := by gcongr
    _ = M ^ 2 * (Real.sinc y ^ 2 * (1 + y ^ 2)) := by rw [mul_pow, sq_abs]; ring
    _ ≤ M ^ 2 * 2 := by gcongr
    _ = 2 * M ^ 2 := by ring

/-- `damp f δ → f` pointwise as `δ → 0`. -/
private lemma tendsto_damp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Tendsto (fun δ ↦ damp f δ z) (𝓝 0) (𝓝 (f z)) := by
  have hc : Continuous fun δ : ℝ ↦ damp f δ z := by
    unfold damp
    have h1 := hf.continuous
    have h2 := differentiable_csinc.continuous
    fun_prop
  have h := hc.tendsto 0
  simpa [damp, csinc_zero] using h

/-- The derivatives of `damp f δ` tend to `f'` as `δ → 0`. -/
private lemma tendsto_deriv_damp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Tendsto (fun δ ↦ deriv (damp f δ) z) (𝓝 0) (𝓝 (deriv f z)) := by
  have hd : ∀ δ : ℝ, deriv (damp f δ) z =
      deriv f (((1 - δ : ℝ) : ℂ) * z) * ((1 - δ : ℝ) : ℂ) *
          csinc (((Real.pi * δ : ℝ) : ℂ) * z) +
        f (((1 - δ : ℝ) : ℂ) * z) *
          (deriv csinc (((Real.pi * δ : ℝ) : ℂ) * z) * ((Real.pi * δ : ℝ) : ℂ)) := by
    intro δ
    have h1 : ∀ c : ℂ, HasDerivAt (fun w : ℂ ↦ c * w) c z := fun c ↦ by
      simpa using (hasDerivAt_id z).const_mul c
    exact (((hf _).hasDerivAt.comp z (h1 _)).mul
      ((differentiable_csinc _).hasDerivAt.comp z (h1 _))).deriv
  have hc : Continuous fun δ : ℝ ↦ deriv (damp f δ) z := by
    simp_rw [hd]
    have h1 := hf.continuous
    have h2 := differentiable_csinc.continuous
    have h3 : Continuous (deriv f) :=
      continuousOn_univ.mp (hf.differentiableOn.deriv isOpen_univ).continuousOn
    have h4 : Continuous (deriv csinc) :=
      continuousOn_univ.mp (differentiable_csinc.differentiableOn.deriv isOpen_univ).continuousOn
    fun_prop
  have h := hc.tendsto 0
  rw [hd 0] at h
  simpa [csinc_zero] using h

/-- `|f' sin θ - π f cos θ| ≤ π M` on `ℝ`, for `f` of type at most `π` bounded on `ℝ` by `M`. -/
private lemma norm_deriv_mul_sin_sub_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (x : ℝ) :
    ‖deriv f x * Real.sin θ - Real.pi * f x * Real.cos θ‖ ≤ Real.pi * M := by
  have hlim : Tendsto (fun δ ↦ ‖deriv (damp f δ) x * Real.sin θ -
      Real.pi * damp f δ x * Real.cos θ‖) (𝓝[>] 0)
      (𝓝 ‖deriv f x * Real.sin θ - Real.pi * f x * Real.cos θ‖) :=
    ((((tendsto_deriv_damp hf x).mul_const _).sub
      (((tendsto_damp hf x).const_mul _).mul_const _)).norm).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with δ hδ
  have h := hasSum_rieszCoeff_of_memLp (differentiable_damp hf δ)
    (isExpTypeLE_damp ht hδ.1 hδ.2) (memLp_damp hf hM hδ.1) h0 h1 x
  have hs := (hasSum_norm_rieszCoeff h0 h1).mul_right M
  rw [← h.tsum_eq]
  refine tsum_of_norm_bounded hs fun n ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_damp_le hM _ _) (norm_nonneg _)

/-- Bernstein's inequality (7.7), with the sharp constant. -/
theorem norm_deriv_le (hf : Differentiable ℂ f) (ht : AnalysisToolkit.IsExpTypeLE Real.pi f)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) : ‖deriv f x‖ ≤ Real.pi * M := by
  have hπ := Real.pi_pos
  have h := norm_deriv_mul_sin_sub_le hf ht hM (θ := Real.pi / 2) (by positivity)
    (by linarith) x
  simpa using h

end BernsteinPi

end BandLip
