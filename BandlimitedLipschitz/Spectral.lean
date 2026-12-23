/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic
public import AnalysisToolkit.PaleyWiener.Spectrum
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Spectral gaps and the decomposition `f = f₁ + f₂` (Lemmas 2 and 3)

See `blueprint/M12_Spectral.md`.
-/

open Set Filter Topology AnalysisToolkit MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

@[expose] public noncomputable section

namespace BandLip

variable {τ ε : ℝ} {f g : ℂ → ℂ}

/-! ### The Fourier–Laplace integral of a compactly supported function -/

/-- `∫ φ(ξ) e^{-2πizξ} dξ`: on `ℝ` it is `𝓕 φ`, and `z ↦` it at `-z` is `𝓕⁻ φ`. -/
private def laplace (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ ξ : ℝ, φ ξ * Complex.exp (-2 * Real.pi * Complex.I * z * ξ)

/-- Multiplication by the factor that differentiation in `z` produces. -/
private def mulX (φ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I * ξ * φ ξ

/-- `mulX` keeps the smoothness. -/
private lemma contDiff_mulX {n : WithTop ℕ∞} {φ : ℝ → ℂ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (mulX φ) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hφ

/-- The modulus of the exponential in `laplace`. -/
private lemma norm_exp_laplace (z : ℂ) (ξ : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * z * ξ)‖ = Real.exp (2 * Real.pi * z.im * ξ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- The integrand of `laplace` is integrable. -/
private lemma integrable_mul_exp {φ : ℝ → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (z : ℂ) : Integrable fun ξ : ℝ ↦ φ ξ * Complex.exp (-2 * Real.pi * Complex.I * z * ξ) :=
  (hφ.mul (by fun_prop)).integrable_of_hasCompactSupport hs.mul_right

/-- `laplace φ` is entire, with derivative `laplace (mulX φ)`. -/
private lemma hasDerivAt_laplace {φ : ℝ → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (z₀ : ℂ) : HasDerivAt (laplace φ) (laplace (mulX φ) z₀) z₀ := by
  have hm : Continuous (mulX φ) := by unfold mulX; fun_prop
  have hms : HasCompactSupport (mulX φ) := hs.mul_left
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (ξ : ℝ) ↦ φ ξ * Complex.exp (-2 * Real.pi * Complex.I * z * ξ))
    (F' := fun z (ξ : ℝ) ↦ mulX φ ξ * Complex.exp (-2 * Real.pi * Complex.I * z * ξ))
    (bound := fun ξ ↦ ‖mulX φ ξ‖ * Real.exp (2 * Real.pi * (|z₀.im| + 1) * |ξ|))
    (Metric.ball_mem_nhds z₀ one_pos)
    (.of_forall fun z ↦ (integrable_mul_exp hφ hs z).aestronglyMeasurable)
    (integrable_mul_exp hφ hs z₀) (integrable_mul_exp hm hms z₀).aestronglyMeasurable
    (.of_forall fun ξ z hz ↦ ?_) ?_ (.of_forall fun ξ z _ ↦ ?_)).2
  · rw [norm_mul, norm_exp_laplace]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : |z.im| ≤ |z₀.im| + 1 := by
      have h2 := (Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le
      rw [Complex.sub_im] at h2
      linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
    calc 2 * Real.pi * z.im * ξ ≤ |2 * Real.pi * z.im * ξ| := le_abs_self _
      _ = 2 * Real.pi * |z.im| * |ξ| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ 2 * Real.pi * (|z₀.im| + 1) * |ξ| := by gcongr
  · exact (hm.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hms.norm.mul_right
  · have h := (((hasDerivAt_id z).const_mul (-2 * Real.pi * Complex.I)).mul_const
      (ξ : ℂ)).cexp.const_mul (φ ξ)
    simp only [id, mul_one] at h
    exact h.congr_deriv (by unfold mulX; ring)

/-- If `φ` is supported in `[-b, b]`, then `laplace φ` has growth `e^{2πb |Im z|}`. -/
private lemma norm_laplace_le {φ : ℝ → ℂ} {b : ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (h0 : ∀ ξ, b < |ξ| → φ ξ = 0) (z : ℂ) :
    ‖laplace φ z‖ ≤ Real.exp (2 * Real.pi * b * |z.im|) * ∫ ξ, ‖φ ξ‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hφ.norm.integrable_of_hasCompactSupport hs.norm).const_mul _) (.of_forall fun ξ ↦ ?_)
  rcases lt_or_ge b |ξ| with hξ | hξ
  · simp [h0 ξ hξ]
  rw [norm_mul, norm_exp_laplace, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  calc 2 * Real.pi * z.im * ξ ≤ |2 * Real.pi * z.im * ξ| := le_abs_self _
    _ = 2 * Real.pi * |ξ| * |z.im| := by
      rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]; ring
    _ ≤ 2 * Real.pi * b * |z.im| := by gcongr

/-- Integration by parts: `laplace φ' z = 2πiz laplace φ z`. -/
private lemma laplace_deriv {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (z : ℂ) :
    laplace (deriv φ) z = 2 * Real.pi * Complex.I * z * laplace φ z := by
  set e : ℝ → ℂ := fun ξ ↦ Complex.exp (-2 * Real.pi * Complex.I * z * ξ) with he
  have hed : ∀ ξ : ℝ, HasDerivAt e (-2 * Real.pi * Complex.I * z * e ξ) ξ := by
    intro ξ
    have h := ((hasDerivAt_id (ξ : ℂ)).const_mul (-2 * Real.pi * Complex.I * z)).cexp
    simp only [id, mul_one] at h
    exact h.comp_ofReal.congr_deriv (by rw [he]; ring)
  have h1 : Integrable fun ξ ↦ φ ξ * e ξ := integrable_mul_exp hφ.continuous hs z
  have h2 : Integrable fun ξ ↦ deriv φ ξ * e ξ :=
    integrable_mul_exp (hφ.continuous_deriv le_rfl) hs.deriv z
  have h3 : Integrable fun ξ ↦ φ ξ * (-2 * Real.pi * Complex.I * z * e ξ) :=
    (h1.const_mul (-2 * Real.pi * Complex.I * z)).congr (.of_forall fun ξ ↦ by ring)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (v := e)
    (fun ξ _ ↦ (hφ.differentiable one_ne_zero ξ).hasDerivAt) (fun ξ _ ↦ hed ξ) h3 h2 h1
  have h4 : ∫ ξ, φ ξ * (-2 * Real.pi * Complex.I * z * e ξ) =
      -2 * Real.pi * Complex.I * z * ∫ ξ, φ ξ * e ξ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ ↦ by ring)
  rw [h4] at h
  change ∫ ξ, deriv φ ξ * e ξ = 2 * Real.pi * Complex.I * z * ∫ ξ, φ ξ * e ξ
  linear_combination h

/-- The derivative of a function supported in `[-b, b]` is supported there too. -/
private lemma deriv_eq_zero_of_abs {φ : ℝ → ℂ} {b : ℝ} (h0 : ∀ ξ, b < |ξ| → φ ξ = 0) (ξ : ℝ)
    (hξ : b < |ξ|) : deriv φ ξ = 0 := by
  have hU : IsOpen {x : ℝ | b < |x|} := isOpen_lt continuous_const continuous_abs
  have h : φ =ᶠ[𝓝 ξ] fun _ ↦ 0 := (hU.eventually_mem hξ).mono h0
  rw [h.deriv_eq, deriv_const]

/-- The estimate of the kernel: exponential growth `2πb` and quadratic decay along `ℝ`. -/
private lemma exists_norm_laplace_le {φ : ℝ → ℂ} {b : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) (h0 : ∀ ξ, b < |ξ| → φ ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖laplace φ z‖ ≤ C * Real.exp (2 * Real.pi * b * |z.im|) * (1 + z.re ^ 2)⁻¹ := by
  have hφ1 : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (n := 1) hφ
  refine ⟨(∫ ξ, ‖φ ξ‖) + ∫ ξ, ‖deriv (deriv φ) ξ‖, by positivity, fun z ↦ ?_⟩
  set E := Real.exp (2 * Real.pi * b * |z.im|)
  have h1 : ‖laplace φ z‖ ≤ E * ∫ ξ, ‖φ ξ‖ := norm_laplace_le hφ.continuous hs h0 z
  have h2 : ‖laplace (deriv (deriv φ)) z‖ ≤ E * ∫ ξ, ‖deriv (deriv φ) ξ‖ :=
    norm_laplace_le (hφ1.continuous_deriv le_rfl) hs.deriv.deriv
      (deriv_eq_zero_of_abs (deriv_eq_zero_of_abs h0)) z
  rw [laplace_deriv hφ1 hs.deriv, laplace_deriv (hφ.of_le one_le_two) hs, ← mul_assoc,
    norm_mul, norm_mul] at h2
  have h3 : ‖z‖ ^ 2 ≤ ‖2 * Real.pi * Complex.I * z‖ * ‖2 * Real.pi * Complex.I * z‖ := by
    have h4 : ‖z‖ ≤ ‖2 * Real.pi * Complex.I * z‖ := by
      rw [norm_mul]
      refine le_mul_of_one_le_left (norm_nonneg z) ?_
      simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
    rw [sq]
    exact mul_le_mul h4 h4 (norm_nonneg _) (norm_nonneg _)
  have h5 : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h6 := mul_le_mul_of_nonneg_right (h5.trans h3) (norm_nonneg (laplace φ z))
  linear_combination h1 + h2 + h6

/-- A translate of `(1 + t²)⁻¹` is integrable. -/
private lemma integrable_inv_one_add_sub_sq (x : ℝ) :
    Integrable fun t : ℝ ↦ (1 + (x - t) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_sub_left x

/-- The convolution of a bounded function with the kernel is in `B_{2πb}`. -/
private lemma memBernstein_integral_laplace {φ : ℝ → ℂ} {h : ℝ → ℂ} {b M : ℝ} (hb : 0 ≤ b)
    (hφ : ContDiff ℝ 3 φ) (hs : HasCompactSupport φ) (h0 : ∀ ξ, b < |ξ| → φ ξ = 0)
    (hh : Continuous h) (hM : ∀ t, ‖h t‖ ≤ M) :
    MemBernstein (2 * Real.pi * b) fun z ↦ ∫ t : ℝ, h t * laplace φ (z - t) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hm2 : ContDiff ℝ 2 (mulX φ) := contDiff_mulX hφ2
  have hms : HasCompactSupport (mulX φ) := hs.mul_left
  have hm0 : ∀ ξ, b < |ξ| → mulX φ ξ = 0 := fun ξ hξ ↦ by simp [mulX, h0 ξ hξ]
  obtain ⟨C, hC0, hC⟩ := exists_norm_laplace_le hφ2 hs h0
  obtain ⟨D, hD0, hD⟩ := exists_norm_laplace_le hm2 hms hm0
  have hcont : ∀ ψ : ℝ → ℂ, Continuous ψ → HasCompactSupport ψ → ∀ z : ℂ,
      Continuous fun t : ℝ ↦ h t * laplace ψ (z - t) := fun ψ hψ hψs z ↦
    hh.mul ((continuous_iff_continuousAt.2 fun w ↦
      (hasDerivAt_laplace hψ hψs w).continuousAt).comp (by fun_prop))
  have hbound : ∀ (ψ : ℝ → ℂ) (A : ℝ), 0 ≤ A → (∀ z : ℂ,
      ‖laplace ψ z‖ ≤ A * Real.exp (2 * Real.pi * b * |z.im|) * (1 + z.re ^ 2)⁻¹) →
      ∀ (z : ℂ) (t : ℝ), ‖h t * laplace ψ (z - t)‖ ≤
        M * (A * Real.exp (2 * Real.pi * b * |z.im|)) * (1 + (z.re - t) ^ 2)⁻¹ := by
    intro ψ A _ hψ z t
    rw [norm_mul, mul_assoc M]
    refine mul_le_mul (hM t) ?_ (norm_nonneg _) hM0
    simpa using hψ (z - t)
  have hint : ∀ z : ℂ, Integrable fun t : ℝ ↦ h t * laplace φ (z - t) := fun z ↦
    ((integrable_inv_one_add_sub_sq z.re).const_mul _).mono'
      (hcont φ hφ.continuous hs z).aestronglyMeasurable (.of_forall (hbound φ C hC0 hC z))
  have hd : Differentiable ℂ fun z ↦ ∫ t : ℝ, h t * laplace φ (z - t) := by
    intro z₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun z (t : ℝ) ↦ h t * laplace φ (z - t))
      (F' := fun z (t : ℝ) ↦ h t * laplace (mulX φ) (z - t))
      (bound := fun t ↦ M * (D * Real.exp (2 * Real.pi * b * (|z₀.im| + 1))) *
        (3 * (1 + (z₀.re - t) ^ 2)⁻¹))
      (Metric.ball_mem_nhds z₀ one_pos)
      (.of_forall fun z ↦ (hcont φ hφ.continuous hs z).aestronglyMeasurable)
      (hint z₀) (hcont _ hm2.continuous hms z₀).aestronglyMeasurable
      (.of_forall fun t z hz ↦ ?_)
      (((integrable_inv_one_add_sub_sq z₀.re).const_mul 3).const_mul _)
      (.of_forall fun t z _ ↦ ?_)).2.differentiableAt
    · have hz' : ‖z - z₀‖ ≤ 1 := (mem_ball_iff_norm.1 hz).le
      have him : |z.im| ≤ |z₀.im| + 1 := by
        have h2 := (Complex.abs_im_le_norm (z - z₀)).trans hz'
        rw [Complex.sub_im] at h2
        linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
      have hre : |z.re - z₀.re| ≤ 1 := by
        simpa using (Complex.abs_re_le_norm (z - z₀)).trans hz'
      have hsq : (1 + (z.re - t) ^ 2)⁻¹ ≤ 3 * (1 + (z₀.re - t) ^ 2)⁻¹ := by
        have h1 : (z.re - z₀.re) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hre
        have h2 : 1 + (z₀.re - t) ^ 2 ≤ 3 * (1 + (z.re - t) ^ 2) := by
          nlinarith [sq_nonneg (z₀.re - t - 2 * (z.re - t))]
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
          mul_comm]
        exact h2
      refine (hbound _ D hD0 hD z t).trans ?_
      gcongr
    · have h1 := (hasDerivAt_laplace hφ.continuous hs (z - t)).comp z
        ((hasDerivAt_id z).sub_const (t : ℂ))
      rw [mul_one] at h1
      exact h1.const_mul (h t)
  have hnorm : ∀ z : ℂ, ‖∫ t : ℝ, h t * laplace φ (z - t)‖ ≤
      M * C * Real.pi * Real.exp (2 * Real.pi * b * |z.im|) := by
    intro z
    refine (norm_integral_le_of_norm_le ((integrable_inv_one_add_sub_sq z.re).const_mul _)
      (.of_forall (hbound φ C hC0 hC z))).trans_eq ?_
    rw [integral_const_mul, integral_sub_left_eq_self (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) volume z.re,
      integral_univ_inv_one_add_sq]
    ring
  refine ⟨hd, isExpTypeLE_of_norm_le_im (by positivity) hnorm, M * C * Real.pi, fun x ↦ ?_⟩
  simpa using hnorm x

/-- The Fourier transform of a Schwartz function as a value of `laplace`. -/
private lemma fourier_eq_laplace (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (𝓕 φ : 𝓢(ℝ, ℂ)) t = laplace φ t := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The inverse Fourier transform of a Schwartz function as a value of `laplace`. -/
private lemma fourierInv_eq_laplace (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (𝓕⁻ φ : 𝓢(ℝ, ℂ)) t = laplace φ (-t) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe,
    fourier_eq_laplace, Complex.ofReal_neg]

/-! ### Functions of linear growth -/

/-- A function of `B¹_τ` is Lipschitz on `ℝ`, with the bound of its derivative. -/
private lemma MemLip.exists_lipschitz (hf : MemLip τ f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x : ℝ, ‖deriv f x‖ ≤ M) ∧ ∀ x y : ℝ, ‖f x - f y‖ ≤ M * |x - y| := by
  obtain ⟨M, hM⟩ := hf.2.2.2
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM, hf.norm_sub_le hM⟩

/-- A Schwartz function times a continuous function of linear growth is integrable. -/
private lemma integrable_schwartz_mul (ψ : 𝓢(ℝ, ℂ)) {h : ℝ → ℂ} (hh : Continuous h) {A B : ℝ}
    (hle : ∀ x, ‖h x‖ ≤ A + B * |x|) : Integrable fun x ↦ ψ x * h x := by
  have h1 : Integrable fun x ↦ A * ‖ψ x‖ + B * (‖x‖ ^ 1 * ‖ψ x‖) :=
    (ψ.integrable.norm.const_mul A).add ((ψ.integrable_pow_mul volume 1).const_mul B)
  refine h1.mono' (ψ.continuous.mul hh).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_mul, pow_one, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hle x) (norm_nonneg _)).trans_eq (by ring)

/-- The integrand of a convolution of a Schwartz function with a function of `B¹_τ`. -/
private lemma MemLip.integrable_schwartz_mul_sub (hf : MemLip τ f) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable fun t : ℝ ↦ ψ t * f (x - t : ℝ) := by
  obtain ⟨M, -, -, hL⟩ := hf.exists_lipschitz
  refine integrable_schwartz_mul ψ
    (hf.1.continuous.comp (by fun_prop)) (A := ‖f x‖) (B := M) fun t ↦ ?_
  have h := hL (x - t : ℝ) x
  rw [sub_sub_cancel_left, abs_neg] at h
  linarith [norm_le_norm_add_norm_sub' (f (x - t : ℝ)) (f x)]

/-- `f ⋆ ψ - (∫ ψ) f` is bounded by the first moment of `ψ`. -/
private lemma MemLip.exists_norm_integral_sub_le (hf : MemLip τ f) (ψ : 𝓢(ℝ, ℂ))
    (hψ : ∫ t, ψ t = 1) : ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ x : ℝ,
      ‖(∫ t : ℝ, ψ t * f (x - t / R : ℝ)) - f x‖ ≤ C / R := by
  obtain ⟨M, -, -, hL⟩ := hf.exists_lipschitz
  refine ⟨M * ∫ t, ‖t‖ ^ 1 * ‖ψ t‖, fun R hR x ↦ ?_⟩
  have hle : ∀ t : ℝ, ‖f (x - t / R : ℝ) - f x‖ ≤ M / R * |t| := by
    intro t
    have h := hL (x - t / R) x
    rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hR] at h
    exact h.trans_eq (by ring)
  have hi : Integrable fun t : ℝ ↦ ψ t * f (x - t / R : ℝ) := by
    refine integrable_schwartz_mul ψ
      (hf.1.continuous.comp (by fun_prop)) (A := ‖f x‖) (B := M / R) fun t ↦ ?_
    linarith [hle t, norm_le_norm_add_norm_sub' (f (x - t / R : ℝ)) (f x)]
  have h1 : (∫ t : ℝ, ψ t * f (x - t / R : ℝ)) - f x =
      ∫ t : ℝ, ψ t * (f (x - t / R : ℝ) - f x) := by
    simp only [mul_sub]
    rw [integral_sub hi (ψ.integrable.mul_const _), integral_mul_const, hψ, one_mul]
  rw [h1, mul_div_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ψ.integrable_pow_mul volume 1).const_mul _)
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, pow_one, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hle t) (norm_nonneg _)).trans_eq (by ring)

/-! ### Cut-off functions and division by the variable -/

/-- A smooth function equal to `1` on `[-r, r]` and to `0` outside `(-R, R)`. -/
private lemma exists_cutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ c : 𝓢(ℝ, ℂ), HasCompactSupport c ∧ (∀ ξ, |ξ| ≤ r → c ξ = 1) ∧ ∀ ξ, R ≤ |ξ| → c ξ = 0 := by
  let c : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  have hs : HasCompactSupport fun ξ ↦ (c ξ : ℂ) :=
    c.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp c.contDiff), hs, fun ξ hξ ↦ ?_,
    fun ξ hξ ↦ ?_⟩
  · change (c ξ : ℂ) = 1
    rw [c.one_of_mem_closedBall (by simpa [c] using hξ), Complex.ofReal_one]
  · change (c ξ : ℂ) = 0
    rw [c.zero_of_le_dist (by simpa [c] using hξ), Complex.ofReal_zero]

/-- A Schwartz function that vanishes near `0` can be divided by `-2πiξ`. -/
private lemma exists_mulX_eq (η : 𝓢(ℝ, ℂ)) (hη : (0 : ℝ) ∉ tsupport η) :
    ∃ θ : 𝓢(ℝ, ℂ), (∀ ξ, mulX θ ξ = η ξ) ∧ tsupport θ ⊆ tsupport η := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport η).isOpen_compl 0 hη
  obtain ⟨c, hcs, hc1, hc2⟩ :=
    exists_cutoff (r := δ / 4) (R := δ / 2) (by positivity) (by linarith)
  set q : ℝ → ℂ := fun ξ ↦ (1 - c ξ) * (-2 * Real.pi * Complex.I * ξ)⁻¹ with hq
  have hq0 : q =ᶠ[𝓝 0] fun _ ↦ 0 := by
    have hU : IsOpen {x : ℝ | |x| < δ / 4} := isOpen_lt continuous_abs continuous_const
    have h0 : |(0 : ℝ)| < δ / 4 := by rw [abs_zero]; positivity
    refine (hU.eventually_mem h0).mono fun x hx ↦ ?_
    simp [hq, hc1 x (le_of_lt hx)]
  have hqd : ContDiff ℝ (⊤ : ℕ∞) q := by
    refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · exact contDiffAt_const.congr_of_eventuallyEq hq0
    refine (contDiffAt_const.sub (c.smooth _).contDiffAt).mul
      ((contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).inv ?_)
    simp [Real.pi_ne_zero, hξ]
  have hqt : q.HasTemperateGrowth := by
    refine ⟨hqd, fun n ↦ ⟨0, ?_⟩⟩
    obtain ⟨R, hR⟩ := (hcs.isCompact.isBounded).subset_closedBall 0
    set R' := max R 1
    have hcont : Continuous (iteratedFDeriv ℝ n q) :=
      hqd.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) R').exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C (‖(-2 * Real.pi * Complex.I : ℂ)⁻¹‖ * n.factorial), fun ξ ↦ ?_⟩
    rw [pow_zero, mul_one]
    by_cases hξ : ξ ∈ Metric.closedBall (0 : ℝ) R'
    · exact (hC ξ hξ).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at hξ
    have h1 : 1 < |ξ| := (le_max_right R 1).trans_lt hξ
    have hev : q =ᶠ[𝓝 ξ] fun x : ℝ ↦
        (-2 * Real.pi * Complex.I : ℂ)⁻¹ * ((x⁻¹ : ℝ) : ℂ) := by
      have hU : IsOpen {x : ℝ | R' < |x|} := isOpen_lt continuous_const continuous_abs
      refine (hU.eventually_mem hξ).mono fun x (hx : R' < |x|) ↦ ?_
      have hcx : c x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
        have h2 := hR h
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
        exact absurd hx (not_lt.2 (h2.trans (le_max_left _ _)))
      simp only [hq, hcx, sub_zero, one_mul, mul_inv, Complex.ofReal_inv]
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      rw [abs_zero] at h1
      exact absurd h1 (by norm_num)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq,
      iteratedDeriv_const_mul_field, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h3 : iteratedDeriv n (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) ξ =
        ((iteratedDeriv n (fun x : ℝ ↦ x⁻¹) ξ : ℝ) : ℂ) := by
      have h4 := Complex.ofRealCLM.iteratedFDeriv_comp_left (f := fun x : ℝ ↦ x⁻¹) (x := ξ)
        (contDiffAt_inv ℝ hξ0 (n := n)) le_rfl
      simp only [iteratedDeriv_eq_iteratedFDeriv]
      exact congrArg (fun L ↦ L fun _ ↦ (1 : ℝ)) h4
    rw [h3, Complex.norm_real, iteratedDeriv_eq_iterate, iter_deriv_inv, norm_mul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast, norm_zpow,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (zpow_le_one_of_nonpos₀ h1.le (by omega))
  refine ⟨SchwartzMap.smulLeftCLM ℂ q η, fun ξ ↦ ?_, ?_⟩
  · rw [mulX, SchwartzMap.smulLeftCLM_apply_apply hqt, smul_eq_mul]
    by_cases hξ : η ξ = 0
    · simp [hξ]
    have h1 : δ ≤ |ξ| := by
      by_contra h
      exact hball (by simpa using not_le.1 h) (subset_tsupport η hξ)
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      rw [abs_zero] at h1
      exact absurd hδ (not_lt.2 h1)
    have hc0 : c ξ = 0 := hc2 ξ (by linarith)
    have h2 : (-2 * Real.pi * Complex.I * ξ : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hξ0]
    simp only [hq, hc0, sub_zero, one_mul, mul_inv_cancel_left₀ h2]
  · exact (SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans inter_subset_left

/-- The convolution of `g ∈ B_τ` with a Schwartz function `𝓕 φ`, `φ` supported in
`[-b, b]`, is the restriction of a function of `B_{2πb}`. -/
theorem MemBernstein.exists_convolution (hg : MemBernstein τ g) (φ : 𝓢(ℝ, ℂ)) {b : ℝ}
    (hb : 0 ≤ b) (hφ : tsupport φ ⊆ Icc (-b) b) :
    ∃ G : ℂ → ℂ, MemBernstein (2 * Real.pi * b) G ∧
      ∀ x : ℝ, G x = ∫ t : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) t * g (x - t : ℝ) := by
  obtain ⟨M, hM⟩ := hg.2.2
  have hs : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hφ
  have h0 : ∀ ξ, b < |ξ| → φ ξ = 0 := fun ξ hξ ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ not_le.2 hξ (abs_le.2 (hφ h))
  refine ⟨_, memBernstein_integral_laplace (h := fun t : ℝ ↦ g t) hb (φ.smooth 3) hs h0
    (hg.1.continuous.comp Complex.continuous_ofReal) hM, fun x ↦ ?_⟩
  rw [← integral_sub_left_eq_self (fun t : ℝ ↦ (𝓕 φ : 𝓢(ℝ, ℂ)) t * g (x - t : ℝ)) volume x]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, fourier_eq_laplace, mul_comm, Complex.ofReal_sub]

/-- A function of `B¹_τ` has spectrum in the band `|ξ| ≤ τ/(2π)`. -/
theorem MemLip.integral_fourier_mul_eq_zero (hτ : 0 ≤ τ) (hf : MemLip τ f) (η : 𝓢(ℝ, ℂ))
    (hη : tsupport η ⊆ (Metric.closedBall 0 (τ / (2 * Real.pi)))ᶜ) :
    ∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) x * f x = 0 := by
  have h0 : (0 : ℝ) ∉ tsupport η := fun h ↦
    hη h (Metric.mem_closedBall_self (div_nonneg hτ Real.two_pi_pos.le))
  obtain ⟨θ, hθ, hθs⟩ := exists_mulX_eq η h0
  have hd : ∀ x : ℝ, HasDerivAt (fun x ↦ (𝓕 θ : 𝓢(ℝ, ℂ)) x) ((𝓕 η : 𝓢(ℝ, ℂ)) x) x := by
    intro x
    have h1 : (fun ξ : ℝ ↦ (-2 * Real.pi * Complex.I * ξ) • θ ξ) = η := by
      funext ξ
      rw [smul_eq_mul]
      exact hθ ξ
    have h2 : Integrable fun ξ : ℝ ↦ ξ • θ ξ := by
      refine (θ.integrable_pow_mul volume 1).mono'
        (continuous_id.smul θ.continuous).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
      rw [norm_smul, pow_one]
    have h := Real.hasDerivAt_fourier θ.integrable h2 x
    rwa [h1] at h
  obtain ⟨M, -, hM, hL⟩ := hf.exists_lipschitz
  have hfc : Continuous fun x : ℝ ↦ f x := hf.1.continuous.comp Complex.continuous_ofReal
  have hgrow : ∀ x : ℝ, ‖f x‖ ≤ ‖f 0‖ + M * |x| := by
    intro x
    have h := hL x 0
    rw [sub_zero, Complex.ofReal_zero] at h
    linarith [norm_le_norm_add_norm_sub' (f x) (f 0)]
  have hf' : Continuous fun x : ℝ ↦ deriv f x :=
    hf.2.1.continuous.comp Complex.continuous_ofReal
  have h1 : Integrable fun x : ℝ ↦ (𝓕 θ : 𝓢(ℝ, ℂ)) x * deriv f x :=
    integrable_schwartz_mul _ hf' (A := M) (B := 0) fun x ↦ by simpa using hM x
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x ↦ (𝓕 θ : 𝓢(ℝ, ℂ)) x) (v := fun x : ℝ ↦ f x) (fun x _ ↦ hd x)
    (fun x _ ↦ (hf.1 x).hasDerivAt.comp_ofReal) h1
    (integrable_schwartz_mul _ hfc hgrow) (integrable_schwartz_mul _ hfc hgrow)
  have h2 := IsExpTypeLE.integral_fourier_smul_eq_zero hf.2.2.1 hf.2.1 hf.2.2.2 θ
    (hθs.trans hη)
  simp only [smul_eq_mul] at h2
  rw [h2] at h
  exact neg_eq_zero.1 h.symm

/-- `∫ f (x - t) 𝓕⁻ η (t) dt` is the pairing of `f` with the Fourier transform of the modulation
`e^{2πixξ} η`, which has the support of `η`. -/
private lemma exists_modulation (η : 𝓢(ℝ, ℂ)) (hη : HasCompactSupport η) (x : ℝ) :
    ∃ η' : 𝓢(ℝ, ℂ), tsupport η' ⊆ tsupport η ∧
      ∫ t : ℝ, (𝓕⁻ η : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) = ∫ s : ℝ, (𝓕 η' : 𝓢(ℝ, ℂ)) s * f s := by
  set e : ℝ → ℂ := fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * x * ξ) with he
  have hs : HasCompactSupport fun ξ ↦ e ξ * η ξ := hη.mul_left
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun ξ ↦ e ξ * η ξ :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul (η.smooth _)
  refine ⟨hs.toSchwartzMap hd, closure_mono fun ξ hξ ↦ right_ne_zero_of_mul hξ, ?_⟩
  rw [← integral_sub_left_eq_self (fun t : ℝ ↦ (𝓕⁻ η : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ)) volume x]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, fourierInv_eq_laplace, fourier_eq_laplace]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  change η ξ * _ = (e ξ * η ξ) * _
  have h1 : Complex.exp (-2 * Real.pi * Complex.I * (-((x - s : ℝ) : ℂ)) * ξ) =
      e ξ * Complex.exp (-2 * Real.pi * Complex.I * s * ξ) := by
    rw [he, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1]
  ring

/-- Dilation: if `χR ξ = χ (ξ / R)`, then pairing `g` with `𝓕⁻ χR` is pairing `g (· / R)` with
`𝓕⁻ χ`. -/
private lemma integral_fourierInv_mul_dilate {χ χR : 𝓢(ℝ, ℂ)} {R : ℝ} (hR : 0 < R)
    (h : ∀ ξ, χR ξ = χ (ξ / R)) (g : ℝ → ℂ) :
    ∫ t : ℝ, (𝓕⁻ χR : 𝓢(ℝ, ℂ)) t * g t = ∫ t : ℝ, (𝓕⁻ χ : 𝓢(ℝ, ℂ)) t * g (t / R) := by
  have hscale : ∀ t : ℝ, (𝓕⁻ χR : 𝓢(ℝ, ℂ)) t = R * (𝓕⁻ χ : 𝓢(ℝ, ℂ)) (R * t) := by
    intro t
    rw [fourierInv_eq_laplace, fourierInv_eq_laplace, laplace, laplace,
      ← abs_of_pos hR, ← Complex.real_smul, ← Measure.integral_comp_div, abs_of_pos hR]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    dsimp only
    rw [h]
    congr 2
    push_cast
    field_simp
  set F : ℝ → ℂ := fun s ↦ (𝓕⁻ χ : 𝓢(ℝ, ℂ)) s * g (s / R) with hF
  have h1 : ∀ t : ℝ, (𝓕⁻ χR : 𝓢(ℝ, ℂ)) t * g t = R * F (R * t) := by
    intro t
    simp only [hF, hscale, mul_div_cancel_left₀ t hR.ne', mul_assoc]
  rw [integral_congr_ae (.of_forall h1), integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.2 hR), Complex.real_smul, Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hR.ne')]

/-- The pairing of `f` with `𝓕⁻ η` vanishes if `η` is supported in the spectral gap of `f`. -/
private lemma integral_fourierInv_mul_eq_zero_of_gap (h : HasSpectralGap f ε) (η : 𝓢(ℝ, ℂ))
    (hηs : HasCompactSupport η) (hη : tsupport η ⊆ Ioo (-ε) ε) (x : ℝ) :
    ∫ t : ℝ, (𝓕⁻ η : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) = 0 := by
  obtain ⟨η', hη', heq⟩ := exists_modulation (f := f) η hηs x
  rw [heq]
  exact h η' (hη'.trans hη)

/-- The pairing of `f ∈ B¹_τ` with `𝓕⁻ η` vanishes if `η` is supported off the band. -/
private lemma MemLip.integral_fourierInv_mul_eq_zero (hτ : 0 ≤ τ) (hf : MemLip τ f) (η : 𝓢(ℝ, ℂ))
    (hηs : HasCompactSupport η) (hη : tsupport η ⊆ (Metric.closedBall 0 (τ / (2 * Real.pi)))ᶜ)
    (x : ℝ) : ∫ t : ℝ, (𝓕⁻ η : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) = 0 := by
  obtain ⟨η', hη', heq⟩ := exists_modulation (f := f) η hηs x
  rw [heq]
  exact hf.integral_fourier_mul_eq_zero hτ η' (hη'.trans hη)

/-- The reproducing formula of Lemma 3: a function of `B¹_τ` with a spectral gap at the origin is
its own convolution with `𝓕⁻ ψ`, where `ψ` is a cut-off that vanishes near `0`. -/
private lemma MemLip.exists_eq_integral_fourierInv (hτ : 0 ≤ τ) (hf : MemLip τ f) (hε : 0 < ε)
    (h : HasSpectralGap f ε) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ (0 : ℝ) ∉ tsupport ψ ∧
      ∀ x : ℝ, f x = ∫ t : ℝ, (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) := by
  set β := τ / (2 * Real.pi)
  have hβ0 : 0 ≤ β := div_nonneg hτ Real.two_pi_pos.le
  set r := max (β + 1) ε
  have hβr : β + 1 ≤ r := le_max_left _ _
  have hεr : ε ≤ r := le_max_right _ _
  -- The cut-off functions: near the origin, up to beyond the band, and the approximate identity.
  obtain ⟨c₀, hc₀s, hc₀1, hc₀0⟩ :=
    exists_cutoff (r := ε / 4) (R := ε / 2) (by positivity) (by linarith)
  obtain ⟨c₁, hc₁s, hc₁1, -⟩ := exists_cutoff (r := r) (R := r + 1) (by linarith) (by linarith)
  obtain ⟨χ, hχs, hχ1, -⟩ := exists_cutoff (r := 1) (R := 2) one_pos one_lt_two
  set ψ : 𝓢(ℝ, ℂ) := c₁ - c₀ with hψ
  have hψs : HasCompactSupport ψ := hc₁s.sub hc₀s
  have hψ0 : (0 : ℝ) ∉ tsupport ψ := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have hU : IsOpen {x : ℝ | |x| < ε / 4} := isOpen_lt continuous_abs continuous_const
    have h0 : |(0 : ℝ)| < ε / 4 := by rw [abs_zero]; positivity
    refine (hU.eventually_mem h0).mono fun ξ (hξ' : |ξ| < ε / 4) ↦ ?_
    change c₁ ξ - c₀ ξ = 0
    rw [hc₁1 ξ (by linarith), hc₀1 ξ hξ'.le, sub_self]
  have hc₀gap : tsupport c₀ ⊆ Ioo (-ε) ε := by
    have h1 : tsupport c₀ ⊆ {ξ : ℝ | |ξ| ≤ ε / 2} := by
      refine closure_minimal (fun ξ hξ ↦ ?_) (isClosed_le continuous_abs continuous_const)
      by_contra hlt
      exact hξ (hc₀0 ξ (not_le.1 hlt).le)
    refine h1.trans fun ξ hξ ↦ abs_lt.1 ?_
    have h2 : |ξ| ≤ ε / 2 := hξ
    linarith
  refine ⟨ψ, hψs, hψ0, fun x ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.exists_norm_integral_sub_le (𝓕⁻ χ : 𝓢(ℝ, ℂ))
    (by rw [SchwartzMap.integral_fourierInv_eq_apply_zero, hχ1 0 (by simp)])
  set I := ∫ t : ℝ, (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ)
  have hbig : ∀ R : ℝ, r + 1 ≤ R → ‖I - f x‖ ≤ C / R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hs : HasCompactSupport fun ξ ↦ χ (ξ / R) := by
      simpa only [smul_eq_mul, ← div_eq_inv_mul] using hχs.comp_smul (inv_ne_zero hR0.ne')
    set χR : 𝓢(ℝ, ℂ) := hs.toSchwartzMap ((χ.smooth _).comp (contDiff_id.div_const R))
    have hχRa : ∀ ξ, χR ξ = χ (ξ / R) := fun _ ↦ rfl
    -- `χ (· / R) - ψ` splits into a part in the gap and a part off the band.
    set η₂ : 𝓢(ℝ, ℂ) := χR - c₁ with hη₂
    have hη₂s : HasCompactSupport η₂ := hs.sub hc₁s
    have hη₂0 : tsupport η₂ ⊆ (Metric.closedBall 0 β)ᶜ := by
      have h1 : tsupport η₂ ⊆ {ξ : ℝ | r ≤ |ξ|} := by
        refine closure_minimal (fun ξ hξ ↦ ?_) (isClosed_le continuous_const continuous_abs)
        by_contra hlt
        have hlt' : |ξ| < r := not_le.1 hlt
        refine hξ ?_
        change χ (ξ / R) - c₁ ξ = 0
        rw [hχ1 (ξ / R) (by
          rw [abs_div, abs_of_pos hR0, div_le_one hR0]; linarith), hc₁1 ξ hlt'.le, sub_self]
      intro ξ hξ hmem
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      have h2 : r ≤ |ξ| := h1 hξ
      linarith
    have hsum : χR = c₀ + η₂ + ψ := by
      rw [hη₂, hψ]
      abel
    have hIR : ∫ t : ℝ, (𝓕⁻ χR : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) = I := by
      have h1 : ∀ t : ℝ, (𝓕⁻ χR : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) =
          (𝓕⁻ c₀ : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) + (𝓕⁻ η₂ : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) +
            (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) := by
        intro t
        rw [hsum, FourierTransform.fourierInv_add, FourierTransform.fourierInv_add,
          add_apply, add_apply, add_mul, add_mul]
      have i₀ := hf.integrable_schwartz_mul_sub (𝓕⁻ c₀ : 𝓢(ℝ, ℂ)) x
      have i₂ := hf.integrable_schwartz_mul_sub (𝓕⁻ η₂ : 𝓢(ℝ, ℂ)) x
      have iψ := hf.integrable_schwartz_mul_sub (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) x
      have i₀₂ : Integrable fun t : ℝ ↦ (𝓕⁻ c₀ : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) +
          (𝓕⁻ η₂ : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ) := i₀.add i₂
      rw [integral_congr_ae (.of_forall h1), integral_add i₀₂ iψ, integral_add i₀ i₂,
        integral_fourierInv_mul_eq_zero_of_gap h c₀ hc₀s hc₀gap,
        hf.integral_fourierInv_mul_eq_zero hτ η₂ hη₂s hη₂0, zero_add, zero_add]
    rw [← hIR, integral_fourierInv_mul_dilate hR0 hχRa fun t ↦ f (x - t : ℝ)]
    exact hC R hR0 x
  have hlim : Tendsto (fun R : ℝ ↦ C / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h0 : ‖I - f x‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop (r + 1)).mono hbig)
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm

/-- A function of `B¹_τ` that is its own convolution with `𝓕⁻ ψ`, `ψ` vanishing near `0`, is
bounded on `ℝ`: integration by parts moves a primitive of `𝓕⁻ ψ` onto `f'`. -/
private lemma MemLip.exists_norm_le_of_eq_integral (hf : MemLip τ f) (ψ : 𝓢(ℝ, ℂ))
    (hψs : HasCompactSupport ψ) (hψ0 : (0 : ℝ) ∉ tsupport ψ)
    (hfψ : ∀ x : ℝ, f x = ∫ t : ℝ, (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t * f (x - t : ℝ)) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  obtain ⟨θ, hθ, hθs⟩ := exists_mulX_eq ψ hψ0
  have hθc : HasCompactSupport θ := hψs.of_isClosed_subset (isClosed_tsupport _) hθs
  obtain ⟨M, -, hM, -⟩ := hf.exists_lipschitz
  set Θ : 𝓢(ℝ, ℂ) := -(𝓕⁻ θ : 𝓢(ℝ, ℂ))
  refine ⟨M * ∫ t, ‖Θ t‖, fun x ↦ ?_⟩
  have hΘd : ∀ t : ℝ, HasDerivAt (fun t ↦ Θ t) ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t) t := by
    intro t
    have h1 := ((hasDerivAt_laplace θ.continuous hθc (-t : ℂ)).comp (t : ℂ)
      (hasDerivAt_neg (t : ℂ))).comp_ofReal.neg
    have h2 : laplace (mulX θ) (-t) = laplace ψ (-t) := by rw [funext hθ]
    have h3 : (fun t : ℝ ↦ Θ t) = -fun t : ℝ ↦ (laplace θ ∘ Neg.neg) (t : ℂ) :=
      funext fun s ↦ congrArg Neg.neg (fourierInv_eq_laplace θ s)
    rw [h3, fourierInv_eq_laplace, ← h2]
    exact h1.congr_deriv (by ring)
  have hfr : ∀ y : ℝ, HasDerivAt (fun y : ℝ ↦ f y) (deriv f y) y := fun y ↦
    (hf.1 y).hasDerivAt.comp_ofReal
  have hfd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ f (x - t : ℝ)) (-deriv f (x - t : ℝ)) t :=
    fun t ↦ (hfr (x - t)).comp_const_sub x t
  have hf' : Continuous fun t : ℝ ↦ deriv f (x - t : ℝ) :=
    hf.2.1.continuous.comp (by fun_prop)
  have h1 : Integrable fun t : ℝ ↦ Θ t * deriv f (x - t : ℝ) :=
    integrable_schwartz_mul _ hf' (A := M) (B := 0) fun t ↦ by simpa using hM (x - t)
  have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t ↦ Θ t) (v := fun t : ℝ ↦ f (x - t : ℝ)) (fun t _ ↦ hΘd t) (fun t _ ↦ hfd t)
    (h1.neg.congr (.of_forall fun t ↦ by simp))
    (hf.integrable_schwartz_mul_sub _ x) (hf.integrable_schwartz_mul_sub _ x)
  simp only [mul_neg, integral_neg, neg_inj] at h2
  rw [hfψ x, ← h2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (Θ.integrable.norm.const_mul M) (.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM (x - t)) (norm_nonneg _)

/-- **Lemma 3.** A function of `B¹_τ` with a spectral gap at the origin is bounded. -/
theorem MemLip.memBernstein_of_hasSpectralGap (hτ : 0 ≤ τ) (hf : MemLip τ f) (hε : 0 < ε)
    (h : HasSpectralGap f ε) : MemBernstein τ f := by
  obtain ⟨ψ, hψs, hψ0, hfψ⟩ := hf.exists_eq_integral_fourierInv hτ hε h
  exact ⟨hf.1, hf.isExpTypeLE hτ, hf.exists_norm_le_of_eq_integral ψ hψs hψ0 hfψ⟩

/-- **Lemma 2.** Each `f ∈ B¹_τ` is `f₁ + f₂` with `f₁ ∈ B¹_τ` of exponential type at most `ε` and
`f₂ ∈ B_τ`. -/
theorem MemLip.exists_add (hτ : 0 ≤ τ) (hf : MemLip τ f) (hε : 0 < ε) :
    ∃ f₁ f₂ : ℂ → ℂ, MemLip τ f₁ ∧ IsExpTypeLE ε f₁ ∧ MemBernstein τ f₂ ∧
      ∀ z, f z = f₁ z + f₂ z := by
  rcases hτ.eq_or_lt with rfl | hτ0
  · refine ⟨f, fun _ ↦ 0, hf, (hf.isExpTypeLE le_rfl).mono hε.le,
      ⟨differentiable_const 0, isExpTypeLE_const le_rfl 0, 0, fun _ ↦ by simp⟩, by simp⟩
  set b := min ε τ / (2 * Real.pi) with hb
  have hb0 : 0 < b := div_pos (lt_min hε hτ0) Real.two_pi_pos
  have h2b : 2 * Real.pi * b = min ε τ := by rw [hb]; field_simp
  obtain ⟨φ, -, hφ1, hφ0⟩ := exists_cutoff (r := b / 2) (R := b) (half_pos hb0) (half_lt_self hb0)
  have hφs : tsupport φ ⊆ Icc (-b) b := by
    refine closure_minimal (fun ξ hξ ↦ abs_le.1 ?_) isClosed_Icc
    by_contra hlt
    exact hξ (hφ0 ξ (not_le.1 hlt).le)
  obtain ⟨G, hG, hGx⟩ := hf.2.exists_convolution φ hb0.le hφs
  rw [h2b] at hG
  set Φ : 𝓢(ℝ, ℂ) := 𝓕 φ with hΦ
  have hΦ1 : ∫ t, Φ t = 1 := by
    rw [hΦ, SchwartzMap.integral_fourier_eq, hφ1 0 (by rw [abs_zero]; positivity)]
  obtain ⟨M, -, hM, -⟩ := hf.exists_lipschitz
  -- The convolution of `f` with `Φ` on the real line.
  set F : ℝ → ℂ := fun x ↦ ∫ t : ℝ, Φ t * f (x - t : ℝ)
  have hFd : ∀ x : ℝ, HasDerivAt F (G x) x := by
    intro x₀
    have hf' : ∀ x : ℝ, Continuous fun t : ℝ ↦ Φ t * deriv f (x - t : ℝ) := fun x ↦
      Φ.continuous.mul (hf.2.1.continuous.comp (by fun_prop))
    rw [hGx]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun x t : ℝ ↦ Φ t * f (x - t : ℝ))
      (F' := fun x t : ℝ ↦ Φ t * deriv f (x - t : ℝ))
      (bound := fun t ↦ M * ‖Φ t‖) univ_mem
      (.of_forall fun x ↦ (hf.integrable_schwartz_mul_sub Φ x).aestronglyMeasurable)
      (hf.integrable_schwartz_mul_sub Φ x₀) (hf' x₀).aestronglyMeasurable
      (.of_forall fun t x _ ↦ ?_) (Φ.integrable.norm.const_mul M)
      (.of_forall fun t x _ ↦ ?_)).2
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (x - t)) (norm_nonneg _)
    · have h1 : HasDerivAt (fun y : ℝ ↦ f y) (deriv f (x - t : ℝ)) (x - t) :=
        (hf.1 _).hasDerivAt.comp_ofReal
      exact (h1.comp_sub_const x t).const_mul (Φ t)
  -- `f₁` is the primitive of `G` that agrees with `f ⋆ Φ` on `ℝ`.
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, ∀ z, HasDerivAt P (G z) z := by
    obtain ⟨P, hP⟩ := hG.1.isExactOn_univ
    exact ⟨P, fun z ↦ hP z (mem_univ z)⟩
  set f₁ : ℂ → ℂ := fun z ↦ P z + (F 0 - P 0) with hf₁
  have hf₁d : ∀ z, HasDerivAt f₁ (G z) z := fun z ↦ (hP z).add_const _
  have hf₁G : deriv f₁ = G := funext fun z ↦ (hf₁d z).deriv
  have hf₁F : ∀ x : ℝ, f₁ x = F x := by
    have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ f₁ x - F x) 0 x := fun x ↦
      ((hf₁d x).comp_ofReal.sub (hFd x)).congr_deriv (sub_self _)
    intro x
    have h2 := is_const_of_deriv_eq_zero (fun y ↦ (h1 y).differentiableAt)
      (fun y ↦ (h1 y).deriv) x 0
    have h3 : f₁ (0 : ℝ) - F 0 = 0 := by simp [hf₁]
    rw [h3] at h2
    exact sub_eq_zero.1 h2
  have hf₁B : MemLip (min ε τ) f₁ :=
    ⟨fun z ↦ (hf₁d z).differentiableAt, hf₁G ▸ hG⟩
  have hf₁τ : MemLip τ f₁ := hf₁B.mono (min_le_right _ _)
  refine ⟨f₁, f - f₁, hf₁τ, (hf₁B.isExpTypeLE (lt_min hε hτ0).le).mono (min_le_left _ _),
    ⟨hf.1.sub hf₁τ.1, (hf.isExpTypeLE hτ).sub (hf₁τ.isExpTypeLE hτ), ?_⟩,
    fun z ↦ by simp⟩
  obtain ⟨C, hC⟩ := hf.exists_norm_integral_sub_le Φ hΦ1
  refine ⟨C, fun x ↦ ?_⟩
  have h := hC 1 one_pos x
  simp only [div_one] at h
  rwa [Pi.sub_apply, hf₁F, norm_sub_rev]

end BandLip
