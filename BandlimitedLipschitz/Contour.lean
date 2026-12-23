/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Integrals over vertical lines and elementary blocks

The residue theorem in a vertical strip, and the entire functions built from Cauchy integrals over
a vertical line, (9) and (24) of the paper. See `blueprint/M09_Contour.md`.
-/

open Set Filter Topology MeasureTheory Complex

@[expose] public noncomputable section

namespace BandLip

/-- A continuous function on the line that is `O(t⁻²)` is integrable. -/
private theorem integrable_of_norm_le_div_sq {f : ℝ → ℂ} (hf : Continuous f) {C T : ℝ}
    (h : ∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ C / t ^ 2) : Integrable f := by
  set R := max T 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_inv_one_add_sq.const_mul (max M 0 * (1 + R ^ 2) + 2 * max C 0)).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1]
  have hM0 : 0 ≤ max M 0 * (1 + R ^ 2) := by positivity
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  by_cases ht : |t| ≤ R
  · have htR : t ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
    have := mul_le_mul ((hM t (abs_le.1 ht)).trans (le_max_left M 0))
      (add_le_add le_rfl htR : 1 + t ^ 2 ≤ 1 + R ^ 2) h1.le (le_max_right M 0)
    linarith
  · have ht1 : 1 < |t| := (le_max_right T 1).trans_lt (not_le.1 ht)
    have ht2 : 1 ≤ t ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ ht1.le
    have h2 : ‖f t‖ * t ^ 2 ≤ max C 0 := by
      have := (h t ((le_max_left T 1).trans (not_le.1 ht).le)).trans
        (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg t))
      rwa [le_div_iff₀ (by linarith)] at this
    have h3 : ‖f t‖ ≤ ‖f t‖ * t ^ 2 := le_mul_of_one_le_right (norm_nonneg _) ht2
    linarith

/-- The integral of `1 / (u + i (t - β))` over `[-T, T]` tends to `π` times the sign of `u`. -/
private theorem tendsto_integral_inv {u β L : ℝ} (hu : u ≠ 0)
    (h1 : Tendsto (fun T : ℝ ↦ Real.arctan ((T - β) / u)) atTop (𝓝 (L / 2)))
    (h2 : Tendsto (fun T : ℝ ↦ Real.arctan ((-T - β) / u)) atTop (𝓝 (-(L / 2)))) :
    Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, ((u : ℂ) + (t - β : ℝ) * I)⁻¹) atTop (𝓝 L) := by
  have hpos : ∀ t : ℝ, 0 < u ^ 2 + (t - β) ^ 2 := fun t ↦ by positivity
  have hne : ∀ t : ℝ, (u : ℂ) + (t - β : ℝ) * I ≠ 0 := fun t h ↦
    hu (by simpa using congrArg Complex.re h)
  set F : ℝ → ℂ := fun t ↦ (Real.arctan ((t - β) / u) : ℂ)
    - I / 2 * (Real.log (u ^ 2 + (t - β) ^ 2) : ℂ) with hF
  have hderiv : ∀ t : ℝ, HasDerivAt F ((u : ℂ) + (t - β : ℝ) * I)⁻¹ t := by
    intro t
    have ha := (((hasDerivAt_id t).sub_const β).div_const u).arctan.ofReal_comp
    have hb := ((((hasDerivAt_id t).sub_const β).pow 2).const_add (u ^ 2)).log (hpos t).ne'
      |>.ofReal_comp
    refine (ha.sub (hb.const_mul (I / 2))).congr_deriv (eq_inv_of_mul_eq_one_left ?_)
    have h3 : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have h4 : (u : ℂ) ^ 2 + ((t : ℂ) - β) ^ 2 ≠ 0 := by exact_mod_cast (hpos t).ne'
    have : (1 : ℂ) + (((t : ℂ) - β) / u) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < 1 + ((t - β) / u) ^ 2 := by positivity
      exact_mod_cast this.ne'
    simp only [id_eq, Pi.pow_apply]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hint : ∀ T : ℝ, ∫ t in (-T)..T, ((u : ℂ) + (t - β : ℝ) * I)⁻¹ = F T - F (-T) := by
    intro T
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (Continuous.intervalIntegrable ?_ _ _)
    exact Continuous.inv₀ (by fun_prop) hne
  have hratio : Tendsto (fun T : ℝ ↦ (u ^ 2 + (T - β) ^ 2) / (u ^ 2 + (-T - β) ^ 2)) atTop
      (𝓝 1) := by
    have h0 : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hc : ContinuousAt (fun x : ℝ ↦ ((u * x) ^ 2 + (1 - β * x) ^ 2)
        / ((u * x) ^ 2 + (-1 - β * x) ^ 2)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp
    have := hc.tendsto.comp h0
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      one_pow, zero_add, even_two, Even.neg_pow, div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have e1 : (u * T⁻¹) ^ 2 + (1 - β * T⁻¹) ^ 2 = (u ^ 2 + (T - β) ^ 2) / T ^ 2 := by
      field_simp
    have e2 : (u * T⁻¹) ^ 2 + (-1 - β * T⁻¹) ^ 2 = (u ^ 2 + (-T - β) ^ 2) / T ^ 2 := by
      field_simp
    rw [Function.comp_apply, e1, e2, div_div_div_cancel_right₀ (pow_ne_zero _ hT.ne')]
  have hlog : Tendsto (fun T : ℝ ↦ Real.log (u ^ 2 + (T - β) ^ 2)
      - Real.log (u ^ 2 + (-T - β) ^ 2)) atTop (𝓝 0) := by
    have := hratio.log one_ne_zero
    rw [Real.log_one] at this
    exact this.congr fun T ↦ Real.log_div (hpos T).ne' (hpos (-T)).ne'
  have hof := Complex.continuous_ofReal.tendsto
  have := ((hof _).comp (h1.sub h2)).sub (((hof _).comp hlog).const_mul (I / 2))
  rw [show L / 2 - -(L / 2) = L by ring] at this
  simp only [ofReal_zero, mul_zero, sub_zero] at this
  refine this.congr fun T ↦ ?_
  simp only [hint, hF, Function.comp_apply]
  push_cast
  ring

/-- The integrals of `1 / (z - p)` over the two vertical sides differ in the limit by `2π`. -/
private theorem tendsto_integral_inv_sub {c₁ c₂ : ℝ} {p : ℂ} (h1 : c₁ < p.re) (h2 : p.re < c₂) :
    Tendsto (fun T : ℝ ↦ (∫ t in (-T)..T, ((c₂ : ℂ) + t * I - p)⁻¹)
      - ∫ t in (-T)..T, ((c₁ : ℂ) + t * I - p)⁻¹) atTop (𝓝 (2 * Real.pi)) := by
  have e : ∀ c t : ℝ, (c : ℂ) + t * I - p = ((c - p.re : ℝ) : ℂ) + (t - p.im : ℝ) * I := by
    intro c t
    apply Complex.ext <;> simp
  have hu2 : 0 < c₂ - p.re := sub_pos.2 h2
  have hu1 : c₁ - p.re < 0 := sub_neg.2 h1
  have hT : Tendsto (fun T : ℝ ↦ T - p.im) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hT' : Tendsto (fun T : ℝ ↦ -T - p.im) atTop atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot
  have hT'' : Tendsto (fun T : ℝ ↦ (-T - p.im) / (c₁ - p.re)) atTop atTop := by
    have h := (tendsto_atTop_add_const_right atTop p.im tendsto_id).atTop_div_const
      (neg_pos.2 hu1)
    refine h.congr fun T ↦ ?_
    rw [id_eq, div_neg, ← neg_div, neg_add']
  have htop := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hbot := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have a := tendsto_integral_inv (β := p.im) (L := Real.pi) hu2.ne'
    (htop.comp (hT.atTop_div_const hu2))
    (hbot.comp (hT'.atBot_div_const hu2))
  have b := tendsto_integral_inv (β := p.im) (L := -Real.pi) hu1.ne
    (by rw [neg_div]; exact hbot.comp (hT.atTop_div_const_of_neg hu1))
    (by rw [neg_div, neg_neg]; exact htop.comp hT'')
  have := a.sub b
  rw [show ((Real.pi : ℂ) - ((-Real.pi : ℝ) : ℂ)) = 2 * Real.pi by push_cast; ring] at this
  simpa only [e] using this

/-- On a vertical line without poles, `G` is integrable and the integral of the regular part `H`
is the integral of `G` minus the integrals of the simple poles. -/
private lemma integrable_and_integral_line_eq {G H : ℂ → ℂ} {c : ℝ} (P : Finset ℂ) (r : ℂ → ℂ)
    (hcP : ∀ p ∈ P, p.re ≠ c) (hH : ∀ t : ℝ, ContinuousAt H (c + t * I))
    (hG : ∀ t : ℝ, G (c + t * I) = H (c + t * I) + ∑ p ∈ P, r p / (c + t * I - p)) {C T : ℝ}
    (hdecay : ∀ t : ℝ, T ≤ |t| → ‖G (c + t * I)‖ ≤ C / t ^ 2) :
    Integrable (fun t : ℝ ↦ G (c + t * I)) ∧ ∀ R : ℝ,
      ∫ t in (-R)..R, H (c + t * I) = (∫ t in (-R)..R, G (c + t * I))
        - ∑ p ∈ P, r p * ∫ t in (-R)..R, ((c : ℂ) + t * I - p)⁻¹ := by
  have hne : ∀ p ∈ P, ∀ t : ℝ, (c : ℂ) + t * I - p ≠ 0 := by
    intro p hp t h
    exact hcP p hp (by rw [← sub_eq_zero.1 h]; simp)
  have hcont : ∀ p ∈ P, Continuous fun t : ℝ ↦ ((c : ℂ) + t * I - p)⁻¹ :=
    fun p hp ↦ Continuous.inv₀ (by fun_prop) (hne p hp)
  have hHc : Continuous fun t : ℝ ↦ H (c + t * I) :=
    continuous_iff_continuousAt.2 fun t ↦
      (hH t).comp (f := fun t : ℝ ↦ (c : ℂ) + t * I) (by fun_prop)
  have hGeq : ∀ t : ℝ, G (c + t * I) = H (c + t * I)
      + ∑ p ∈ P, r p * ((c : ℂ) + t * I - p)⁻¹ := by
    intro t
    rw [hG t]
    simp only [div_eq_mul_inv]
  have hsumc : Continuous fun t : ℝ ↦ ∑ p ∈ P, r p * ((c : ℂ) + t * I - p)⁻¹ :=
    continuous_finsetSum _ fun p hp ↦ continuous_const.mul (hcont p hp)
  have hGc : Continuous fun t : ℝ ↦ G (c + t * I) := by
    simp only [hGeq]; exact hHc.add hsumc
  refine ⟨integrable_of_norm_le_div_sq hGc hdecay, fun R ↦ ?_⟩
  have hint : ∀ p ∈ P, IntervalIntegrable (fun t : ℝ ↦ r p * ((c : ℂ) + t * I - p)⁻¹)
      volume (-R) R := fun p hp ↦ (continuous_const.mul (hcont p hp)).intervalIntegrable _ _
  simp only [hGeq]
  rw [intervalIntegral.integral_add (hHc.intervalIntegrable _ _)
    (hsumc.intervalIntegrable _ _), intervalIntegral.integral_finsetSum hint]
  simp only [intervalIntegral.integral_const_mul, add_sub_cancel_right]

/-- The integrals of the regular part over the horizontal sides of the rectangles of height `R`
tend to zero. -/
private lemma tendsto_integral_horizontal {G H : ℂ → ℂ} {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (P : Finset ℂ) (r : ℂ → ℂ)
    (hG : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → z ∉ P → G z = H z + ∑ p ∈ P, r p / (z - p))
    {C T : ℝ} (hdecay : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → T ≤ |z.im| → ‖G z‖ ≤ C / z.im ^ 2)
    (σ : ℝ → ℝ) (hσ : ∀ R, 0 ≤ R → |σ R| = R) :
    Tendsto (fun R : ℝ ↦ ∫ x in c₁..c₂, H (x + σ R * I)) atTop (𝓝 0) := by
  have hbd : Tendsto (fun R : ℝ ↦ (C / R ^ 2 + ∑ p ∈ P, ‖r p‖ / (R - |p.im|)) * |c₂ - c₁|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ C / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun R : ℝ ↦ ∑ p ∈ P, ‖r p‖ / (R - |p.im|)) atTop
        (𝓝 (∑ _p ∈ P, 0)) :=
      tendsto_finsetSum _ fun p _ ↦ tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa using (h1.add h2).mul_const |c₂ - c₁|
  have hsum0 : 0 ≤ ∑ p ∈ P, |p.im| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine squeeze_zero_norm' ?_ hbd
  filter_upwards [eventually_ge_atTop (max T 1 + ∑ p ∈ P, |p.im|)] with R hR
  have hR1 : 1 ≤ R := by linarith [le_max_right T 1]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
  rw [uIoc_of_le hc.le] at hx
  have hre : ((x : ℂ) + σ R * I).re = x := by simp
  have him : ((x : ℂ) + σ R * I).im = σ R := by simp
  have habs : |σ R| = R := hσ R (by linarith)
  have hpim : ∀ p ∈ P, |p.im| < R := fun p hp ↦ by
    have := Finset.single_le_sum (f := fun p : ℂ ↦ |p.im|) (fun _ _ ↦ abs_nonneg _) hp
    linarith [le_max_right T 1]
  have hdist : ∀ p ∈ P, R - |p.im| ≤ ‖(x : ℂ) + σ R * I - p‖ := by
    intro p _
    refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im, him]
    have := abs_sub_abs_le_abs_sub (σ R) p.im
    rwa [habs] at this
  have hmem : (x : ℂ) + σ R * I ∉ P := fun h ↦ by
    have := hpim _ h
    rw [him, habs] at this
    exact lt_irrefl _ this
  have hGx := hG _ (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2) hmem
  rw [eq_sub_of_add_eq hGx.symm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have := hdecay (x + σ R * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2)
      (by rw [him, habs]; linarith [le_max_left T 1])
    rwa [him, ← sq_abs (σ R), habs] at this
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.2 (hpim p hp)) (hdist p hp)

/-- Cauchy's theorem on the rectangles of height `R`: if the integrals over the horizontal sides
tend to zero, the difference of the integrals over the vertical sides does too. -/
private lemma tendsto_integral_vertical_sub {H : ℂ → ℂ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hH : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → DifferentiableAt ℂ H z)
    (hhor : ∀ σ : ℝ → ℝ, (∀ R, 0 ≤ R → |σ R| = R) →
      Tendsto (fun R : ℝ ↦ ∫ x in c₁..c₂, H (x + σ R * I)) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ (∫ t in (-R)..R, H (c₂ + t * I))
      - ∫ t in (-R)..R, H (c₁ + t * I)) atTop (𝓝 0) := by
  have hrect : ∀ R : ℝ, (∫ x in c₁..c₂, H (x + (-R : ℝ) * I)) - (∫ x in c₁..c₂, H (x + R * I))
      + I * ((∫ t in (-R)..R, H (c₂ + t * I)) - ∫ t in (-R)..R, H (c₁ + t * I)) = 0 := by
    intro R
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      ((c₁ : ℂ) + (-R : ℝ) * I) ((c₂ : ℂ) + R * I) (by
        intro z hz
        have h := hz.1
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, mem_preimage, uIcc_of_le hc, mem_Icc] at h
        exact (hH z h.1 h.2).differentiableWithinAt)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at this
    rw [mul_sub, ← add_sub_assoc]
    exact this
  have h := ((hhor (fun R ↦ -R) fun R hR ↦ by rw [abs_neg, abs_of_nonneg hR]).sub
    (hhor (fun R ↦ R) fun R hR ↦ abs_of_nonneg hR)).const_mul I
  rw [sub_zero, mul_zero] at h
  refine h.congr fun R ↦ ?_
  have := congrArg (I * ·) (hrect R)
  simp only [mul_add, ← mul_assoc, I_mul_I, mul_zero, neg_one_mul] at this
  linear_combination this

/-- **Residue theorem in the strip** `c₁ < Re z < c₂`, for finitely many simple poles and a function
that is `O(|Im z|⁻²)`: the difference of the integrals over the two sides. -/
theorem integral_verticalLine_sub_integral_verticalLine {G H : ℂ → ℂ} {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (P : Finset ℂ) (hP : ∀ p ∈ P, c₁ < p.re ∧ p.re < c₂) (r : ℂ → ℂ)
    (hH : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → DifferentiableAt ℂ H z)
    (hG : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → z ∉ P → G z = H z + ∑ p ∈ P, r p / (z - p))
    {C T : ℝ}
    (hdecay : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → T ≤ |z.im| → ‖G z‖ ≤ C / z.im ^ 2) :
    (∫ t : ℝ, G (c₂ + t * I)) - ∫ t : ℝ, G (c₁ + t * I) = 2 * Real.pi * ∑ p ∈ P, r p := by
  have hside : ∀ c : ℝ, c₁ ≤ c → c ≤ c₂ → (∀ p ∈ P, p.re ≠ c) →
      Integrable (fun t : ℝ ↦ G (c + t * I)) ∧ ∀ R : ℝ,
        ∫ t in (-R)..R, H (c + t * I) = (∫ t in (-R)..R, G (c + t * I))
          - ∑ p ∈ P, r p * ∫ t in (-R)..R, ((c : ℂ) + t * I - p)⁻¹ := by
    intro c hc1 hc2 hcP
    have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := fun t ↦ by simp
    have him : ∀ t : ℝ, ((c : ℂ) + t * I).im = t := fun t ↦ by simp
    refine integrable_and_integral_line_eq P r hcP
      (fun t ↦ (hH _ (by rwa [hre]) (by rwa [hre])).continuousAt)
      (fun t ↦ hG _ (by rwa [hre]) (by rwa [hre]) fun h ↦ hcP _ h (hre t))
      (C := C) (T := T) fun t ht ↦ ?_
    have := hdecay (c + t * I) (by rwa [hre]) (by rwa [hre]) (by rwa [him])
    rwa [him] at this
  obtain ⟨hi1, he1⟩ := hside c₁ le_rfl hc.le fun p hp ↦ (hP p hp).1.ne'
  obtain ⟨hi2, he2⟩ := hside c₂ hc.le le_rfl fun p hp ↦ (hP p hp).2.ne
  have hlim0 := tendsto_integral_vertical_sub hc.le hH
    (tendsto_integral_horizontal hc P r hG hdecay)
  have hlim : Tendsto (fun R : ℝ ↦ (∫ t in (-R)..R, H (c₂ + t * I))
      - ∫ t in (-R)..R, H (c₁ + t * I)) atTop
      (𝓝 ((∫ t : ℝ, G (c₂ + t * I)) - (∫ t : ℝ, G (c₁ + t * I))
        - ∑ p ∈ P, r p * (2 * Real.pi))) := by
    have h := ((intervalIntegral_tendsto_integral hi2 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hi1 tendsto_neg_atTop_atBot tendsto_id)).sub
      (tendsto_finsetSum P fun p hp ↦
        (tendsto_integral_inv_sub (hP p hp).1 (hP p hp).2).const_mul (r p))
    refine h.congr fun R ↦ ?_
    simp only [he1, he2, id_eq, mul_sub, Finset.sum_sub_distrib]
    ring
  have := tendsto_nhds_unique hlim hlim0
  rw [sub_eq_zero] at this
  rw [this, ← Finset.sum_mul, mul_comm]

/-- The residue theorem in the strip, with the residues at the simple poles given as limits. -/
theorem integral_verticalLine_sub_integral_verticalLine_of_tendsto {G : ℂ → ℂ} {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (P : Finset ℂ) (hP : ∀ p ∈ P, c₁ < p.re ∧ p.re < c₂) (r : ℂ → ℂ)
    (hG : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → z ∉ P → DifferentiableAt ℂ G z)
    (hr : ∀ p ∈ P, Tendsto (fun z ↦ (z - p) * G z) (𝓝[≠] p) (𝓝 (r p)))
    {C T : ℝ}
    (hdecay : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → T ≤ |z.im| → ‖G z‖ ≤ C / z.im ^ 2) :
    (∫ t : ℝ, G (c₂ + t * I)) - ∫ t : ℝ, G (c₁ + t * I) = 2 * Real.pi * ∑ p ∈ P, r p := by
  classical
  set g : ℂ → ℂ := fun z ↦ G z - ∑ p ∈ P, r p / (z - p) with hg
  set H : ℂ → ℂ := fun z ↦ if z ∈ P then limUnder (𝓝[≠] z) g else g z with hHdef
  have hdiffg : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → z ∉ P → DifferentiableAt ℂ g z := by
    intro z h1 h2 h3
    refine (hG z h1 h2 h3).sub (DifferentiableAt.fun_sum fun p hp ↦ ?_)
    exact (differentiableAt_const _).div (differentiableAt_id.sub_const _)
      (sub_ne_zero.2 fun h : z = p ↦ h3 (h ▸ hp))
  have hH : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → DifferentiableAt ℂ H z := by
    intro z h1 h2
    by_cases hz : z ∈ P
    swap
    · refine (hdiffg z h1 h2 hz).congr_of_eventuallyEq ?_
      filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
      exact ite_eq_right (by simpa using hw)
    set s : Set ℂ := {w | c₁ < w.re ∧ w.re < c₂} ∩ (↑(P.erase z) : Set ℂ)ᶜ with hs
    have hsmem : s ∈ 𝓝 z := by
      refine IsOpen.mem_nhds (IsOpen.inter ?_ (P.erase z).finite_toSet.isClosed.isOpen_compl)
        ⟨hP z hz, by simp⟩
      exact (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)
    have hsP : ∀ w ∈ s, w ≠ z → w ∉ P := fun w hw hwz h ↦
      hw.2 (Finset.mem_erase.2 ⟨hwz, h⟩)
    have hd : DifferentiableOn ℂ g (s \ {z}) := fun w hw ↦
      (hdiffg w hw.1.1.1.le hw.1.1.2.le (hsP w hw.1 hw.2)).differentiableWithinAt
    have ho : (fun w ↦ g w - g z) =o[𝓝[≠] z] fun w ↦ (w - z)⁻¹ := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw h
        exact absurd (inv_eq_zero.1 h) (sub_ne_zero.2 hw)
      have h0 : Tendsto (fun w : ℂ ↦ w - z) (𝓝[≠] z) (𝓝 0) := by
        have : Tendsto (fun w : ℂ ↦ w - z) (𝓝 z) (𝓝 (z - z)) :=
          (continuous_id.sub continuous_const).tendsto z
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hsum : Tendsto (fun w ↦ ∑ p ∈ P, (w - z) * (r p / (w - p))) (𝓝[≠] z)
          (𝓝 (∑ p ∈ P, if p = z then r z else 0)) := by
        refine tendsto_finsetSum _ fun p _ ↦ ?_
        split_ifs with h
        · subst h
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          rw [mul_div_cancel₀ _ (sub_ne_zero.2 hw)]
        · have : Tendsto (fun w : ℂ ↦ r p / (w - p)) (𝓝[≠] z) (𝓝 (r p / (z - p))) :=
            tendsto_const_nhds.div ((continuous_id.sub continuous_const).tendsto z
              |>.mono_left nhdsWithin_le_nhds) (sub_ne_zero.2 (Ne.symm h))
          simpa using h0.mul this
      rw [Finset.sum_ite_eq' P z (fun _ ↦ r z), ite_eq_left hz] at hsum
      have := ((hr z hz).sub hsum).sub (h0.mul_const (g z))
      rw [sub_self, zero_mul, sub_zero] at this
      refine this.congr fun w ↦ ?_
      rw [div_inv_eq_mul, ← Finset.mul_sum, hg]
      ring
    have key := (Complex.differentiableOn_update_limUnder_of_isLittleO hsmem hd ho).differentiableAt
      hsmem
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [hsmem] with w hw
    rcases eq_or_ne w z with rfl | hwz
    · rw [Function.update_self]
      exact ite_eq_left hz
    · rw [Function.update_of_ne hwz]
      exact ite_eq_right (hsP w hw hwz)
  refine integral_verticalLine_sub_integral_verticalLine hc P hP r hH (fun z _ _ hz ↦ ?_) hdecay
  simp only [hHdef, ite_eq_right hz, hg, sub_add_cancel]

/-- The Cauchy integral `q(z)/(2πi) ∫_{Re ζ = c} dζ / (q(ζ) (ζ - z))`. -/
def lineCauchy (q : ℂ → ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  q z / (2 * Real.pi) * ∫ t : ℝ, 1 / (q (c + t * I) * (c + t * I - z))

/-- The lower bound for `q` on a line, as an upper bound for `1 / q`. -/
private theorem norm_inv_le_of_exp_le {w : ℂ} {A b s : ℝ} (h : Real.exp (b * s) ≤ A * ‖w‖) :
    w ≠ 0 ∧ 0 < A ∧ ‖w⁻¹‖ ≤ A * Real.exp (-(b * s)) := by
  have hpos := (Real.exp_pos (b * s)).trans_le h
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hpos
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ⟨hw, pos_of_mul_pos_left hpos hw'.le, ?_⟩
  rw [norm_inv, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
    inv_mul_le_iff₀ hw', mul_comm _ A]
  exact h

/-- A point of the line `Re = c` is at distance at least `|Re z - c|` from `z`. -/
private theorem abs_re_sub_le_norm (c t : ℝ) (z : ℂ) : |z.re - c| ≤ ‖(c : ℂ) + t * I - z‖ := by
  refine le_trans (le_of_eq ?_) (abs_re_le_norm _)
  simp [abs_sub_comm]

/-- The bound for the integrand of `lineCauchy` and its derivative. -/
private theorem norm_inv_mul_pow_le {w v : ℂ} {a d : ℝ} (hw : ‖w⁻¹‖ ≤ a) (hd : 0 < d)
    (hv : d ≤ ‖v‖) (n : ℕ) : ‖(w * v ^ n)⁻¹‖ ≤ a / d ^ n := by
  rw [mul_inv, norm_mul, norm_inv (v ^ n), norm_pow, ← div_eq_mul_inv]
  exact div_le_div₀ ((norm_nonneg _).trans hw) hw (pow_pos hd n)
    (pow_le_pow_left₀ hd.le hv n)

/-- The Cauchy integral over a vertical line is holomorphic off the line. -/
private theorem differentiableAt_lineCauchy {q : ℂ → ℂ} (hq : Differentiable ℂ q) {c A b : ℝ}
    (hb : 0 < b) (hlow : ∀ t : ℝ, Real.exp (b * |t|) ≤ A * ‖q (c + t * I)‖) {z₀ : ℂ}
    (hz₀ : z₀.re ≠ c) : DifferentiableAt ℂ (lineCauchy q c) z₀ := by
  set d := |z₀.re - c| / 2 with hd
  have hd0 : 0 < d := half_pos (abs_pos.2 (sub_ne_zero.2 hz₀))
  have hdist : ∀ z ∈ Metric.ball z₀ d, ∀ t : ℝ, d ≤ ‖(c : ℂ) + t * I - z‖ := by
    intro z hz t
    have h1 : |z.re - z₀.re| < d := by
      rw [← sub_re]
      exact (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
    refine le_trans ?_ (abs_re_sub_le_norm c t z)
    have := abs_sub_le z₀.re z.re c
    rw [abs_sub_comm z₀.re z.re] at this
    linarith
  have hne : ∀ z ∈ Metric.ball z₀ d, ∀ t : ℝ, (c : ℂ) + t * I - z ≠ 0 := fun z hz t ↦
    norm_pos_iff.1 (hd0.trans_le (hdist z hz t))
  have hqc : Continuous fun t : ℝ ↦ q (c + t * I) := hq.continuous.comp (by fun_prop)
  have hcont : ∀ z ∈ Metric.ball z₀ d, ∀ n : ℕ,
      Continuous fun t : ℝ ↦ (q (c + t * I) * (c + t * I - z) ^ n)⁻¹ := fun z hz n ↦
    Continuous.inv₀ (hqc.mul (by fun_prop)) fun t ↦
      mul_ne_zero (norm_inv_le_of_exp_le (hlow t)).1 (pow_ne_zero _ (hne z hz t))
  have hbound : ∀ z ∈ Metric.ball z₀ d, ∀ n : ℕ, ∀ t : ℝ,
      ‖(q (c + t * I) * (c + t * I - z) ^ n)⁻¹‖ ≤ A * Real.exp (-(b * |t|)) / d ^ n :=
    fun z hz n t ↦ norm_inv_mul_pow_le (norm_inv_le_of_exp_le (hlow t)).2.2 hd0 (hdist z hz t) n
  have hint : ∀ n : ℕ, Integrable fun t : ℝ ↦ A * Real.exp (-(b * |t|)) / d ^ n := fun n ↦
    ((TauCeti.integrable_exp_neg_mul_abs hb).const_mul A).div_const _
  have hz₀mem : z₀ ∈ Metric.ball z₀ d := Metric.mem_ball_self hd0
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (z : ℂ) (t : ℝ) ↦ (q (c + t * I) * (c + t * I - z) ^ 1)⁻¹)
    (F' := fun (z : ℂ) (t : ℝ) ↦ (q (c + t * I) * (c + t * I - z) ^ 2)⁻¹)
    (bound := fun t ↦ A * Real.exp (-(b * |t|)) / d ^ 2) (x₀ := z₀)
    (Metric.ball_mem_nhds z₀ hd0)
    (by
      filter_upwards [Metric.ball_mem_nhds z₀ hd0] with z hz
      exact (hcont z hz 1).aestronglyMeasurable)
    ((hint 1).mono' (hcont z₀ hz₀mem 1).aestronglyMeasurable
      (Eventually.of_forall (hbound z₀ hz₀mem 1)))
    (hcont z₀ hz₀mem 2).aestronglyMeasurable
    (Eventually.of_forall fun t z hz ↦ hbound z hz 2 t) (hint 2)
    (Eventually.of_forall fun t z hz ↦ by
      have h0 := hne z hz t
      have hq0 := (norm_inv_le_of_exp_le (hlow t)).1
      have h := ((((hasDerivAt_id z).const_sub ((c : ℂ) + t * I)).pow 1).const_mul
        (q (c + t * I))).inv (mul_ne_zero hq0 (pow_ne_zero _ h0))
      refine h.congr_deriv ?_
      simp only [id_eq, pow_one, Pi.pow_apply, Nat.cast_one, Nat.sub_self, pow_zero]
      field_simp)).2
  have h : DifferentiableAt ℂ (fun z ↦ q z / (2 * Real.pi)
      * ∫ t : ℝ, (q (c + t * I) * (c + t * I - z) ^ 1)⁻¹) z₀ :=
    ((hq z₀).div_const _).mul key.differentiableAt
  simp only [pow_one, ← one_div] at h
  exact h

/-- Moving the line of `lineCauchy` across `z` adds `1`. -/
private theorem lineCauchy_add_ite_eq {q : ℂ → ℂ} (hq : Differentiable ℂ q) {c c' A b : ℝ}
    (hc : c < c') (hb : 0 < b)
    (hlow : ∀ z : ℂ, c ≤ z.re → z.re ≤ c' → Real.exp (b * |z.im|) ≤ A * ‖q z‖) {z : ℂ}
    (hz : z.re ≠ c) (hz' : z.re ≠ c') :
    (lineCauchy q c' z + if c' < z.re then 1 else 0)
      = lineCauchy q c z + if c < z.re then 1 else 0 := by
  have hq0 : ∀ w : ℂ, c ≤ w.re → w.re ≤ c' → q w ≠ 0 := fun w h1 h2 ↦
    (norm_inv_le_of_exp_le (hlow w h1 h2)).1
  set G : ℂ → ℂ := fun w ↦ 1 / (q w * (w - z)) with hGdef
  have hdecay : ∀ w : ℂ, c ≤ w.re → w.re ≤ c' → |z.im| + 1 ≤ |w.im| →
      ‖G w‖ ≤ (A * (2 / b ^ 2)) / w.im ^ 2 := by
    intro w h1 h2 h3
    obtain ⟨-, hA, hinv⟩ := norm_inv_le_of_exp_le (hlow w h1 h2)
    have hw : 1 ≤ ‖w - z‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      rw [sub_im]
      linarith [abs_sub_abs_le_abs_sub w.im z.im]
    have hwim : 0 < |w.im| := by linarith [abs_nonneg z.im]
    have hexp : Real.exp (-(b * |w.im|)) ≤ 2 / b ^ 2 / w.im ^ 2 := by
      have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hb.le (abs_nonneg w.im))
      have hbw : 0 < b * |w.im| := mul_pos hb hwim
      rw [Real.exp_neg, ← sq_abs w.im, div_div, ← mul_pow, ← inv_div]
      refine inv_anti₀ (by positivity) ?_
      linarith
    have := norm_inv_mul_pow_le hinv one_pos hw 1
    simp only [pow_one, div_one] at this
    rw [hGdef]
    simp only [one_div]
    exact this.trans ((mul_le_mul_of_nonneg_left hexp hA.le).trans_eq (by ring))
  have hdiff : ∀ w : ℂ, c ≤ w.re → w.re ≤ c' → w ≠ z → DifferentiableAt ℂ G w := by
    intro w h1 h2 h3
    exact (differentiableAt_const _).div ((hq w).mul (differentiableAt_id.sub_const _))
      (mul_ne_zero (hq0 w h1 h2) (sub_ne_zero.2 h3))
  by_cases h : c < z.re ∧ z.re < c'
  · have hqz : q z ≠ 0 := hq0 z h.1.le h.2.le
    set H : ℂ → ℂ := dslope (fun w ↦ (q w)⁻¹) z with hHdef
    have hHd : ∀ w : ℂ, c ≤ w.re → w.re ≤ c' → DifferentiableAt ℂ H w := by
      intro w h1 h2
      have hs : IsOpen {w : ℂ | q w ≠ 0} := isOpen_ne.preimage hq.continuous
      have hinv : DifferentiableOn ℂ (fun w ↦ (q w)⁻¹) {w : ℂ | q w ≠ 0} :=
        fun v hv ↦ ((hq v).inv hv).differentiableWithinAt
      exact ((Complex.differentiableOn_dslope (hs.mem_nhds hqz)).2 hinv).differentiableAt
        (hs.mem_nhds (hq0 w h1 h2))
    have key := integral_verticalLine_sub_integral_verticalLine (G := G) (H := H) hc {z}
      (by simpa using h) (fun _ ↦ (q z)⁻¹) hHd (fun w _ _ hw ↦ by
        have hwz : w ≠ z := by simpa using hw
        have : w - z ≠ 0 := sub_ne_zero.2 hwz
        rw [Finset.sum_singleton, hHdef, dslope_of_ne _ hwz, slope_def_field, hGdef]
        simp only
        rw [one_div, mul_inv]
        ring) hdecay
    rw [Finset.sum_singleton] at key
    rw [ite_eq_right (not_lt.2 h.2.le), ite_eq_left h.1, add_zero]
    have h1 : q z / (2 * Real.pi) * (2 * Real.pi * (q z)⁻¹) = 1 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    rw [← h1, ← key]
    simp only [lineCauchy, hGdef]
    ring
  · have hout : ∀ w : ℂ, c ≤ w.re → w.re ≤ c' → w ≠ z := by
      rintro w h1 h2 rfl
      exact h ⟨lt_of_le_of_ne h1 (Ne.symm hz), lt_of_le_of_ne h2 hz'⟩
    have key := integral_verticalLine_sub_integral_verticalLine (G := G) (H := G) hc ∅
      (by simp) 0 (fun w h1 h2 ↦ hdiff w h1 h2 (hout w h1 h2)) (by simp) hdecay
    rw [Finset.sum_empty, mul_zero, sub_eq_zero] at key
    have he : lineCauchy q c' z = lineCauchy q c z := by
      simp only [lineCauchy, hGdef] at key ⊢
      rw [key]
    have hiff : c' < z.re ↔ c < z.re :=
      ⟨hc.trans, fun h1 ↦ lt_of_le_of_ne (not_lt.1 fun h2 ↦ h ⟨h1, h2⟩) (Ne.symm hz')⟩
    simp only [he, hiff]

/-- **The elementary block.** If `1/q` is holomorphic and decays exponentially in the strip
`c₁ ≤ Re z ≤ c₂`, there is one entire function that is equal to
`q(z)/(2πi) ∫_{Re ζ = c} dζ/(q(ζ)(ζ - z)) + 1_{Re z > c}` for all lines of the strip. -/
theorem exists_block {q : ℂ → ℂ} (hq : Differentiable ℂ q) {c₁ c₂ : ℝ} (hc : c₁ < c₂) {A b : ℝ}
    (hb : 0 < b) (hlow : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → Real.exp (b * |z.im|) ≤ A * ‖q z‖) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧ ∀ c : ℝ, c₁ ≤ c → c ≤ c₂ → ∀ z : ℂ, z.re ≠ c →
      Φ z = lineCauchy q c z + if c < z.re then 1 else 0 := by
  have hline : ∀ c : ℝ, c₁ ≤ c → c ≤ c₂ → ∀ t : ℝ,
      Real.exp (b * |t|) ≤ A * ‖q (c + t * I)‖ := fun c h1 h2 t ↦ by
    simpa using hlow (c + t * I) (by simpa using h1) (by simpa using h2)
  have hmove : ∀ c c' : ℝ, c₁ ≤ c → c < c' → c' ≤ c₂ → ∀ z : ℂ, z.re ≠ c → z.re ≠ c' →
      (lineCauchy q c' z + if c' < z.re then 1 else 0)
        = lineCauchy q c z + if c < z.re then 1 else 0 := fun c c' h1 h h2 z hz hz' ↦
    lineCauchy_add_ite_eq hq h hb (fun w hw hw' ↦ hlow w (h1.trans hw) (hw'.trans h2)) hz hz'
  set Φ : ℂ → ℂ := fun z ↦ if z.re < c₂ then lineCauchy q c₂ z else lineCauchy q c₁ z + 1 with hΦ
  have hΦeq : ∀ c : ℝ, c₁ ≤ c → c ≤ c₂ → ∀ z : ℂ, z.re ≠ c →
      Φ z = lineCauchy q c z + if c < z.re then 1 else 0 := by
    intro c h1 h2 z hz
    rcases lt_or_ge z.re c₂ with h | h
    · simp only [hΦ, ite_eq_left h]
      rcases h2.eq_or_lt with rfl | h2'
      · rw [ite_eq_right (not_lt.2 h.le), add_zero]
      · have := hmove c c₂ h1 h2' le_rfl z hz h.ne
        rwa [ite_eq_right (not_lt.2 h.le), add_zero] at this
    · simp only [hΦ, ite_eq_right (not_lt.2 h)]
      have h1z : c₁ < z.re := hc.trans_le h
      rcases h1.eq_or_lt with rfl | h1'
      · rw [ite_eq_left h1z]
      · have := hmove c₁ c le_rfl h1' h2 z h1z.ne' hz
        rw [ite_eq_left h1z] at this
        exact this.symm
  refine ⟨Φ, fun z₀ ↦ ?_, hΦeq⟩
  rcases lt_or_ge z₀.re c₂ with h | h
  · refine (differentiableAt_lineCauchy hq hb (hline c₂ hc.le le_rfl) h.ne).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with z hz
    exact ite_eq_left hz
  · have h1z : c₁ < z₀.re := hc.trans_le h
    refine ((differentiableAt_lineCauchy hq hb (hline c₁ le_rfl hc.le)
      h1z.ne').add_const 1).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h1z] with z (hz : c₁ < z.re)
    rw [hΦeq c₁ le_rfl hc.le z hz.ne', ite_eq_left hz]

/-- The size of the block away from the line. -/
theorem norm_lineCauchy_le {q : ℂ → ℂ} {c A b : ℝ} (hb : 0 < b)
    (hlow : ∀ t : ℝ, Real.exp (b * |t|) ≤ A * ‖q (c + t * I)‖) {z : ℂ} (hz : z.re ≠ c) :
    ‖lineCauchy q c z‖ ≤ A / (Real.pi * b) * ‖q z‖ / |z.re - c| := by
  have hA := (norm_inv_le_of_exp_le (hlow 0)).2.1
  have hd : 0 < |z.re - c| := abs_pos.2 (sub_ne_zero.2 hz)
  have hint : ‖∫ t : ℝ, 1 / (q (c + t * I) * (c + t * I - z))‖ ≤ A / |z.re - c| * (2 / b) := by
    rw [← TauCeti.integral_exp_neg_mul_abs hb, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((TauCeti.integrable_exp_neg_mul_abs hb).const_mul _)
      (Eventually.of_forall fun t ↦ ?_)
    have := norm_inv_mul_pow_le (norm_inv_le_of_exp_le (hlow t)).2.2 hd
      (abs_re_sub_le_norm c t z) 1
    simp only [pow_one] at this
    rw [one_div]
    exact this.trans_eq (by ring)
  have h2 : ‖q z / (2 * Real.pi)‖ = ‖q z‖ / (2 * Real.pi) := by
    rw [norm_div, norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [lineCauchy, norm_mul, h2]
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
  field_simp

end BandLip
