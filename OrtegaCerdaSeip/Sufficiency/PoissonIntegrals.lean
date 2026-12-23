/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# M12 helpers — explicit integrals against the Poisson kernel of the upper half-plane

See `blueprint/M12_Potentials.md`, §1.1–§1.4.  Everything here is stated for the explicit kernel
`poissonKer s ξ t = s/(π((t − ξ)² + s²))` (used throughout the sufficiency part).

* `integral_poissonKer_mul_poissonKer`: the semigroup law `P_b * P_s = P_{b+s}` (an explicit real
  primitive for `a ≠ ξ`, then continuity in `a`);
* `integrable_log_norm_sub_mul_poissonKer`: `log|z − t| P_s(t − ξ)` is integrable;
* `integral_log_norm_sub_mul_poissonKer`: the Poisson identity
  `∫ log|z − t| P_s(t − ξ) dt = log|Re z − ξ + i(|Im z| + s)|` (Tonelli in the height, then the
  limit at infinite height).
-/

open MeasureTheory Set Filter Topology
open scoped Interval

@[expose] public noncomputable section

namespace OCS

/-- The Poisson kernel of the upper half-plane at the point `ξ + i s`, as a function of `t ∈ ℝ`:
`P_s(t − ξ) = s/(π((t − ξ)² + s²))`.  (Junk value `0` for `s = 0`.) -/
def poissonKer (s ξ t : ℝ) : ℝ :=
  s / (Real.pi * ((t - ξ) ^ 2 + s ^ 2))

theorem log_norm_add_mul_I (x y : ℝ) :
    Real.log ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.log (x ^ 2 + y ^ 2) / 2 := by
  rw [Complex.norm_add_mul_I, Real.log_sqrt (by positivity)]

/-! ## Elementary limits -/

theorem tendsto_div_sq_ratio {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0))
    (hl0 : ∀ᶠ t in l, t ≠ 0) (a b c d : ℝ) :
    Tendsto (fun t : ℝ ↦ ((t - a) ^ 2 + b ^ 2) / ((t - c) ^ 2 + d ^ 2)) l (𝓝 1) := by
  have key : Tendsto (fun t : ℝ ↦ ((1 - a * t⁻¹) ^ 2 + (b * t⁻¹) ^ 2) /
      ((1 - c * t⁻¹) ^ 2 + (d * t⁻¹) ^ 2)) l
      (𝓝 (((1 - a * 0) ^ 2 + (b * 0) ^ 2) / ((1 - c * 0) ^ 2 + (d * 0) ^ 2))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact (((tendsto_const_nhds.sub (hl.const_mul a)).pow 2).add ((hl.const_mul b).pow 2))
    · exact (((tendsto_const_nhds.sub (hl.const_mul c)).pow 2).add ((hl.const_mul d).pow 2))
  simp only [mul_zero, sub_zero, one_pow, zero_pow two_ne_zero, add_zero, div_one] at key
  refine key.congr' ?_
  filter_upwards [hl0] with t ht
  field_simp

theorem tendsto_log_sub_log {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0))
    (hl' : Tendsto (fun t : ℝ ↦ |t|) l atTop) (a b c d : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log ((t - a) ^ 2 + b ^ 2) - Real.log ((t - c) ^ 2 + d ^ 2)) l
      (𝓝 0) := by
  have hev : ∀ᶠ t in l, |a| + |c| + 1 < |t| := hl'.eventually_gt_atTop _
  have hl0 : ∀ᶠ t in l, t ≠ 0 := by
    filter_upwards [hev] with t ht
    rintro rfl
    simp at ht
    linarith [abs_nonneg a, abs_nonneg c]
  have h := (tendsto_div_sq_ratio hl hl0 a b c d).log one_ne_zero
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [hev] with t ht
  have h1 : 0 < (t - a) ^ 2 + b ^ 2 := by
    have : t - a ≠ 0 := by
      intro h0
      have : t = a := by linarith
      rw [this] at ht
      linarith [abs_nonneg c]
    positivity
  have h2 : 0 < (t - c) ^ 2 + d ^ 2 := by
    have : t - c ≠ 0 := by
      intro h0
      have : t = c := by linarith
      rw [this] at ht
      linarith [abs_nonneg a]
    positivity
  rw [Real.log_div h1.ne' h2.ne']

theorem tendsto_log_sub_log_atTop (a b c d : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log ((t - a) ^ 2 + b ^ 2) - Real.log ((t - c) ^ 2 + d ^ 2)) atTop
      (𝓝 0) :=
  tendsto_log_sub_log tendsto_inv_atTop_zero
    (tendsto_abs_atTop_atTop.comp tendsto_id) a b c d

theorem tendsto_log_sub_log_atBot (a b c d : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log ((t - a) ^ 2 + b ^ 2) - Real.log ((t - c) ^ 2 + d ^ 2)) atBot
      (𝓝 0) :=
  tendsto_log_sub_log tendsto_inv_atBot_zero
    (tendsto_abs_atBot_atTop.comp tendsto_id) a b c d

theorem tendsto_arctan_sub_div_atTop {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.arctan ((t - a) / b)) atTop (𝓝 (Real.pi / 2)) := by
  have h : Tendsto (fun t : ℝ ↦ (t - a) / b) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_div_const hb |>.congr
      (fun t ↦ by simp [sub_eq_add_neg])
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h

theorem tendsto_arctan_sub_div_atBot {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.arctan ((t - a) / b)) atBot (𝓝 (-(Real.pi / 2))) := by
  have h : Tendsto (fun t : ℝ ↦ (t - a) / b) atBot atBot :=
    (tendsto_atBot_add_const_right _ (-a) tendsto_id).atBot_div_const hb |>.congr
      (fun t ↦ by simp [sub_eq_add_neg])
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h

/-! ## The Poisson kernel -/

theorem poissonKer_eq_cauchyPDFReal {s : ℝ} (hs : 0 ≤ s) (ξ : ℝ) :
    poissonKer s ξ = ProbabilityTheory.cauchyPDFReal ξ s.toNNReal := by
  funext t
  rw [ProbabilityTheory.cauchyPDFReal_def, poissonKer, Real.coe_toNNReal _ hs]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem poissonKer_nonneg {s : ℝ} (hs : 0 ≤ s) (ξ t : ℝ) : 0 ≤ poissonKer s ξ t :=
  div_nonneg hs (by positivity)

theorem poissonKer_pos {s : ℝ} (hs : 0 < s) (ξ t : ℝ) : 0 < poissonKer s ξ t :=
  div_pos hs (by positivity)

theorem poissonKer_le {s : ℝ} (hs : 0 < s) (ξ t : ℝ) : poissonKer s ξ t ≤ 1 / (Real.pi * s) := by
  rw [poissonKer, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (t - ξ))]

theorem continuous_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Continuous (poissonKer s ξ) := by
  unfold poissonKer
  exact continuous_const.div (by fun_prop) (fun t ↦ by positivity)

theorem integrable_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Integrable (poissonKer s ξ) := by
  rw [poissonKer_eq_cauchyPDFReal hs.le]
  exact ProbabilityTheory.integrable_cauchyPDFReal ξ

theorem integral_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) : ∫ t, poissonKer s ξ t = 1 := by
  rw [poissonKer_eq_cauchyPDFReal hs.le]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one ξ (by simpa using hs)

/-! ## Derivatives of the elementary primitives -/

theorem hasDerivAt_log_sq_add (a b t : ℝ) (h : (t - a) ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ Real.log ((t - a) ^ 2 + b ^ 2))
      (2 * (t - a) / ((t - a) ^ 2 + b ^ 2)) t := by
  have := ((((hasDerivAt_id' t).sub_const a).pow 2).add_const (b ^ 2)).log h
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem hasDerivAt_arctan_sub_div (a : ℝ) {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan ((t - a) / b)) (b / ((t - a) ^ 2 + b ^ 2)) t := by
  have := (((hasDerivAt_id' t).sub_const a).div_const b).arctan
  refine this.congr_deriv ?_
  field_simp
  ring

/-! ## The semigroup law -/

theorem semigroup_poly (t a ξ b s : ℝ) :
    (-2 * (a - ξ) * (t - a) + (a - ξ) ^ 2 - b ^ 2 + s ^ 2) * ((t - ξ) ^ 2 + s ^ 2) +
      (2 * (a - ξ) * (t - ξ) + (a - ξ) ^ 2 + b ^ 2 - s ^ 2) * ((t - a) ^ 2 + b ^ 2) =
    ((a - ξ) ^ 2 + (b - s) ^ 2) * ((a - ξ) ^ 2 + (b + s) ^ 2) := by ring

theorem integrable_poissonKer_mul_poissonKer {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (a ξ : ℝ) :
    Integrable fun t ↦ poissonKer b a t * poissonKer s ξ t := by
  refine ((integrable_poissonKer hs ξ).const_mul (1 / (Real.pi * b))).mono'
    ((continuous_poissonKer hb a).mul (continuous_poissonKer hs ξ)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (poissonKer_nonneg hb.le _ _) (poissonKer_nonneg hs.le _ _))]
  exact mul_le_mul_of_nonneg_right (poissonKer_le hb a t) (poissonKer_nonneg hs.le _ _)

theorem integral_poissonKer_mul_poissonKer_of_ne {b s : ℝ} (hb : 0 < b) (hs : 0 < s) {a ξ : ℝ}
    (hne : a ≠ ξ) : ∫ t, poissonKer b a t * poissonKer s ξ t = poissonKer (b + s) ξ a := by
  set u := a - ξ with hu
  have : u ≠ 0 := sub_ne_zero.mpr hne
  set M := u ^ 2 + (b - s) ^ 2
  set N := u ^ 2 + (b + s) ^ 2 with hN_def
  have hM : 0 < M := by positivity
  have hN : 0 < N := by positivity
  have := Real.pi_pos
  set K := b * s / (Real.pi ^ 2 * M * N) with hK
  set K1 := (u ^ 2 - b ^ 2 + s ^ 2) / b with hK1
  set K2 := (u ^ 2 + b ^ 2 - s ^ 2) / s with hK2
  set G : ℝ → ℝ := fun t ↦ K * (-u * (Real.log ((t - a) ^ 2 + b ^ 2) -
      Real.log ((t - ξ) ^ 2 + s ^ 2)) + K1 * Real.arctan ((t - a) / b) +
      K2 * Real.arctan ((t - ξ) / s)) with hG
  have hderiv : ∀ t, HasDerivAt G (poissonKer b a t * poissonKer s ξ t) t := by
    intro t
    have hQ1 : 0 < (t - a) ^ 2 + b ^ 2 := by positivity
    have hQ2 : 0 < (t - ξ) ^ 2 + s ^ 2 := by positivity
    have h := (((((hasDerivAt_log_sq_add a b t hQ1.ne').sub
      (hasDerivAt_log_sq_add ξ s t hQ2.ne')).const_mul (-u)).add
      ((hasDerivAt_arctan_sub_div a hb.ne' t).const_mul K1)).add
      ((hasDerivAt_arctan_sub_div ξ hs.ne' t).const_mul K2)).const_mul K
    convert h using 1
    have hpoly := semigroup_poly t a ξ b s
    rw [← hu] at hpoly
    simp only [poissonKer, hK, hK1, hK2]
    field_simp
    linear_combination (b * s * Real.pi ^ 2) * hpoly
  have htop : Tendsto G atTop (𝓝 (K * (-u * 0 + K1 * (Real.pi / 2) + K2 * (Real.pi / 2)))) :=
    ((((tendsto_log_sub_log_atTop a b ξ s).const_mul (-u)).add
      ((tendsto_arctan_sub_div_atTop hb a).const_mul K1)).add
      ((tendsto_arctan_sub_div_atTop hs ξ).const_mul K2)).const_mul K
  have hbot : Tendsto G atBot
      (𝓝 (K * (-u * 0 + K1 * (-(Real.pi / 2)) + K2 * (-(Real.pi / 2))))) :=
    ((((tendsto_log_sub_log_atBot a b ξ s).const_mul (-u)).add
      ((tendsto_arctan_sub_div_atBot hb a).const_mul K1)).add
      ((tendsto_arctan_sub_div_atBot hs ξ).const_mul K2)).const_mul K
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_poissonKer_mul_poissonKer hb hs a ξ)
    hbot htop]
  simp only [poissonKer, hK, hK1, hK2]
  rw [← hu, ← hN_def]
  field_simp
  ring

theorem continuous_integral_poissonKer_mul_poissonKer {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (ξ : ℝ) :
    Continuous fun a ↦ ∫ t, poissonKer b a t * poissonKer s ξ t := by
  refine continuous_of_dominated (bound := fun t ↦ 1 / (Real.pi * b) * poissonKer s ξ t)
    (fun a ↦ ((continuous_poissonKer hb a).mul (continuous_poissonKer hs ξ)).aestronglyMeasurable)
    (fun a ↦ ae_of_all _ fun t ↦ ?_) ((integrable_poissonKer hs ξ).const_mul _)
    (ae_of_all _ fun t ↦ ?_)
  · rw [Real.norm_of_nonneg
      (mul_nonneg (poissonKer_nonneg hb.le _ _) (poissonKer_nonneg hs.le _ _))]
    exact mul_le_mul_of_nonneg_right (poissonKer_le hb a t) (poissonKer_nonneg hs.le _ _)
  · unfold poissonKer
    exact (continuous_const.div (by fun_prop) (fun a ↦ by positivity)).mul continuous_const

/-- **The semigroup law** `∫ P_b(t − a) P_s(t − ξ) dt = P_{b+s}(a − ξ)`. -/
theorem integral_poissonKer_mul_poissonKer {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (a ξ : ℝ) :
    ∫ t, poissonKer b a t * poissonKer s ξ t = poissonKer (b + s) ξ a := by
  have hR : Continuous fun a ↦ poissonKer (b + s) ξ a := continuous_poissonKer (by linarith) ξ
  have h := Continuous.ext_on (dense_compl_singleton ξ)
    (continuous_integral_poissonKer_mul_poissonKer hb hs ξ) hR
    (fun a ha ↦ integral_poissonKer_mul_poissonKer_of_ne hb hs ha)
  exact congrFun h a

/-! ## Integrability of `log|z − t| P_s(t − ξ)` -/

theorem norm_sub_ofReal_eq (z : ℂ) (t : ℝ) : ‖z - t‖ = √((t - z.re) ^ 2 + |z.im| ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    sq_abs]
  congr 1
  ring

theorem log_norm_sub_ofReal (z : ℂ) (t : ℝ) :
    Real.log ‖z - t‖ = Real.log ((t - z.re) ^ 2 + |z.im| ^ 2) / 2 := by
  rw [norm_sub_ofReal_eq, Real.log_sqrt (by positivity)]

/-- `P_s(v) ≤ C/(1 + |v|)²`. -/
theorem poissonKer_le_div_one_add_abs_sq {s : ℝ} (hs : 0 < s) (v : ℝ) :
    poissonKer s 0 v ≤ 2 * (s + 1 / s) / Real.pi / (1 + |v|) ^ 2 := by
  have := Real.pi_pos
  rw [poissonKer, sub_zero, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by
    nlinarith [sq_abs v, sq_nonneg (1 - |v|)]
  have h2 : s * (2 * (1 + v ^ 2)) ≤ 2 * (s + 1 / s) * (v ^ 2 + s ^ 2) := by
    have : 0 ≤ v ^ 2 / s := by positivity
    have e : 2 * (s + 1 / s) * (v ^ 2 + s ^ 2) = s * (2 * (1 + v ^ 2)) + 2 * s ^ 3 +
        2 * (v ^ 2 / s) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ s ^ 3 := by positivity
    linarith
  calc s * (Real.pi * (1 + |v|) ^ 2) = Real.pi * (s * (1 + |v|) ^ 2) := by ring
    _ ≤ Real.pi * (s * (2 * (1 + v ^ 2))) := by gcongr
    _ ≤ Real.pi * (2 * (s + 1 / s) * (v ^ 2 + s ^ 2)) := by gcongr
    _ = 2 * (s + 1 / s) * (Real.pi * (v ^ 2 + s ^ 2)) := by ring

theorem integrable_log_one_add_abs_mul_poissonKer_zero {s : ℝ} (hs : 0 < s) :
    Integrable fun v : ℝ ↦ Real.log (1 + |v|) * poissonKer s 0 v := by
  set C := 2 * (s + 1 / s) / Real.pi
  have : 0 ≤ C := by positivity
  have hint : Integrable fun v : ℝ ↦ 2 * C * (1 + ‖v‖) ^ (-(3 / 2 : ℝ)) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hint.mono' ?_ (ae_of_all _ fun v ↦ ?_)
  · exact ((Real.measurable_log.comp (by fun_prop)).mul
      (continuous_poissonKer hs 0).measurable).aestronglyMeasurable
  have hw : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
  have hw0 : 0 < 1 + |v| := by linarith
  have hlog0 : 0 ≤ Real.log (1 + |v|) := Real.log_nonneg hw
  have hlog : Real.log (1 + |v|) ≤ 2 * (1 + |v|) ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div hw0.le (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  have hrpow : (1 + |v|) ^ (-(3 / 2 : ℝ)) = (1 + |v|) ^ (1 / 2 : ℝ) / (1 + |v|) ^ 2 := by
    rw [show (-(3 / 2 : ℝ)) = 1 / 2 - 2 by norm_num, Real.rpow_sub hw0, Real.rpow_two]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrpow,
    abs_of_nonneg (mul_nonneg hlog0 (poissonKer_nonneg hs.le _ _))]
  calc Real.log (1 + |v|) * poissonKer s 0 v
      ≤ (2 * (1 + |v|) ^ (1 / 2 : ℝ)) * (C / (1 + |v|) ^ 2) :=
        mul_le_mul hlog (poissonKer_le_div_one_add_abs_sq hs v) (poissonKer_nonneg hs.le _ _)
          (by positivity)
    _ = 2 * C * ((1 + |v|) ^ (1 / 2 : ℝ) / (1 + |v|) ^ 2) := by ring

theorem integrable_log_one_add_abs_mul_poissonKer {s : ℝ} (hs : 0 < s) (c ξ : ℝ) :
    Integrable fun t : ℝ ↦ Real.log (1 + |t - c|) * poissonKer s ξ t := by
  have h1 : Integrable fun t : ℝ ↦ Real.log (1 + |t - ξ|) * poissonKer s ξ t := by
    have := (integrable_log_one_add_abs_mul_poissonKer_zero hs).comp_sub_right ξ
    refine this.congr (ae_of_all _ fun t ↦ ?_)
    simp [poissonKer]
  have h2 : Integrable fun t : ℝ ↦
      (Real.log (1 + |t - ξ|) + Real.log (1 + |c - ξ|)) * poissonKer s ξ t := by
    simp_rw [add_mul]
    exact h1.add ((integrable_poissonKer hs ξ).const_mul _)
  refine h2.mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · exact ((Real.measurable_log.comp (by fun_prop)).mul
      (continuous_poissonKer hs ξ).measurable).aestronglyMeasurable
  have hP := poissonKer_nonneg hs.le ξ t
  have hl0 : 0 ≤ Real.log (1 + |t - c|) := Real.log_nonneg (by linarith [abs_nonneg (t - c)])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl0 hP)]
  refine mul_le_mul_of_nonneg_right ?_ hP
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : |t - c| ≤ |t - ξ| + |c - ξ| := by
    calc |t - c| = |(t - ξ) - (c - ξ)| := by ring_nf
      _ ≤ |t - ξ| + |c - ξ| := abs_sub _ _
  nlinarith [abs_nonneg (t - ξ), abs_nonneg (c - ξ), mul_nonneg (abs_nonneg (t - ξ))
    (abs_nonneg (c - ξ))]

theorem integrableOn_abs_log_sub (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ |Real.log (t - x)|) (Icc (x - 1) (x + 1)) := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).comp_sub_right x
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h
  have e : Icc (-1 + x) (1 + x) = Icc (x - 1) (x + 1) := by
    congr 1 <;> ring
  rw [e] at h
  exact h.abs

/-- The scalar bound behind Lemma 1.3: for `t ≠ Re z`,
`|log|z − t|| ≤ χ_{|t − x| ≤ 1} |log|t − x|| + log(1 + |t − x|) + log(1 + |y|)`. -/
theorem abs_log_norm_sub_le (z : ℂ) {t : ℝ} (ht : t ≠ z.re) :
    |Real.log ‖z - t‖| ≤ (Icc (z.re - 1) (z.re + 1)).indicator (fun t ↦ |Real.log (t - z.re)|) t +
      (Real.log (1 + |t - z.re|) + Real.log (1 + |z.im|)) := by
  set d := |t - z.re| with hd
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr ht)
  have hnorm : ‖z - t‖ = √(d ^ 2 + |z.im| ^ 2) := by rw [norm_sub_ofReal_eq, hd, sq_abs (t - z.re)]
  have hr_ge : d ≤ ‖z - t‖ := by
    rw [hnorm]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg |z.im|])
  have hr_le : ‖z - t‖ ≤ (1 + d) * (1 + |z.im|) := by
    rw [hnorm, Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg z.im, mul_nonneg hd0.le (abs_nonneg z.im)]
  have hr0 : 0 < ‖z - t‖ := hd0.trans_le hr_ge
  have hup : Real.log ‖z - t‖ ≤ Real.log (1 + d) + Real.log (1 + |z.im|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log hr0 hr_le
  have hlow : Real.log d ≤ Real.log ‖z - t‖ := Real.log_le_log hd0 hr_ge
  have hA : 0 ≤ Real.log (1 + d) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ Real.log (1 + |z.im|) := Real.log_nonneg (by linarith [abs_nonneg z.im])
  have hlogd : Real.log (t - z.re) = Real.log d := by rw [hd, Real.log_abs]
  by_cases hmem : t ∈ Icc (z.re - 1) (z.re + 1)
  · rw [indicator_of_mem hmem, hlogd]
    rw [abs_le]
    constructor
    · have := neg_abs_le (Real.log d)
      linarith
    · have := abs_nonneg (Real.log d)
      linarith
  · rw [indicator_of_notMem hmem, zero_add]
    have hd1 : 1 < d := by
      simp only [mem_Icc, not_and_or, not_le] at hmem
      rw [hd]
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have : 0 ≤ Real.log ‖z - t‖ := hlow.trans' (Real.log_nonneg hd1.le)
    rw [abs_of_nonneg this]
    exact hup

/-- **Lemma 1.3**: `t ↦ log|z − t| P_s(t − ξ)` is integrable. -/
theorem integrable_log_norm_sub_mul_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    Integrable fun t : ℝ ↦ Real.log ‖z - t‖ * poissonKer s ξ t := by
  have hg : Integrable fun t : ℝ ↦
      (Icc (z.re - 1) (z.re + 1)).indicator (fun t ↦ |Real.log (t - z.re)|) t / (Real.pi * s) +
        (Real.log (1 + |t - z.re|) + Real.log (1 + |z.im|)) * poissonKer s ξ t := by
    refine Integrable.add ?_ ?_
    · exact ((integrableOn_abs_log_sub z.re).integrable_indicator measurableSet_Icc).div_const _
    · simp_rw [add_mul]
      exact (integrable_log_one_add_abs_mul_poissonKer hs z.re ξ).add
        ((integrable_poissonKer hs ξ).const_mul _)
  refine hg.mono' ?_ ?_
  · exact ((Real.measurable_log.comp (by fun_prop)).mul
      (continuous_poissonKer hs ξ).measurable).aestronglyMeasurable
  have hnull : ∀ᵐ t : ℝ, t ≠ z.re := by
    simp [ae_iff]
  filter_upwards [hnull] with t ht
  have hP := poissonKer_nonneg hs.le ξ t
  have hPle := poissonKer_le hs ξ t
  have hb := abs_log_norm_sub_le z ht
  have hi : 0 ≤ (Icc (z.re - 1) (z.re + 1)).indicator (fun t ↦ |Real.log (t - z.re)|) t :=
    indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP]
  calc |Real.log ‖z - t‖| * poissonKer s ξ t
      ≤ ((Icc (z.re - 1) (z.re + 1)).indicator (fun t ↦ |Real.log (t - z.re)|) t +
          (Real.log (1 + |t - z.re|) + Real.log (1 + |z.im|))) * poissonKer s ξ t :=
        mul_le_mul_of_nonneg_right hb hP
    _ ≤ (Icc (z.re - 1) (z.re + 1)).indicator (fun t ↦ |Real.log (t - z.re)|) t /
          (Real.pi * s) +
        (Real.log (1 + |t - z.re|) + Real.log (1 + |z.im|)) * poissonKer s ξ t := by
        rw [add_mul]
        gcongr
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hPle hi

/-! ## The Poisson identity -/

/-- `L(a, b) = ∫ ½ log((t − a)² + b²) P_s(t − ξ) dt`. -/
def logPot (s ξ a b : ℝ) : ℝ :=
  ∫ t, Real.log ((t - a) ^ 2 + b ^ 2) / 2 * poissonKer s ξ t

theorem integrable_logPot_integrand {s : ℝ} (hs : 0 < s) (ξ a b : ℝ) :
    Integrable fun t ↦ Real.log ((t - a) ^ 2 + b ^ 2) / 2 * poissonKer s ξ t := by
  have := integrable_log_norm_sub_mul_poissonKer hs ξ ((a : ℂ) + (b : ℂ) * Complex.I)
  refine this.congr (ae_of_all _ fun t ↦ ?_)
  simp only
  rw [log_norm_sub_ofReal]
  simp [sq_abs]

theorem ae_ne_pt_real (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  simp [ae_iff]

/-- FTC in the height: `∫_c^b β/((t − a)² + β²) dβ = ½ log((t−a)² + b²) − ½ log((t−a)² + c²)`. -/
theorem integral_height_deriv {a t : ℝ} (ht : t ≠ a) (c b : ℝ) :
    ∫ β in c..b, β / ((t - a) ^ 2 + β ^ 2) =
      Real.log ((t - a) ^ 2 + b ^ 2) / 2 - Real.log ((t - a) ^ 2 + c ^ 2) / 2 := by
  have : t - a ≠ 0 := sub_ne_zero.mpr ht
  have hpos : ∀ β : ℝ, 0 < (t - a) ^ 2 + β ^ 2 := fun β ↦ by positivity
  have hderiv : ∀ β : ℝ, HasDerivAt (fun β ↦ Real.log ((t - a) ^ 2 + β ^ 2) / 2)
      (β / ((t - a) ^ 2 + β ^ 2)) β := by
    intro β
    have := ((((hasDerivAt_id' β).pow 2).const_add ((t - a) ^ 2)).log (hpos β).ne').div_const 2
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun β _ ↦ hderiv β)]
  exact (continuous_id.div (by fun_prop) (fun β ↦ (hpos β).ne')).intervalIntegrable _ _

theorem integral_shifted_deriv {u s c b : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hcb : c ≤ b) :
    ∫ β in c..b, (β + s) / (u ^ 2 + (β + s) ^ 2) =
      Real.log (u ^ 2 + (b + s) ^ 2) / 2 - Real.log (u ^ 2 + (c + s) ^ 2) / 2 := by
  have hpos : ∀ β ∈ uIcc c b, 0 < u ^ 2 + (β + s) ^ 2 := fun β hβ ↦ by
    rw [uIcc_of_le hcb] at hβ
    have : 0 < β + s := by linarith [hβ.1]
    positivity
  have hderiv : ∀ β ∈ uIcc c b, HasDerivAt (fun β ↦ Real.log (u ^ 2 + (β + s) ^ 2) / 2)
      ((β + s) / (u ^ 2 + (β + s) ^ 2)) β := by
    intro β hβ
    have := ((((hasDerivAt_id' β).add_const s).pow 2).const_add (u ^ 2)).log
      (hpos β hβ).ne' |>.div_const 2
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  refine ContinuousOn.intervalIntegrable ?_
  exact (continuousOn_id.add continuousOn_const).div (by fun_prop) (fun β hβ ↦ (hpos β hβ).ne')

/-- Step 1 of Lemma 1.4: `L(a, b) − L(a, c) = ½ log((a−ξ)² + (b+s)²) − ½ log((a−ξ)² + (c+s)²)`
(Fubini in `(β, t)` and the semigroup law). -/
theorem logPot_sub {s : ℝ} (hs : 0 < s) (ξ a : ℝ) {c b : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    logPot s ξ a b - logPot s ξ a c =
      Real.log ((a - ξ) ^ 2 + (b + s) ^ 2) / 2 - Real.log ((a - ξ) ^ 2 + (c + s) ^ 2) / 2 := by
  set F : ℝ → ℝ → ℝ := fun β t ↦ β / ((t - a) ^ 2 + β ^ 2) * poissonKer s ξ t with hF
  have hFpk : ∀ β, 0 < β → ∀ t, F β t = Real.pi * (poissonKer β a t * poissonKer s ξ t) := by
    intro β hβ t
    simp only [hF, poissonKer]
    have : 0 < (t - a) ^ 2 + β ^ 2 := by positivity
    field_simp
  have hinner : ∀ β, 0 < β → ∫ t, F β t = (β + s) / ((a - ξ) ^ 2 + (β + s) ^ 2) := by
    intro β hβ
    simp_rw [hFpk β hβ]
    rw [integral_const_mul, integral_poissonKer_mul_poissonKer hβ hs, poissonKer]
    field_simp
  have h1 : logPot s ξ a b - logPot s ξ a c = ∫ t, ∫ β in c..b, F β t := by
    rw [logPot, logPot, ← integral_sub (integrable_logPot_integrand hs ξ a b)
      (integrable_logPot_integrand hs ξ a c)]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_pt_real a] with t ht
    simp only [hF]
    rw [intervalIntegral.integral_mul_const, integral_height_deriv ht]
    ring
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (uIoc c b)).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hF, poissonKer, Function.uncurry_def]
    fun_prop
  have hint : Integrable (Function.uncurry F) ((volume.restrict (uIoc c b)).prod volume) := by
    rw [integrable_prod_iff hmeas]
    rw [uIoc_of_le hcb]
    constructor
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun β hβ ↦ ?_
      have hβ0 : 0 < β := hc.trans_lt hβ.1
      simp only [Function.uncurry_apply_pair]
      simp_rw [hFpk β hβ0]
      exact (integrable_poissonKer_mul_poissonKer hβ0 hs a ξ).const_mul _
    · have hcont : ContinuousOn (fun β ↦ (β + s) / ((a - ξ) ^ 2 + (β + s) ^ 2)) (Icc c b) := by
        refine (continuousOn_id.add continuousOn_const).div (by fun_prop) (fun β hβ ↦ ?_)
        have : 0 < β + s := by linarith [hβ.1]
        positivity
      refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun β hβ ↦ ?_
      have hβ0 : 0 < β := hc.trans_lt hβ.1
      simp only [Function.uncurry_apply_pair]
      rw [← hinner β hβ0]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only
      rw [Real.norm_of_nonneg]
      simp only [hF]
      exact mul_nonneg (div_nonneg hβ0.le (by positivity)) (poissonKer_nonneg hs.le _ _)
  rw [h1, ← intervalIntegral_integral_swap hint]
  rw [intervalIntegral.integral_congr_ae (g := fun β ↦ (β + s) / ((a - ξ) ^ 2 + (β + s) ^ 2))]
  · exact integral_shifted_deriv hs hc hcb
  · refine ae_of_all _ fun β hβ ↦ ?_
    rw [uIoc_of_le hcb] at hβ
    exact hinner β (hc.trans_lt hβ.1)

/-- Step 2 of Lemma 1.4: `L(a, b) − log b → 0` as `b → ∞` (dominated convergence). -/
theorem tendsto_logPot_sub_log {s : ℝ} (hs : 0 < s) (ξ a : ℝ) :
    Tendsto (fun b ↦ logPot s ξ a b - Real.log (b ^ 2) / 2) atTop (𝓝 0) := by
  set F : ℝ → ℝ → ℝ := fun b t ↦
    (Real.log ((t - a) ^ 2 + b ^ 2) - Real.log (b ^ 2)) / 2 * poissonKer s ξ t with hF
  have heq : ∀ b, ∫ t, F b t = logPot s ξ a b - Real.log (b ^ 2) / 2 := by
    intro b
    have : ∀ t, F b t = Real.log ((t - a) ^ 2 + b ^ 2) / 2 * poissonKer s ξ t -
        Real.log (b ^ 2) / 2 * poissonKer s ξ t := fun t ↦ by simp only [hF]; ring
    simp_rw [this]
    rw [integral_sub (integrable_logPot_integrand hs ξ a b)
        ((integrable_poissonKer hs ξ).const_mul _),
      integral_const_mul, integral_poissonKer hs, mul_one, logPot]
  have hlim : Tendsto (fun b ↦ ∫ t, F b t) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ Real.log ((t - a) ^ 2 + 1 ^ 2) / 2 * poissonKer s ξ t) ?_ ?_
      (integrable_logPot_integrand hs ξ a 1) ?_
    · refine Eventually.of_forall fun b ↦ ?_
      refine Measurable.aestronglyMeasurable ?_
      simp only [hF, poissonKer]
      fun_prop
    · filter_upwards [eventually_ge_atTop 1] with b hb
      refine ae_of_all _ fun t ↦ ?_
      have hb2 : 1 ≤ b ^ 2 := by nlinarith
      have hP := poissonKer_nonneg hs.le ξ t
      have hlow : Real.log (b ^ 2) ≤ Real.log ((t - a) ^ 2 + b ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (t - a)])
      have hup : Real.log ((t - a) ^ 2 + b ^ 2) ≤ Real.log ((t - a) ^ 2 + 1 ^ 2) +
          Real.log (b ^ 2) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (t - a)])
      have hle : (Real.log ((t - a) ^ 2 + b ^ 2) - Real.log (b ^ 2)) / 2 ≤
          Real.log ((t - a) ^ 2 + 1 ^ 2) / 2 := by
        simp only [one_pow] at hup ⊢
        linarith
      simp only [hF]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hP)]
      exact mul_le_mul_of_nonneg_right hle hP
    · refine ae_of_all _ fun t ↦ ?_
      have h := ((tendsto_log_sub_log_atTop 0 (t - a) 0 0).div_const 2).mul_const (poissonKer s ξ t)
      simp only [zero_div, zero_mul] at h
      refine h.congr fun b ↦ ?_
      simp only [hF, sub_zero]
      ring_nf
  rw [integral_zero] at hlim
  exact hlim.congr heq

/-- `L(a, b) = ½ log((a − ξ)² + (b + s)²)` for `b ≥ 0`. -/
theorem logPot_eq {s : ℝ} (hs : 0 < s) (ξ a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    logPot s ξ a b = Real.log ((a - ξ) ^ 2 + (b + s) ^ 2) / 2 := by
  set D : ℝ → ℝ := fun b ↦ logPot s ξ a b - Real.log ((a - ξ) ^ 2 + (b + s) ^ 2) / 2 with hD
  have hconst : ∀ b, 0 ≤ b → D b = D 0 := fun b hb ↦ by
    have := logPot_sub hs ξ a le_rfl hb
    simp only [hD]
    linarith
  have hlim : Tendsto D atTop (𝓝 0) := by
    have h1 := tendsto_logPot_sub_log hs ξ a
    have h2 : Tendsto (fun b ↦ Real.log ((a - ξ) ^ 2 + (b + s) ^ 2) / 2 - Real.log (b ^ 2) / 2)
        atTop (𝓝 0) := by
      have := (tendsto_log_sub_log_atTop (-s) (a - ξ) 0 0).div_const 2
      rw [zero_div] at this
      refine this.congr fun b ↦ ?_
      ring_nf
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr fun b ↦ ?_
    simp only [hD]
    ring
  have hD0 : D 0 = 0 := by
    have : Tendsto D atTop (𝓝 (D 0)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun b hb ↦ (hconst b hb).symm)
    exact tendsto_nhds_unique this hlim
  have := hconst b hb
  simp only [hD] at this hD0
  linarith

/-- **Poisson identity** (p. 408, used implicitly):
`∫ log|z − t| P_s(t − ξ) dt = log|Re z − ξ + i(|Im z| + s)|` for every `z ∈ ℂ` (including real
`z`, where the integrand has a logarithmic singularity). -/
theorem integral_log_norm_sub_mul_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    ∫ t : ℝ, Real.log ‖z - t‖ * poissonKer s ξ t =
      Real.log ‖((z.re - ξ : ℝ) : ℂ) + ((|z.im| + s : ℝ) : ℂ) * Complex.I‖ := by
  rw [log_norm_add_mul_I]
  have : (fun t : ℝ ↦ Real.log ‖z - t‖ * poissonKer s ξ t) =
      fun t ↦ Real.log ((t - z.re) ^ 2 + |z.im| ^ 2) / 2 * poissonKer s ξ t :=
    funext fun t ↦ by rw [log_norm_sub_ofReal]
  rw [this, ← logPot, logPot_eq hs ξ z.re (abs_nonneg _)]

/-! ## The principal value `PV ∫ P_s(t − ξ) dt/t` -/

/-- `c(s, ξ) = ∫ (1 − χ_{[−1,1]}(t)) P_s(t − ξ) dt / t`: the coefficient of `Re z` in the
potential `U_{P_s(·−ξ)}` of Lemma 3's form, and the corrected convergence factor of `F_A`
(NOTEBOOK N-04). -/
def poissonConv (s ξ : ℝ) : ℝ :=
  ∫ t : ℝ, (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * (t⁻¹ * poissonKer s ξ t)

/-- The primitive of `t⁻¹ P_s(t − ξ)` on `t ≠ 0`. -/
def pvPrim (s ξ t : ℝ) : ℝ :=
  s / (Real.pi * (ξ ^ 2 + s ^ 2)) * ((Real.log ((t - 0) ^ 2 + 0 ^ 2) -
    Real.log ((t - ξ) ^ 2 + s ^ 2)) / 2 + ξ / s * Real.arctan ((t - ξ) / s))

/-- The smooth primitive of `(P_s(t − ξ) − P_s(−t − ξ))/t`. -/
def pvSym (s ξ t : ℝ) : ℝ :=
  s / (Real.pi * (ξ ^ 2 + s ^ 2)) * ((Real.log ((t - -ξ) ^ 2 + s ^ 2) -
    Real.log ((t - ξ) ^ 2 + s ^ 2)) / 2 +
      ξ / s * (Real.arctan ((t - ξ) / s) + Real.arctan ((t - -ξ) / s)))

/-- The integrand `(P_s(t − ξ) − P_s(−t − ξ))/t` without the removable singularity. -/
def pvKer (s ξ t : ℝ) : ℝ :=
  4 * s * ξ / (Real.pi * (((t - ξ) ^ 2 + s ^ 2) * ((t + ξ) ^ 2 + s ^ 2)))

theorem pvKer_eq {s : ℝ} (hs : 0 < s) (ξ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (poissonKer s ξ t - poissonKer s ξ (-t)) / t = pvKer s ξ t := by
  have : 0 < (t - ξ) ^ 2 + s ^ 2 := by positivity
  have : 0 < (t + ξ) ^ 2 + s ^ 2 := by positivity
  have : 0 < (-t - ξ) ^ 2 + s ^ 2 := by positivity
  have e : (-t - ξ) ^ 2 + s ^ 2 = (t + ξ) ^ 2 + s ^ 2 := by ring
  simp only [poissonKer, pvKer, e]
  field_simp
  ring

theorem continuous_pvKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Continuous (pvKer s ξ) := by
  unfold pvKer
  refine continuous_const.div (by fun_prop) (fun t ↦ ?_)
  have : 0 < (t - ξ) ^ 2 + s ^ 2 := by positivity
  have : 0 < (t + ξ) ^ 2 + s ^ 2 := by positivity
  positivity

theorem hasDerivAt_pvSym {s : ℝ} (hs : 0 < s) (ξ t : ℝ) :
    HasDerivAt (pvSym s ξ) (pvKer s ξ t) t := by
  have h1 : 0 < (t - ξ) ^ 2 + s ^ 2 := by positivity
  have h2 : 0 < (t - -ξ) ^ 2 + s ^ 2 := by positivity
  have h := ((((hasDerivAt_log_sq_add (-ξ) s t h2.ne').sub
    (hasDerivAt_log_sq_add ξ s t h1.ne')).div_const 2).add
    (((hasDerivAt_arctan_sub_div ξ hs.ne' t).add
      (hasDerivAt_arctan_sub_div (-ξ) hs.ne' t)).const_mul (ξ / s))).const_mul
    (s / (Real.pi * (ξ ^ 2 + s ^ 2)))
  refine h.congr_deriv ?_
  have : 0 < ξ ^ 2 + s ^ 2 := by positivity
  simp only [pvKer, sub_neg_eq_add] at h2 ⊢
  field_simp
  ring

theorem integral_poissonKer_sub_div_eq {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t
      = ∫ t in (0 : ℝ)..1, pvKer s ξ t := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  rw [uIoc_of_le zero_le_one] at ht
  exact pvKer_eq hs ξ ht.1.ne'

theorem integral_pvKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    ∫ t in (0 : ℝ)..1, pvKer s ξ t = pvSym s ξ 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_pvSym hs ξ t)
    ((continuous_pvKer hs ξ).intervalIntegrable _ _)]
  have : pvSym s ξ 0 = 0 := by
    simp only [pvSym, zero_sub, sub_neg_eq_add, zero_add, neg_div, Real.arctan_neg, neg_sq]
    ring
  rw [this, sub_zero]

theorem hasDerivAt_pvPrim {s : ℝ} (hs : 0 < s) (ξ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (pvPrim s ξ) (t⁻¹ * poissonKer s ξ t) t := by
  have h0 : (t - 0) ^ 2 + 0 ^ 2 ≠ 0 := by simp [ht]
  have h1 : 0 < (t - ξ) ^ 2 + s ^ 2 := by positivity
  have h := ((((hasDerivAt_log_sq_add 0 0 t h0).sub
    (hasDerivAt_log_sq_add ξ s t h1.ne')).div_const 2).add
    ((hasDerivAt_arctan_sub_div ξ hs.ne' t).const_mul (ξ / s))).const_mul
    (s / (Real.pi * (ξ ^ 2 + s ^ 2)))
  refine h.congr_deriv ?_
  have : 0 < ξ ^ 2 + s ^ 2 := by positivity
  simp only [poissonKer, sub_zero]
  field_simp
  ring

theorem tendsto_pvPrim_atTop {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    Tendsto (pvPrim s ξ) atTop (𝓝 (ξ / (2 * (ξ ^ 2 + s ^ 2)))) := by
  have h := ((((tendsto_log_sub_log_atTop 0 0 ξ s).div_const 2).add
    ((tendsto_arctan_sub_div_atTop hs ξ).const_mul (ξ / s))).const_mul
    (s / (Real.pi * (ξ ^ 2 + s ^ 2))))
  have : 0 < ξ ^ 2 + s ^ 2 := by positivity
  have e : ξ / (2 * (ξ ^ 2 + s ^ 2)) =
      s / (Real.pi * (ξ ^ 2 + s ^ 2)) * (0 / 2 + ξ / s * (Real.pi / 2)) := by
    field_simp
    ring
  rw [e]
  exact h

theorem tendsto_pvPrim_atBot {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    Tendsto (pvPrim s ξ) atBot (𝓝 (-(ξ / (2 * (ξ ^ 2 + s ^ 2))))) := by
  have h := ((((tendsto_log_sub_log_atBot 0 0 ξ s).div_const 2).add
    ((tendsto_arctan_sub_div_atBot hs ξ).const_mul (ξ / s))).const_mul
    (s / (Real.pi * (ξ ^ 2 + s ^ 2))))
  have : 0 < ξ ^ 2 + s ^ 2 := by positivity
  have e : -(ξ / (2 * (ξ ^ 2 + s ^ 2))) =
      s / (Real.pi * (ξ ^ 2 + s ^ 2)) * (0 / 2 + ξ / s * -(Real.pi / 2)) := by
    field_simp
    ring
  rw [e]
  exact h

theorem abs_inv_mul_poissonKer_le {s : ℝ} (hs : 0 < s) (ξ : ℝ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖t⁻¹ * poissonKer s ξ t‖ ≤ poissonKer s ξ t := by
  rw [norm_mul, Real.norm_of_nonneg (poissonKer_nonneg hs.le _ _), norm_inv, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (poissonKer_nonneg hs.le _ _) (inv_le_one_of_one_le₀ ht)

theorem integrableOn_inv_mul_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hS1 : ∀ t ∈ S, 1 ≤ |t|) :
    IntegrableOn (fun t ↦ t⁻¹ * poissonKer s ξ t) S := by
  refine (integrable_poissonKer hs ξ).integrableOn.mono' ?_ ?_
  · exact (measurable_inv.mul (continuous_poissonKer hs ξ).measurable).aestronglyMeasurable
  · rw [ae_restrict_iff' hS]
    exact ae_of_all _ fun t ht ↦ abs_inv_mul_poissonKer_le hs ξ (hS1 t ht)

/-- `c(s, ξ) = ξ/ρ² − (Q(1) − Q(−1))` with the primitive `Q`. -/
theorem poissonConv_eq_pvPrim {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    poissonConv s ξ = ξ / (ξ ^ 2 + s ^ 2) - (pvPrim s ξ 1 - pvPrim s ξ (-1)) := by
  set g : ℝ → ℝ := fun t ↦ t⁻¹ * poissonKer s ξ t
  set f : ℝ → ℝ := fun t ↦ (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * g t with hf
  have hfIio : ∀ t ∈ Iio (-1 : ℝ), f t = g t := fun t ht ↦ by
    have : t ∉ Icc (-1 : ℝ) 1 := fun h ↦ absurd h.1 (not_le.mpr ht)
    simp [hf, indicator_of_notMem this]
  have hfIoi : ∀ t ∈ Ioi (1 : ℝ), f t = g t := fun t ht ↦ by
    have : t ∉ Icc (-1 : ℝ) 1 := fun h ↦ absurd h.2 (not_le.mpr ht)
    simp [hf, indicator_of_notMem this]
  have hfIcc : ∀ t ∈ Icc (-1 : ℝ) 1, f t = 0 := fun t ht ↦ by
    simp [hf, indicator_of_mem ht]
  have habs1 : ∀ t ∈ Iio (-1 : ℝ), 1 ≤ |t| := fun t ht ↦ by
    rw [abs_of_neg (by linarith [mem_Iio.mp ht])]; linarith [mem_Iio.mp ht]
  have habs2 : ∀ t ∈ Ioi (1 : ℝ), 1 ≤ |t| := fun t ht ↦ by
    rw [abs_of_pos (by linarith [mem_Ioi.mp ht])]; linarith [mem_Ioi.mp ht]
  have habs3 : ∀ t ∈ Iic (-1 : ℝ), 1 ≤ |t| := fun t ht ↦ by
    rw [abs_of_neg (by linarith [mem_Iic.mp ht])]; linarith [mem_Iic.mp ht]
  have hgIio := integrableOn_inv_mul_poissonKer hs ξ measurableSet_Iio habs1
  have hgIoi := integrableOn_inv_mul_poissonKer hs ξ measurableSet_Ioi habs2
  have hgIic := integrableOn_inv_mul_poissonKer hs ξ measurableSet_Iic habs3
  have hfIio' : IntegrableOn f (Iio (-1)) := hgIio.congr_fun (fun t ht ↦ (hfIio t ht).symm)
    measurableSet_Iio
  have hfIoi' : IntegrableOn f (Ioi 1) := hgIoi.congr_fun (fun t ht ↦ (hfIoi t ht).symm)
    measurableSet_Ioi
  have hfIcc' : IntegrableOn f (Icc (-1) 1) :=
    (integrableOn_zero).congr_fun (fun t ht ↦ (hfIcc t ht).symm) measurableSet_Icc
  have hsplit : poissonConv s ξ = (∫ t in Iio (-1 : ℝ), g t) + ∫ t in Ioi (1 : ℝ), g t := by
    have e1 : poissonConv s ξ = (∫ t in Iio (-1 : ℝ), f t) + ∫ t in Ici (-1 : ℝ), f t :=
      (intervalIntegral.integral_Iio_add_Ici hfIio' (by
        rw [← Icc_union_Ioi_eq_Ici (by norm_num : (-1 : ℝ) ≤ 1)]
        exact hfIcc'.union hfIoi')).symm
    have e2 : ∫ t in Ici (-1 : ℝ), f t
        = (∫ t in Icc (-1 : ℝ) 1, f t) + ∫ t in Ioi (1 : ℝ), f t := by
      rw [← Icc_union_Ioi_eq_Ici (by norm_num : (-1 : ℝ) ≤ 1)]
      exact setIntegral_union (disjoint_left.mpr fun t h1 h2 ↦ absurd h1.2 (not_le.mpr h2))
        measurableSet_Ioi hfIcc' hfIoi'
    have e3 : ∫ t in Icc (-1 : ℝ) 1, f t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Icc hfIcc]
      simp
    rw [e1, e2, e3, zero_add, setIntegral_congr_fun measurableSet_Iio hfIio,
      setIntegral_congr_fun measurableSet_Ioi hfIoi]
  have hIoi : ∫ t in Ioi (1 : ℝ), g t = ξ / (2 * (ξ ^ 2 + s ^ 2)) - pvPrim s ξ 1 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht ↦ hasDerivAt_pvPrim hs ξ
      (by linarith [mem_Ici.mp ht])) hgIoi (tendsto_pvPrim_atTop hs ξ)
  have hIic : ∫ t in Iic (-1 : ℝ), g t = pvPrim s ξ (-1) - -(ξ / (2 * (ξ ^ 2 + s ^ 2))) :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t ht ↦ hasDerivAt_pvPrim hs ξ
      (by linarith [mem_Iic.mp ht])) hgIic (tendsto_pvPrim_atBot hs ξ)
  rw [hsplit, ← integral_Iic_eq_integral_Iio, hIoi, hIic]
  have : 0 < ξ ^ 2 + s ^ 2 := by positivity
  field_simp
  ring

theorem pvPrim_sub_eq_pvSym (s ξ : ℝ) :
    pvPrim s ξ 1 - pvPrim s ξ (-1) = pvSym s ξ 1 := by
  have e1 : (-1 - ξ) / s = -((1 - -ξ) / s) := by ring
  have e2 : (-1 - ξ) ^ 2 + s ^ 2 = (1 - -ξ) ^ 2 + s ^ 2 := by ring
  simp only [pvPrim, pvSym, e1, e2, Real.arctan_neg]
  norm_num
  ring

/-- **The principal value** `PV ∫ P_s(t − ξ) dt/t = ξ/(ξ² + s²) = Re(1/(ξ + is))`, written as
`c(s, ξ) = ξ/(ξ² + s²) − ∫_0^1 (P_s(t − ξ) − P_s(−t − ξ)) dt/t`; the last integral is
`PV ∫_{−1}^{1} P_s(t − ξ) dt/t`, the paper's `κ_λ` of NOTEBOOK N-04. -/
theorem poissonConv_eq {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    poissonConv s ξ = ξ / (ξ ^ 2 + s ^ 2) -
      ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t := by
  rw [poissonConv_eq_pvPrim hs, integral_poissonKer_sub_div_eq hs, integral_pvKer hs,
    pvPrim_sub_eq_pvSym]

theorem integral_poissonKer_sub_div_pos {s ξ : ℝ} (hs : 0 < s) (hξ : 0 < ξ) :
    0 < ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t := by
  rw [integral_poissonKer_sub_div_eq hs]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_pvKer hs ξ).intervalIntegrable _ _) (fun t _ ↦ ?_) zero_lt_one
  unfold pvKer
  positivity

theorem pvKer_denom_ge {s ξ t : ℝ} (hρ : 4 ≤ ξ ^ 2 + s ^ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ξ ^ 2 + s ^ 2) ^ 2 / 2 ≤ ((t - ξ) ^ 2 + s ^ 2) * ((t + ξ) ^ 2 + s ^ 2) := by
  have e : ((t - ξ) ^ 2 + s ^ 2) * ((t + ξ) ^ 2 + s ^ 2) =
      (t ^ 2 + (ξ ^ 2 + s ^ 2)) ^ 2 - 4 * t ^ 2 * ξ ^ 2 := by ring
  rw [e]
  set P := ξ ^ 2 + s ^ 2
  have : ξ ^ 2 ≤ P := by simp only [P]; nlinarith [sq_nonneg s]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have h1 : 4 * t ^ 2 * ξ ^ 2 ≤ 4 * t ^ 2 * P := by
    have : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have : 2 * t ^ 2 * P ≤ 2 * P := by nlinarith
  nlinarith [sq_nonneg (t ^ 2)]

theorem abs_poissonConv_sub_le {s : ℝ} (hs : 0 < s) {ξ : ℝ} (hρ : 4 ≤ ξ ^ 2 + s ^ 2) :
    |poissonConv s ξ - ξ / (ξ ^ 2 + s ^ 2)| ≤ 11 * s / Real.sqrt (ξ ^ 2 + s ^ 2) ^ 3 := by
  rw [poissonConv_eq hs, sub_sub_cancel_left, abs_neg, integral_poissonKer_sub_div_eq hs]
  set P := ξ ^ 2 + s ^ 2 with hP
  set r := Real.sqrt P
  have hP0 : 0 < P := by positivity
  have : 0 < r := Real.sqrt_pos.mpr hP0
  have hr2 : r ^ 2 = P := Real.sq_sqrt hP0.le
  have hξr : |ξ| ≤ r := Real.abs_le_sqrt (by simp only [hP]; nlinarith [sq_nonneg s])
  have hbound : ∀ t ∈ Ι (0 : ℝ) 1, ‖pvKer s ξ t‖ ≤ 11 * s / r ^ 3 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hD := pvKer_denom_ge hρ ht.1.le ht.2
    have : 0 < ((t - ξ) ^ 2 + s ^ 2) * ((t + ξ) ^ 2 + s ^ 2) := by positivity
    have hpi := Real.pi_gt_three
    rw [Real.norm_eq_abs, pvKer, abs_div, abs_mul (4 * s) ξ,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * s),
      abs_of_pos (by positivity : 0 < Real.pi * (((t - ξ) ^ 2 + s ^ 2) * ((t + ξ) ^ 2 + s ^ 2))),
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * s * |ξ| * r ^ 3 ≤ 4 * s * r * r ^ 3 := by gcongr
      _ = 4 * s * P ^ 2 := by rw [← hr2]; ring
      _ ≤ 11 * s * (3 * (P ^ 2 / 2)) := by nlinarith [sq_nonneg P]
      _ ≤ 11 * s * (Real.pi * (((t - ξ) ^ 2 + s ^ 2) * ((t + ξ) ^ 2 + s ^ 2))) := by
        gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at this
  simpa using this

/-! ## The potential of one Poisson kernel -/

theorem integrable_poissonConv_integrand {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    Integrable fun t : ℝ ↦ (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * (t⁻¹ * poissonKer s ξ t) := by
  refine (integrable_poissonKer hs ξ).mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact (measurable_const.sub (measurable_one.indicator measurableSet_Icc)).mul
      (measurable_inv.mul (continuous_poissonKer hs ξ).measurable)
  · by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · simp [indicator_of_mem ht, poissonKer_nonneg hs.le]
    · rw [indicator_of_notMem ht, sub_zero, one_mul]
      refine abs_inv_mul_poissonKer_le hs ξ ?_
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith

/-- **Lemma 1.7** (explicit form): the potential of `P_s(· − ξ)`. -/
theorem integral_multU_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    ∫ t : ℝ, (Real.log ‖1 - z / t‖ + (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * (z / t).re) *
        poissonKer s ξ t =
      Real.log ‖((z.re - ξ : ℝ) : ℂ) + ((|z.im| + s : ℝ) : ℂ) * Complex.I‖ -
        Real.log ‖(ξ : ℂ) + (s : ℂ) * Complex.I‖ + z.re * poissonConv s ξ := by
  have hae : ∀ᵐ t : ℝ, (Real.log ‖1 - z / t‖ + (1 - (Icc (-1 : ℝ) 1).indicator 1 t) *
      (z / t).re) * poissonKer s ξ t = Real.log ‖z - t‖ * poissonKer s ξ t -
        Real.log ‖(0 : ℂ) - t‖ * poissonKer s ξ t +
        z.re * ((1 - (Icc (-1 : ℝ) 1).indicator 1 t) * (t⁻¹ * poissonKer s ξ t)) := by
    filter_upwards [ae_ne_pt_real 0, ae_ne_pt_real z.re] with t ht0 htz
    have hzt : z - t ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
      exact htz (by linarith)
    have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have h1 : (1 : ℂ) - z / t = -((z - t) / t) := by field_simp; ring
    have h2 : Real.log ‖1 - z / t‖ = Real.log ‖z - t‖ - Real.log ‖(0 : ℂ) - t‖ := by
      rw [h1, norm_neg, norm_div, Real.log_div (norm_ne_zero_iff.mpr hzt)
        (norm_ne_zero_iff.mpr ht0'), zero_sub, norm_neg]
    have h3 : (z / t).re = z.re * t⁻¹ := by
      rw [Complex.div_ofReal_re, div_eq_mul_inv]
    rw [h2, h3]
    ring
  rw [integral_congr_ae hae, integral_add, integral_sub, integral_const_mul,
    integral_log_norm_sub_mul_poissonKer hs, integral_log_norm_sub_mul_poissonKer hs]
  · rw [log_norm_add_mul_I, log_norm_add_mul_I, log_norm_add_mul_I, poissonConv]
    simp only [Complex.zero_re, Complex.zero_im, abs_zero, zero_add, zero_sub, neg_sq]
  · exact integrable_log_norm_sub_mul_poissonKer hs ξ z
  · exact integrable_log_norm_sub_mul_poissonKer hs ξ 0
  · exact (integrable_log_norm_sub_mul_poissonKer hs ξ z).sub
      (integrable_log_norm_sub_mul_poissonKer hs ξ 0)
  · exact (integrable_poissonConv_integrand hs ξ).const_mul _

/-! ## The limit for `U_1` -/

/-- `S (log(x² + (b + S)²) − log S²) → 2b` as `S → ∞` (for `b ≥ 0`). -/
theorem tendsto_mul_log_sub_log (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun S : ℝ ↦ S * (Real.log (x ^ 2 + (b + S) ^ 2) - Real.log (S ^ 2))) atTop
      (𝓝 (2 * b)) := by
  set v : ℝ → ℝ := fun S ↦ (x ^ 2 + (b + S) ^ 2) / S ^ 2 with hv_def
  have hv : Tendsto v atTop (𝓝 1) := by
    refine (tendsto_div_sq_ratio tendsto_inv_atTop_zero (eventually_ne_atTop 0) (-b) x 0 0).congr
      fun S ↦ ?_
    simp only [hv_def]
    congr 1 <;> ring
  have hu : Tendsto (fun S ↦ S * (v S - 1)) atTop (𝓝 (2 * b)) := by
    have h : Tendsto (fun S : ℝ ↦ (x ^ 2 + b ^ 2) / S + 2 * b) atTop (𝓝 (0 + 2 * b)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    simp only [hv_def]
    field_simp
    ring
  have hl : Tendsto (fun S ↦ S * (1 - (v S)⁻¹)) atTop (𝓝 (2 * b)) := by
    have h := hu.div hv one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    have hv0 : 0 < v S := by simp only [hv_def]; positivity
    simp only [Pi.div_apply]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with S hS
    have hv0 : 0 < v S := by simp only [hv_def]; positivity
    have e : Real.log (x ^ 2 + (b + S) ^ 2) - Real.log (S ^ 2) = Real.log (v S) := by
      rw [hv_def, Real.log_div (by positivity) (by positivity)]
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hv0) hS.le
  · filter_upwards [eventually_gt_atTop 0] with S hS
    have hv0 : 0 < v S := by simp only [hv_def]; positivity
    have e : Real.log (x ^ 2 + (b + S) ^ 2) - Real.log (S ^ 2) = Real.log (v S) := by
      rw [hv_def, Real.log_div (by positivity) (by positivity)]
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv0) hS.le

end OCS
