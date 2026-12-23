/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Defs
public import OrtegaCerdaSeip.Bernstein.NormalFamily
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Functions of sine type

The bounds of a sine-type function in the whole plane and the distribution of its zeros. The paper
uses them in Section 5 without proof. See `blueprint/M11_SineType.md`.
-/

open Set Filter Topology

@[expose] public noncomputable section

namespace BandLip

variable {S : ℂ → ℂ}

/-- The constants of the growth condition, normalized. -/
private theorem IsSineType.exists_growth (hS : IsSineType S) :
    ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ A ∧ ∀ z : ℂ, A < |z.im| →
      c * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖ ∧ ‖S z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨c, C, A, hc, h⟩ := hS.growth
  refine ⟨c, C, max A 0, hc, ?_, le_max_right _ _, fun z hz ↦
    h z ((le_max_left _ _).trans_lt hz)⟩
  set w : ℂ := (max A 0 + 1 : ℝ) * Complex.I with hw
  have h1 := h w (by
    rw [hw, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    exact (le_max_left A 0).trans_lt ((lt_add_one _).trans_le (le_abs_self _)))
  exact hc.trans_le (le_of_mul_le_mul_right (h1.1.trans h1.2) (Real.exp_pos _))

/-- `|S(z)| ≤ C e^{π |Im z|}` in the whole plane, by Phragmén-Lindelöf in a strip. -/
theorem IsSineType.exists_norm_le (hS : IsSineType S) :
    ∃ C : ℝ, ∀ z : ℂ, ‖S z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨c, C, A, -, hC, hA, h⟩ := hS.exists_growth
  obtain ⟨t, ht⟩ := hS.expType
  obtain ⟨K, hK, hKS⟩ := ht.exists_pos one_pos
  set B := A + 1
  have hB0 : 0 < B := by positivity
  have hAB : A < B := lt_add_one A
  refine ⟨C * Real.exp (Real.pi * B), fun z ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (Real.pi * B) := Real.one_le_exp (by positivity)
  have hexp' : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
  rcases le_or_gt |z.im| B with hz | hz
  swap
  · refine (h z (hAB.trans hz)).2.trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hexp) (Real.exp_pos _).le
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hexp')
  have hline : ∀ w : ℂ, |w.im| = B → ‖S w‖ ≤ C * Real.exp (Real.pi * B) := fun w hw ↦ by
    have := (h w (by rwa [hw])).2
    rwa [hw] at this
  refine PhragmenLindelof.horizontal_strip (a := -B) (b := B) hS.differentiable.diffContOnCl ?_
    (fun w hw ↦ hline w (by rw [hw, abs_neg, abs_of_pos hB0]))
    (fun w hw ↦ hline w (by rw [hw, abs_of_pos hB0])) (abs_le.1 hz).1 (abs_le.1 hz).2
  set s := max (t + 1) 0
  set a := Real.pi / (4 * B) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨a, ?_, s / a + s * B, Asymptotics.IsBigO.of_bound K ?_⟩
  · rw [ha, sub_neg_eq_add]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  refine Filter.Eventually.filter_mono inf_le_right (eventually_principal.2 fun w hw ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (hKS w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le)
  have him : |w.im| ≤ B := (abs_lt.2 hw).le
  have hnorm : ‖w‖ ≤ |w.re| + B :=
    (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add le_rfl him)
  set x := |w.re|
  have : 0 ≤ x := abs_nonneg _
  have h1 : 1 ≤ Real.exp (a * x) := Real.one_le_exp (by positivity)
  have h2 : x ≤ Real.exp (a * x) / a := by
    rw [le_div_iff₀ ha0, mul_comm]
    linarith [Real.add_one_le_exp (a * x)]
  have hs : 0 ≤ s := le_max_right _ _
  calc (t + 1) * ‖w‖ ≤ s * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ s * (x + B) := mul_le_mul_of_nonneg_left hnorm hs
    _ ≤ s * (Real.exp (a * x) / a + B * Real.exp (a * x)) :=
      mul_le_mul_of_nonneg_left (add_le_add h2 (le_mul_of_one_le_right hB0.le h1)) hs
    _ = (s / a + s * B) * Real.exp (a * x) := by ring

/-- (29): `|S(z)| ≳ e^{π |Im z|}` at a positive distance from the zeros. -/
theorem IsSineType.exists_le_norm (hS : IsSineType S) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, (∀ w, S w = 0 → κ ≤ ‖z - w‖) →
      c * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖ := by
  obtain ⟨c, C, A, hc, -, _, h⟩ := hS.exists_growth
  obtain ⟨C', hC'⟩ := hS.exists_norm_le
  -- it is enough to bound `‖S z‖` from below in the strip `|Im z| ≤ A`
  suffices H : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℂ, |z.im| ≤ A → (∀ w, S w = 0 → κ ≤ ‖z - w‖) →
      c₀ ≤ ‖S z‖ by
    obtain ⟨c₀, hc₀, H⟩ := H
    refine ⟨min c (c₀ * Real.exp (-(Real.pi * A))), lt_min hc (by positivity), fun z hz ↦ ?_⟩
    rcases le_or_gt |z.im| A with hzA | hzA
    swap
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans (h z hzA).1
    refine le_trans ?_ (H z hzA hz)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_of_le_one_right hc₀.le (Real.exp_le_one_iff.2 ?_)
    have := mul_le_mul_of_nonneg_left hzA Real.pi_pos.le
    linarith
  by_contra H
  push Not at H
  choose z hzA hzd hzS using fun n : ℕ ↦ H (1 / (n + 1)) (by positivity)
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  set F : ℕ → ℂ → ℂ := fun n w ↦ S (w + (z n).re) with hF
  have hFd : ∀ n, Differentiable ℂ (F n) := fun n ↦
    hS.differentiable.comp (differentiable_id.add_const _)
  obtain ⟨G, -, -, hG⟩ := OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰 isOpen_univ
    (F := F) (fun n ↦ (hFd n).differentiableOn)
    (M := fun w ↦ C' * Real.exp (Real.pi * |w.im|)) (by fun_prop)
    (fun n w _ ↦ by simpa [hF] using hC' (w + (z n).re))
  -- the limit of the imaginary parts
  obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := -A) (b := A)).ultrafilter_le_nhds'
    (𝒰.map fun n ↦ (z n).im) (Ultrafilter.mem_map.2 (univ_mem' fun n ↦ abs_le.1 (hzA n)))
  have hy' : Tendsto (fun n ↦ (z n).im) 𝒰 (𝓝 y) := hy
  have hGy : G (y * Complex.I) = 0 := by
    have h1 : Tendsto (fun n ↦ F n ((z n).im * Complex.I)) 𝒰 (𝓝 (G (y * Complex.I))) := by
      refine hG.tendsto_comp ?_ (mem_univ _) ?_
      · exact ((differentiableOn_univ.1 (hG.differentiableOn
          (Eventually.of_forall fun n ↦ (hFd n).differentiableOn) isOpen_univ)).continuous
          ).continuousWithinAt
      · rw [nhdsWithin_univ]
        exact hy'.ofReal.mul_const _
    have h2 : Tendsto (fun n ↦ F n ((z n).im * Complex.I)) 𝒰 (𝓝 0) := by
      have e : ∀ n, F n ((z n).im * Complex.I) = S (z n) := fun n ↦ by
        simp only [hF, add_comm _ (((z n).re : ℂ)), Complex.re_add_im]
      simp only [e]
      exact squeeze_zero_norm (fun n ↦ (hzS n).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h𝒰)
    exact tendsto_nhds_unique h1 h2
  have hGne : ¬ ∀ w ∈ univ, G w = 0 := by
    intro h0
    set w : ℂ := (A + 1 : ℝ) * Complex.I with hw
    have hwim : w.im = A + 1 := by simp [hw]
    have h1 : c * Real.exp (Real.pi * |w.im|) ≤ ‖G w‖ := by
      refine ge_of_tendsto (hG.tendsto_at (mem_univ w)).norm (Eventually.of_forall fun n ↦ ?_)
      have him : (w + (z n).re).im = w.im := by simp
      have := (h (w + (z n).re) (by
        rw [him, hwim]; exact (lt_add_one A).trans_le (le_abs_self _))).1
      rwa [him] at this
    rw [h0 w (mem_univ _), norm_zero] at h1
    exact h1.not_gt (by positivity)
  have hH := TauCeti.hurwitz_eventually_exists_eq_zero isOpen_univ isPreconnected_univ
    (Eventually.of_forall fun n ↦ (hFd n).differentiableOn) hG (mem_univ _) hGy hGne
    (half_pos hκ)
  obtain ⟨n, ⟨w, ⟨-, hw⟩, hw0⟩, hn⟩ :=
    (hH.and (Metric.tendsto_nhds.1 hy' _ (half_pos hκ))).exists
  refine (hzd n (w + (z n).re) hw0).not_gt ?_
  have e : z n - (w + (z n).re)
      = (((z n).im - y : ℝ) : ℂ) * Complex.I - (w - y * Complex.I) := by
    apply Complex.ext <;> simp
  rw [e]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, ← add_halves κ]
  exact add_lt_add hn (mem_ball_iff_norm.1 hw)

/-- The mean of `π |Im z| + a` on a circle of radius `r` centred at height `B` is at least
`a + π (r / 2 - B)`: the mean of the minorant `r sin² θ` of `r |sin θ|`. -/
private lemma circleAverage_im_sq {w : ℂ} {B r : ℝ} (hwim : w.im = B) (hr0 : 0 < r) (a : ℝ) :
    Real.circleAverage (fun z ↦ a + Real.pi * (r * ((z.im - B) / r) ^ 2 - B)) w r
      = a + Real.pi * (r / 2 - B) := by
  set g : ℂ → ℝ := fun z ↦ a + Real.pi * (r * ((z.im - B) / r) ^ 2 - B) with hg
  have e : ∀ θ : ℝ, g (circleMap w r θ)
      = (a - Real.pi * B) + Real.pi * r * Real.sin θ ^ 2 := by
    intro θ
    have : (circleMap w r θ).im = B + r * Real.sin θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_im, hwim]
    simp only [hg, this, add_sub_cancel_left, mul_div_cancel_left₀ _ hr0.ne']
    ring
  rw [Real.circleAverage_def]
  simp only [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_two_pi, zero_mul, sub_zero, zero_add, smul_eq_mul]
  field_simp
  ring

/-- The minorant of `|t|` used on the circle. -/
private lemma mul_sq_sub_le_abs {t B r : ℝ} (hr0 : 0 < r) (hB : 0 ≤ B) (h : |t - B| ≤ r) :
    r * ((t - B) / r) ^ 2 - B ≤ |t| := by
  have h4 : |(t - B) / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr0, div_le_one hr0]
    exact h
  have h5 : r * ((t - B) / r) ^ 2 ≤ |t - B| := by
    have e : r * ((t - B) / r) ^ 2 = |t - B| * |(t - B) / r| := by
      rw [abs_div, abs_of_pos hr0, div_pow, ← sq_abs (t - B)]
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (abs_nonneg _) h4
  have h6 := abs_sub t B
  rw [abs_of_nonneg hB] at h6
  linarith

/-- The zeros are relatively dense: every disc of a fixed radius centred on `ℝ` has one. -/
theorem IsSineType.exists_zero_near (hS : IsSineType S) :
    ∃ G : ℝ, 0 < G ∧ ∀ x : ℝ, ∃ w, S w = 0 ∧ ‖w - x‖ ≤ G := by
  obtain ⟨c, C, A, _, -, hA, _⟩ := hS.exists_growth
  obtain ⟨C', hC'⟩ := hS.exists_norm_le
  obtain ⟨c₁, hc₁, hlow⟩ := hS.exists_le_norm one_pos
  set B := A + 1
  have hB0 : 0 < B := by positivity
  set R := max (2 * (Real.log C' - Real.log c₁ + 2 * Real.pi * B) / Real.pi) 0
  have : 0 ≤ R := le_max_right _ _
  refine ⟨R + B + 2, by positivity, fun x ↦ ?_⟩
  by_contra hno
  push Not at hno
  set r := R + 1 with hr
  have hr0 : 0 < r := by positivity
  set w : ℂ := x + B * Complex.I with hw
  have hwim : w.im = B := by simp [hw]
  have hwx : ‖w - x‖ = B := by
    rw [hw, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hB0.le]
  -- the disc has no zeros, and its points are at distance at least one from the zeros
  have hfar : ∀ z ∈ Metric.closedBall w r, ∀ u, S u = 0 → 1 ≤ ‖z - u‖ := by
    intro z hz u hu
    have h1 := hno u hu
    have h2 : ‖z - x‖ ≤ r + B :=
      (norm_sub_le_norm_sub_add_norm_sub z w x).trans
        (add_le_add (mem_closedBall_iff_norm.1 hz) hwx.le)
    have h3 := norm_sub_le_norm_sub_add_norm_sub u z (x : ℂ)
    rw [norm_sub_rev u z] at h3
    linarith
  have hne : ∀ z ∈ Metric.closedBall w r, S z ≠ 0 := fun z hz h0 ↦ by
    have := hfar z hz z h0
    rw [sub_self, norm_zero] at this
    linarith
  have habs : |r| = r := abs_of_pos hr0
  have han : AnalyticOnNhd ℂ S (Metric.closedBall w |r|) := fun z _ ↦
    hS.differentiable.analyticAt z
  have hmean : Real.circleAverage (fun z ↦ Real.log ‖S z‖) w r = Real.log ‖S w‖ :=
    AnalyticOnNhd.circleAverage_log_norm_of_ne_zero han (by rwa [habs])
  have hSw : Real.log ‖S w‖ ≤ Real.log C' + Real.pi * B := by
    have hpos : 0 < ‖S w‖ := norm_pos_iff.2 (hne w (Metric.mem_closedBall_self hr0.le))
    have h1 := hC' w
    rw [hwim, abs_of_pos hB0] at h1
    have hC'0 : 0 < C' := pos_of_mul_pos_left (hpos.trans_le h1) (Real.exp_pos _).le
    refine (Real.log_le_log hpos h1).trans_eq ?_
    rw [Real.log_mul hC'0.ne' (Real.exp_pos _).ne', Real.log_exp]
  -- the lower bound on the circle
  set g : ℂ → ℝ := fun z ↦
    Real.log c₁ + Real.pi * (r * ((z.im - B) / r) ^ 2 - B)
  have hgc : Continuous g := by fun_prop
  have hgS : ∀ z ∈ Metric.sphere w |r|, g z ≤ Real.log ‖S z‖ := by
    intro z hz
    rw [habs] at hz
    have hz' := Metric.sphere_subset_closedBall hz
    have h1 := hlow z (hfar z hz')
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    refine le_trans ?_ h2
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
    refine mul_sq_sub_le_abs hr0 hB0.le ?_
    rw [← hwim, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (mem_sphere_iff_norm.1 hz).le
  have hgavg : Real.circleAverage g w r = Real.log c₁ + Real.pi * (r / 2 - B) :=
    circleAverage_im_sq hwim hr0 _
  have hSint : CircleIntegrable (fun z ↦ Real.log ‖S z‖) w r := by
    refine ContinuousOn.circleIntegrable hr0.le ?_
    refine ContinuousOn.log (hS.differentiable.continuous.norm.continuousOn) fun z hz ↦ ?_
    exact norm_ne_zero_iff.2 (hne z (Metric.sphere_subset_closedBall hz))
  have hmono := Real.circleAverage_mono (hgc.continuousOn.circleIntegrable') hSint hgS
  rw [hgavg, hmean] at hmono
  have hfin := hmono.trans hSw
  have hRle : 2 * (Real.log C' - Real.log c₁ + 2 * Real.pi * B) / Real.pi ≤ R := le_max_left _ _
  rw [div_le_iff₀ Real.pi_pos] at hRle
  rw [hr] at hfin
  nlinarith [Real.pi_pos]

/-- For real zeros `l n`, the gaps `l (n + 1) - l n` are bounded. -/
theorem IsSineType.exists_gap_le (hS : IsSineType S) {l : ℤ → ℝ} (hl : StrictMono l)
    (hz : ∀ z : ℂ, S z = 0 ↔ ∃ n : ℤ, z = l n) :
    ∃ δ G : ℝ, 0 < δ ∧ ∀ n : ℤ, δ ≤ l (n + 1) - l n ∧ l (n + 1) - l n ≤ G := by
  obtain ⟨δ, hδ, hsep⟩ := hS.separated
  obtain ⟨G, -, hG⟩ := hS.exists_zero_near
  have hzero : ∀ n : ℤ, S (l n) = 0 := fun n ↦ (hz _).2 ⟨n, rfl⟩
  refine ⟨δ, 2 * G, hδ, fun n ↦ ?_⟩
  have hlt : l n < l (n + 1) := hl (lt_add_one n)
  constructor
  · have := hsep _ _ (hzero (n + 1)) (hzero n) (by exact_mod_cast hlt.ne')
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_pos.2 hlt).le] at this
  set m := (l n + l (n + 1)) / 2 with hm
  obtain ⟨w, hw, hwm⟩ := hG m
  obtain ⟨k, rfl⟩ := (hz w).1 hw
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hwm
  rcases le_or_gt k n with h | h
  · have := hl.monotone h
    linarith [hwm.1]
  · have := hl.monotone (Int.add_one_le_iff.2 h)
    linarith [hwm.2]

/-- The main example: `sin (π z)` is a sine-type function. -/
theorem isSineType_sin : IsSineType fun z ↦ Complex.sin (Real.pi * z) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have him : ∀ z : ℂ, ((Real.pi : ℂ) * z).im = Real.pi * z.im := fun z ↦ Complex.im_ofReal_mul _ _
  have habs : ∀ z : ℂ, |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := fun z ↦ by
    rw [him, abs_mul, abs_of_pos Real.pi_pos]
  have hn1 : ∀ w : ℂ, ‖Complex.exp (-w * Complex.I)‖ = Real.exp w.im := fun w ↦ by
    rw [Complex.norm_exp]; simp
  have hn2 : ∀ w : ℂ, ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := fun w ↦ by
    rw [Complex.norm_exp]; simp
  have hnorm : ∀ w : ℂ, ‖Complex.sin w‖
      = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ / 2 := fun w ↦ by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat]
  have hup : ∀ w : ℂ, ‖Complex.sin w‖ ≤ Real.exp |w.im| := fun w ↦ by
    rw [hnorm]
    have h1 := norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
    rw [hn1, hn2] at h1
    have h2 := Real.exp_le_exp.2 (le_abs_self w.im)
    have h3 := Real.exp_le_exp.2 (neg_le_abs w.im)
    linarith
  have hzeros : ∀ z : ℂ, Complex.sin (Real.pi * z) = 0 → ∃ k : ℤ, z = k := by
    intro z hz
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hz
    exact ⟨k, mul_left_cancel₀ hpi (by rw [hk, mul_comm])⟩
  refine ⟨by fun_prop, ⟨Real.pi, fun ε hε ↦ ⟨1, fun z ↦ ?_⟩⟩, fun z hz ↦ ?_,
    ⟨1, one_pos, fun z w hz hw hne ↦ ?_⟩, ⟨1 / 4, 1, 1, by norm_num, fun z hz ↦ ⟨?_, ?_⟩⟩⟩
  · rw [one_mul]
    refine (hup _).trans (Real.exp_le_exp.2 ?_)
    rw [habs]
    exact mul_le_mul (by linarith) (Complex.abs_im_le_norm z) (abs_nonneg _)
      (by linarith [Real.pi_pos])
  · have hd : HasDerivAt (fun z : ℂ ↦ Complex.sin (Real.pi * z))
        (Complex.cos (Real.pi * z) * Real.pi) z := by
      simpa using ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).csin
    rw [hd.deriv]
    refine mul_ne_zero (fun h0 ↦ ?_) hpi
    have := Complex.sin_sq_add_cos_sq (Real.pi * z)
    rw [hz, h0] at this
    simp at this
  · obtain ⟨k, rfl⟩ := hzeros z hz
    obtain ⟨m, rfl⟩ := hzeros w hw
    have hkm : k ≠ m := fun h ↦ hne (by rw [h])
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← Int.cast_sub]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hkm)
  · rw [hnorm]
    set w : ℂ := Real.pi * z
    have h1 := abs_norm_sub_norm_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
    rw [hn1, hn2] at h1
    have hy : 1 ≤ |w.im| := by
      rw [habs]
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hz.le
    have h2 : Real.exp |w.im| / 2 ≤ |Real.exp w.im - Real.exp (-w.im)| := by
      have key : ∀ y : ℝ, 1 ≤ y → Real.exp y / 2 ≤ Real.exp y - Real.exp (-y) := by
        intro y hy
        have h3 : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
        have h4 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        linarith
      rcases le_total 0 w.im with h0 | h0
      · rw [abs_of_nonneg h0] at hy ⊢
        exact (key _ hy).trans (le_abs_self _)
      · rw [abs_of_nonpos h0] at hy ⊢
        have := (key _ hy).trans (le_abs_self _)
        rwa [neg_neg, abs_sub_comm] at this
    rw [habs] at h2
    linarith
  · rw [one_mul, ← habs]
    exact hup _

end BandLip
