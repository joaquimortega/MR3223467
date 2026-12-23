/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic

/-!
# Elementary estimates for Section 5

Sequences with gaps bounded below, two integrals on the line and a criterion of exponential type.
-/

open Set Filter Topology AnalysisToolkit MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

/-- A quantity bounded below and growing linearly is at least a multiple of `1 + |y|`. -/
theorem exists_mul_one_add_abs_le {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ a y : ℝ, κ ≤ a → |y| - R ≤ a → c * (1 + |y|) ≤ a := by
  refine ⟨min (1 / 2) (κ / (2 * R + 2)), lt_min (by norm_num) (by positivity),
    fun a y ha hy ↦ ?_⟩
  rcases le_total (2 * R + 1) |y| with h | h
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    linarith
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-! ### Sequences with gaps bounded below -/

variable {l : ℤ → ℝ} {δ : ℝ}

theorem mul_sub_le_of_gap (hgap : ∀ n, δ ≤ l (n + 1) - l n) {p q : ℤ} (hpq : p ≤ q) :
    δ * ((q : ℝ) - p) ≤ l q - l p := by
  induction q, hpq using Int.leInduction with
  | base => simp
  | succ n _ ih =>
    have := hgap n
    push_cast
    nlinarith

theorem tendsto_atTop_of_gap (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) :
    Tendsto l atTop atTop := by
  have h : Tendsto (fun n : ℤ ↦ δ * (n : ℝ) + l 0) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_intCast_atTop_atTop.const_mul_atTop hδ)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 0] with n hn
  have := mul_sub_le_of_gap hgap hn
  rw [Int.cast_zero, sub_zero] at this
  linarith

theorem tendsto_atBot_of_gap (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) :
    Tendsto l atBot atBot := by
  have h : Tendsto (fun n : ℤ ↦ δ * (n : ℝ) + l 0) atBot atBot :=
    tendsto_atBot_add_const_right _ _ ((tendsto_intCast_atBot_iff.2 tendsto_id).const_mul_atBot hδ)
  refine tendsto_atBot_mono' _ ?_ h
  filter_upwards [eventually_le_atBot 0] with n hn
  have := mul_sub_le_of_gap hgap hn
  rw [Int.cast_zero, zero_sub, mul_neg] at this
  linarith

/-- The set of the indices before `x` is nonempty and bounded above. -/
theorem lastBefore_spec (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) (x : ℝ) :
    l (lastBefore l x) < x ∧ x ≤ l (lastBefore l x + 1) := by
  have hne : {n : ℤ | l n < x}.Nonempty :=
    ((tendsto_atBot_of_gap hδ hgap).eventually_lt_atBot x).exists
  have hbdd : BddAbove {n : ℤ | l n < x} := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop_of_gap hδ hgap).eventually_ge_atTop x)
    exact ⟨N, fun n hn ↦ le_of_not_ge fun h ↦ (hN n h).not_gt hn⟩
  refine ⟨Int.csSup_mem hne hbdd, le_of_not_gt fun h ↦ ?_⟩
  have h' : lastBefore l x + 1 ≤ lastBefore l x := le_csSup hbdd h
  omega

theorem summable_inv_one_add_int_sq : Summable fun n : ℤ ↦ 1 / (1 + (n : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_one_div_int_pow.2 one_lt_two).add
      (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0)
        fun n hn ↦ ite_eq_right (by simpa using hn)))
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      positivity
    rw [ite_eq_right hn, add_zero]
    exact one_div_le_one_div_of_le this (by linarith)

/-- `∑ 1 / (1 + |x - l n|)²` is bounded uniformly in `x`. -/
theorem exists_tsum_inv_sq_le (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) :
    ∃ K : ℝ, ∀ x : ℝ, Summable (fun n ↦ 1 / (1 + |x - l n|) ^ 2) ∧
      ∑' n, 1 / (1 + |x - l n|) ^ 2 ≤ K := by
  set d : ℝ := min 1 δ
  have hd0 : 0 < d := lt_min one_pos hδ
  refine ⟨∑' n : ℤ, 2 / d ^ 2 * (1 / (1 + (n : ℝ) ^ 2)), fun x ↦ ?_⟩
  set m := lastBefore l x with hm
  obtain ⟨h1, h2⟩ := lastBefore_spec hδ hgap x
  rw [← hm] at h1 h2
  have key : ∀ n, 1 / (1 + |x - l n|) ^ 2 ≤ 2 / d ^ 2 * (1 / (1 + ((n - m : ℤ) : ℝ) ^ 2)) := by
    intro n
    have main : d ^ 2 * (1 + ((n - m : ℤ) : ℝ) ^ 2) ≤ 2 * (1 + |x - l n|) ^ 2 := by
      have hd1 : d ≤ 1 := min_le_left _ _
      have hdδ : d ≤ δ := min_le_right _ _
      rcases le_or_gt n m with h | h
      · have hk : (0 : ℝ) ≤ (m : ℝ) - n := by
          have : (n : ℝ) ≤ m := by exact_mod_cast h
          linarith
        have h3 : d * (1 + ((m : ℝ) - n)) ≤ 1 + |x - l n| := by
          have := mul_sub_le_of_gap hgap h
          have := le_abs_self (x - l n)
          nlinarith [mul_le_mul_of_nonneg_right hdδ hk]
        have h4 := pow_le_pow_left₀ (by positivity) h3 2
        push_cast
        nlinarith [mul_nonneg (sq_nonneg d) hk, sq_nonneg (1 + |x - l n|)]
      · have hk : (1 : ℝ) ≤ (n : ℝ) - m := by
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
          linarith
        have h3 : d * ((n : ℝ) - m) ≤ 1 + |x - l n| := by
          have := mul_sub_le_of_gap hgap (show m + 1 ≤ n by omega)
          have := neg_le_abs (x - l n)
          push_cast at *
          nlinarith [mul_le_mul_of_nonneg_right hdδ (sub_nonneg.2 hk)]
        have h4 := pow_le_pow_left₀ (mul_nonneg hd0.le (by linarith)) h3 2
        have h5 : (1 : ℝ) ≤ ((n : ℝ) - m) ^ 2 := by nlinarith
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg d)]
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hs : Summable fun n : ℤ ↦ 2 / d ^ 2 * (1 / (1 + (n : ℝ) ^ 2)) :=
    summable_inv_one_add_int_sq.mul_left _
  have hs' : Summable fun n : ℤ ↦ 2 / d ^ 2 * (1 / (1 + ((n - m : ℤ) : ℝ) ^ 2)) :=
    (Equiv.subRight m).summable_iff.2 hs
  have hsum := Summable.of_nonneg_of_le (fun n ↦ by positivity) key hs'
  refine ⟨hsum, (hsum.tsum_le_tsum key hs').trans_eq ?_⟩
  exact (Equiv.subRight m).tsum_eq fun n : ℤ ↦ 2 / d ^ 2 * (1 / (1 + (n : ℝ) ^ 2))

/-! ### Two integrals on the line -/

theorem integral_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-a * |t|) = 2 / a := by
  rw [integral_comp_abs (f := fun t ↦ Real.exp (-a * t)),
    integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp only [mul_zero, Real.exp_zero]
  field_simp

theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable fun t : ℝ ↦ Real.exp (-a * |t|) :=
  .of_integral_ne_zero (by rw [integral_exp_neg_mul_abs ha]; positivity)

theorem integral_inv_sq_add_sq {c : ℝ} (hc : c ≠ 0) :
    ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = Real.pi / |c| := by
  have h : (fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) = fun t ↦ (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ := by
    ext t
    rw [← mul_inv]
    congr 1
    field_simp
  rw [h, integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ ↦ (1 + y ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, inv_inv, smul_eq_mul, ← sq_abs c]
  have : |c| ≠ 0 := abs_ne_zero.2 hc
  field_simp

theorem integrable_inv_sq_add_sq {c : ℝ} (hc : c ≠ 0) :
    Integrable fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹ :=
  .of_integral_ne_zero (by
    rw [integral_inv_sq_add_sq hc]
    exact div_ne_zero Real.pi_ne_zero (abs_ne_zero.2 hc))

/-! ### Exponential type from a bound of the derivative -/

theorem isExpTypeLE_of_norm_deriv_le {f : ℂ → ℂ} {τ C : ℝ} (hτ : 0 ≤ τ)
    (hf : Differentiable ℂ f)
    (hb : ∀ z, ‖deriv f z‖ ≤ C * Real.exp (τ * |z.im|) * (1 + ‖z‖)) : IsExpTypeLE τ f := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  have h1 : ∀ z, ‖f z‖ ≤ ‖f 0‖ + C * Real.exp (τ * ‖z‖) * (1 + ‖z‖) * ‖z‖ := by
    intro z
    have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (f := f) (C := C * Real.exp (τ * ‖z‖) * (1 + ‖z‖)) (fun w _ ↦ hf w)
      (fun w hw ↦ by
        rw [mem_closedBall_zero_iff] at hw
        refine (hb w).trans ?_
        gcongr
        exact (Complex.abs_im_le_norm w).trans hw)
      (x := 0) (y := z) (Metric.mem_closedBall_self (norm_nonneg z)) (by simp)
    rw [sub_zero] at h
    linarith [norm_le_insert' (f z) (f 0)]
  intro ε hε
  set d : ℝ := min 1 (ε / 2)
  have : 0 < d := lt_min one_pos (by positivity)
  refine ⟨‖f 0‖ + C / d ^ 2, fun z ↦ (h1 z).trans ?_⟩
  have h2 : d * (1 + ‖z‖) ≤ Real.exp (ε / 2 * ‖z‖) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (ε / 2)) (norm_nonneg z)
    have : d ≤ 1 := min_le_left _ _
    nlinarith
  have h3 : (1 + ‖z‖) * ‖z‖ ≤ Real.exp (ε * ‖z‖) / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h4 := pow_le_pow_left₀ (by positivity) h2 2
    rw [← Real.exp_natCast_mul] at h4
    have h5 : ((2 : ℕ) : ℝ) * (ε / 2 * ‖z‖) = ε * ‖z‖ := by push_cast; ring
    rw [h5] at h4
    refine le_trans ?_ h4
    rw [mul_pow, mul_comm]
    gcongr
    nlinarith [norm_nonneg z]
  have h6 : (1 : ℝ) ≤ Real.exp ((τ + ε) * ‖z‖) := Real.one_le_exp (by positivity)
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (norm_nonneg _) h6) ?_
  calc C * Real.exp (τ * ‖z‖) * (1 + ‖z‖) * ‖z‖
      = C * Real.exp (τ * ‖z‖) * ((1 + ‖z‖) * ‖z‖) := by ring
    _ ≤ C * Real.exp (τ * ‖z‖) * (Real.exp (ε * ‖z‖) / d ^ 2) := by gcongr
    _ = C / d ^ 2 * Real.exp ((τ + ε) * ‖z‖) := by rw [add_mul, Real.exp_add]; ring

end BandLip
