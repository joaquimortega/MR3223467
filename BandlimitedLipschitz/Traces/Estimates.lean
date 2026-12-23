/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic
public import BandlimitedLipschitz.Sequences
public import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
public import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Elementary estimates for Section 5

Sequences with gaps bounded below, the value of one integral on the line and a criterion of
exponential type.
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

/-- Gaps at least `δ` give `l q - l p ≥ δ (q - p)`. -/
private theorem mul_sub_le_of_gap (hgap : ∀ n, δ ≤ l (n + 1) - l n) {p q : ℤ} (hpq : p ≤ q) :
    δ * ((q : ℝ) - p) ≤ l q - l p := by
  induction q, hpq using Int.leInduction with
  | base => simp
  | succ n _ ih =>
    have := hgap n
    push_cast
    nlinarith

/-- A sequence with gaps bounded below tends to `+∞`. -/
theorem tendsto_atTop_of_gap (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) :
    Tendsto l atTop atTop := by
  have h : Tendsto (fun n : ℤ ↦ δ * (n : ℝ) + l 0) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_intCast_atTop_atTop.const_mul_atTop hδ)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 0] with n hn
  have := mul_sub_le_of_gap hgap hn
  rw [Int.cast_zero, sub_zero] at this
  linarith

/-- A sequence with gaps bounded below tends to `-∞` at `-∞`. -/
theorem tendsto_atBot_of_gap (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) :
    Tendsto l atBot atBot := by
  have h : Tendsto (fun n : ℤ ↦ δ * (n : ℝ) + l 0) atBot atBot :=
    tendsto_atBot_add_const_right _ _ ((tendsto_intCast_atBot_iff.2 tendsto_id).const_mul_atBot hδ)
  refine tendsto_atBot_mono' _ ?_ h
  filter_upwards [eventually_le_atBot 0] with n hn
  have := mul_sub_le_of_gap hgap hn
  rw [Int.cast_zero, zero_sub, mul_neg] at this
  linarith

/-- For positive gaps, `x` lies in `(l m, l (m + 1)]`, where `m = lastBefore l x`. -/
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

/-- A sequence with gaps at least `δ > 0` has separated range. -/
theorem isSeparated_range_of_gap (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) :
    IsSeparated (range l) := by
  have key : ∀ i j : ℤ, i < j → δ ≤ l j - l i := fun i j hij ↦ by
    have h1 := mul_sub_le_of_gap hgap hij.le
    have h2 : (1 : ℝ) ≤ (j : ℝ) - i := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith
    nlinarith
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
  rcases lt_trichotomy n m with h | rfl | h
  · rw [abs_sub_comm]
    exact (key n m h).trans (le_abs_self _)
  · exact absurd rfl hne
  · exact (key m n h).trans (le_abs_self _)

/-- `∑ 1 / (1 + |x - l n|)²` is bounded uniformly in `x`. -/
theorem exists_tsum_inv_sq_le (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) :
    ∃ K : ℝ, ∀ x : ℝ, Summable (fun n ↦ 1 / (1 + |x - l n|) ^ 2) ∧
      ∑' n, 1 / (1 + |x - l n|) ^ 2 ≤ K := by
  have hl : StrictMono l := strictMono_int_of_lt_succ fun n ↦ by linarith [hgap n]
  obtain ⟨K, hK⟩ := exists_tsum_inv_one_add_sq_le hl (isSeparated_range_of_gap hδ hgap)
  refine ⟨K, fun x ↦ ?_⟩
  have key : ∀ n, 1 / (1 + |x - l n|) ^ 2 ≤ 1 / (1 + |x - l n| ^ 2) := fun n ↦
    one_div_le_one_div_of_le (by positivity) (by nlinarith [abs_nonneg (x - l n)])
  have hs := Summable.of_nonneg_of_le (fun n ↦ by positivity) key (hK x).1
  exact ⟨hs, (hs.tsum_le_tsum key (hK x).1).trans (hK x).2⟩

/-- If `c` lies between `l m` and `l (m + 1)`, the terms after `c` are those of index `> m`. -/
theorem lt_iff_of_mem_gap (hl : StrictMono l) {m : ℤ} {c : ℝ} (h1 : l m < c)
    (h2 : c < l (m + 1)) (n : ℤ) : (c < l n ↔ m < n) ∧ (l n < c ↔ n ≤ m) := by
  rcases le_or_gt n m with h | h
  · have := (hl.monotone h).trans_lt h1
    exact ⟨iff_of_false this.not_gt h.not_gt, iff_of_true this h⟩
  · have := h2.trans_le (hl.monotone (show m + 1 ≤ n by omega))
    exact ⟨iff_of_true this h, iff_of_false this.not_gt h.not_ge⟩

/-- If `y` stays at distance `2s` from `a`, then it stays at distance `s` from `a + s`. -/
theorem le_abs_add_sub {s a y : ℝ} (hs : 0 ≤ s) (h : 2 * s ≤ |y - a|) : s ≤ |a + s - y| := by
  have h1 := abs_sub_le y (a + s) a
  rw [add_sub_cancel_left, abs_of_nonneg hs, abs_sub_comm y (a + s)] at h1
  linarith

/-- If `|a| ≥ 2s`, then `|a + s| ≥ s`. -/
theorem le_abs_add_of_two_mul_le {s a : ℝ} (hs : 0 ≤ s) (h : 2 * s ≤ |a|) : s ≤ |a + s| := by
  simpa using le_abs_add_sub (y := 0) hs (by simpa using h)

/-- Lines `l n + s` with `2s` below the gaps separate a point `y`, at distance `2s` from the
sequence, from the same indices as the sequence does. -/
theorem add_lt_iff_le_lastBefore {s y : ℝ} (hs : 0 < s) (hgap : ∀ n, 2 * s ≤ l (n + 1) - l n)
    (hy : ∀ n, 2 * s ≤ |y - l n|) (n : ℤ) : l n + s < y ↔ n ≤ lastBefore l y := by
  have hl : StrictMono l := strictMono_int_of_lt_succ fun n ↦ by linarith [hgap n]
  obtain ⟨h1, h2⟩ := lastBefore_spec (by positivity : 0 < 2 * s) hgap y
  have h3 : l n + s < y ↔ l n < y := by
    refine ⟨fun h ↦ by linarith, fun h ↦ ?_⟩
    have := hy n
    rw [abs_of_pos (sub_pos.2 h)] at this
    linarith
  rw [h3]
  refine ⟨fun h ↦ ?_, fun h ↦ (hl.monotone h).trans_lt h1⟩
  have := hl.lt_iff_lt.1 (h.trans_le h2)
  omega

/-- A sequence `u n = O(1 / (1 + |l n|))` tends to zero if the gaps of `l` are bounded below. -/
theorem tendsto_zero_of_norm_le_div (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n)
    {u : ℤ → ℂ} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C / (1 + |l n|)) :
    Tendsto u cofinite (𝓝 0) := by
  have h : Tendsto (fun n ↦ |l n|) cofinite atTop := by
    rw [Int.cofinite_eq]
    exact tendsto_sup.2 ⟨tendsto_abs_atBot_atTop.comp (tendsto_atBot_of_gap hδ hgap),
      tendsto_abs_atTop_atTop.comp (tendsto_atTop_of_gap hδ hgap)⟩
  exact squeeze_zero_norm hu
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ h))

/-! ### An integral on the line -/

/-- `∫ dt / (c² + t²) = π / |c|`. -/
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

/-! ### Exponential type from a bound of the derivative -/

/-- An entire function with `‖f' z‖ ≤ C e^{τ |Im z|} (1 + ‖z‖)` has exponential type at most
`τ`. -/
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
