/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Multiplier.Zeros

/-!
# The potentials of the cells

Steps 2 and 3 of `blueprint/M08_Multiplier.md`: the logarithmic potential `u_j` of the measure
`∑_k δ_{w_{j,k}} - (τ/π) 1_{I_j} dt`, which has mass zero and first moment zero, its decay, and
the behaviour of `∑_j u_j`.
-/

open Set Complex MeasureTheory intervalIntegral Filter Topology

@[expose] public noncomputable section

namespace BandLip.Multiplier

/-- The potential of the length measure of the cell `j`. -/
def linePot (L : ℝ) (j : ℤ) (z : ℂ) : ℝ := ∫ t in (j * L)..((j + 1) * L), Real.log ‖z - t‖

/-- The potential `u_j` of the cell `j`. -/
def cellPot (τ L : ℝ) {N : ℕ} (w : ℤ → Fin N → ℂ) (j : ℤ) (z : ℂ) : ℝ :=
  ∑ k, Real.log ‖z - w j k‖ - τ / Real.pi * linePot L j z

/-- The sum of the potentials of the cells. -/
def totalPot (τ L : ℝ) {N : ℕ} (w : ℤ → Fin N → ℂ) (z : ℂ) : ℝ := ∑' j, cellPot τ L w j z

/-! ### The potential of an interval -/

/-- The potential of an interval, translated so that the singularity of the integrand does not
move. -/
private theorem linePot_eq (L : ℝ) (j : ℤ) (z : ℂ) :
    linePot L j z =
      ∫ s in (z.re - (j + 1) * L)..(z.re - j * L), Real.log ‖(s : ℂ) + z.im * I‖ := by
  rw [linePot, ← integral_comp_sub_left (fun s : ℝ ↦ Real.log ‖(s : ℂ) + z.im * I‖) z.re]
  refine integral_congr fun t _ ↦ ?_
  have : z - t = ((z.re - t : ℝ) : ℂ) + z.im * I := by
    apply Complex.ext <;> simp
  simp only [this]

/-- The logarithm of `‖s + iy‖ ≤ B` is bounded by `|log s| + log B`, also near the singularity. -/
private theorem abs_log_norm_add_le {s y B : ℝ} (hs : s ≠ 0) (h : ‖(s : ℂ) + y * I‖ ≤ B)
    (hB : 1 ≤ B) :
    |Real.log ‖(s : ℂ) + y * I‖| ≤ |Real.log s| + Real.log B := by
  have h1 : |s| ≤ ‖(s : ℂ) + y * I‖ := by
    simpa using abs_re_le_norm ((s : ℂ) + y * I)
  have h2 : 0 < |s| := abs_pos.2 hs
  have h3 := Real.log_le_log h2 h1
  rw [Real.log_abs] at h3
  have h4 := Real.log_le_log (h2.trans_le h1) h
  have h5 := Real.log_nonneg hB
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log s)]
  · linarith [abs_nonneg (Real.log s)]

/-- The integrand of the potential of an interval is measurable. -/
private theorem measurable_log_norm_add (y : ℝ) :
    Measurable fun s : ℝ ↦ Real.log ‖(s : ℂ) + y * I‖ := by
  fun_prop

/-- The majorant `|log s| + B` is integrable on intervals. -/
private theorem intervalIntegrable_abs_log_add (B a b : ℝ) :
    IntervalIntegrable (fun s ↦ |Real.log s| + B) volume a b :=
  intervalIntegrable_log'.abs.add intervalIntegrable_const

/-- The potential of an interval is continuous in the whole plane. -/
theorem continuous_linePot (L : ℝ) (j : ℤ) : Continuous (linePot L j) := by
  set H : ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..p.2, Real.log ‖(s : ℂ) + p.1 * I‖ with hH
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun ⟨y₀, b₀⟩ ↦ ?_
    set Y : ℝ := |y₀| + 1 with hY
    set g : ℝ → ℝ := fun s ↦ |Real.log s| + Real.log (|s| + Y)
    have hY1 : 1 ≤ Y := by simp [hY]
    have hgi (a b : ℝ) : IntervalIntegrable g volume a b := by
      refine intervalIntegrable_log'.abs.add (Continuous.intervalIntegrable ?_ a b)
      exact (continuous_abs.add continuous_const).log fun s ↦
        (by positivity : (0 : ℝ) < |s| + Y).ne'
    have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    refine continuousAt_parametric_primitive_of_dominated (bound := g)
      (F := fun (y s : ℝ) ↦ Real.log ‖(s : ℂ) + y * I‖) (-(|b₀| + 1)) (|b₀| + 1) (a₀ := 0)
      (b₀ := b₀) (x₀ := y₀) (fun y ↦ (measurable_log_norm_add y).aestronglyMeasurable)
      ?_ (hgi _ _) ?_
      ⟨by linarith [abs_nonneg b₀], by linarith [abs_nonneg b₀]⟩
      ⟨by linarith [neg_abs_le b₀], by linarith [le_abs_self b₀]⟩ (measure_singleton _)
    · filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
      refine ae_restrict_of_ae ?_
      filter_upwards [hne] with s hs
      have hy' : |y| ≤ Y := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        linarith [abs_sub_abs_le_abs_sub y y₀]
      refine abs_log_norm_add_le hs ?_ (by linarith [abs_nonneg s])
      refine (norm_add_le _ _).trans ?_
      simp only [norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
      linarith
    · refine ae_restrict_of_ae ?_
      filter_upwards [hne] with s hs
      have h0 : ‖(s : ℂ) + y₀ * I‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h
        exact hs (by simpa using congr_arg re h)
      exact (Continuous.continuousAt (by fun_prop)).log h0
  have : linePot L j = fun z ↦ H (z.im, z.re - j * L) - H (z.im, z.re - (j + 1) * L) := by
    funext z
    have hi (a b : ℝ) :
        IntervalIntegrable (fun s : ℝ ↦ Real.log ‖(s : ℂ) + z.im * I‖) volume a b := by
      set C : ℝ := max |a| |b| + |z.im| + 1
      refine (intervalIntegrable_abs_log_add (Real.log C) a b).mono_fun'
        (measurable_log_norm_add _).aestronglyMeasurable ?_
      have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
      rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne] with s hs hsab
      have h1 : |s| ≤ max |a| |b| := by
        rcases mem_uIoc.1 hsab with h | h
        · exact abs_le_max_abs_abs h.1.le h.2
        · rw [max_comm]; exact abs_le_max_abs_abs h.1.le h.2
      have h2 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
      refine abs_log_norm_add_le hs ?_ (by linarith [abs_nonneg z.im])
      refine (norm_add_le _ _).trans ?_
      simp only [norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
      linarith
    rw [linePot_eq, hH]
    exact (integral_interval_sub_left (hi _ _) (hi _ _)).symm
  rw [this]
  exact (hHc.comp (by fun_prop)).sub (hHc.comp (by fun_prop))

/-- The potential of an interval is bounded near the interval, uniformly in the interval. -/
private theorem exists_abs_linePot_le {L ρ : ℝ} (hL : 0 < L) (hLρ : L ≤ ρ) (hρ : 1 ≤ ρ) :
    ∃ C : ℝ, ∀ (j : ℤ) (z : ℂ), ‖z - cellCentre L j‖ ≤ 2 * ρ → |linePot L j z| ≤ C := by
  refine ⟨∫ s in (-(3 * ρ))..(3 * ρ), (|Real.log s| + Real.log (3 * ρ)), fun j z hz ↦ ?_⟩
  have hx : |z.re - cellCentre L j| ≤ 2 * ρ := by
    refine le_trans ?_ hz
    simpa using abs_re_le_norm (z - cellCentre L j)
  rw [abs_le, cellCentre] at hx
  have h1 : -(3 * ρ) ≤ z.re - (j + 1) * L := by nlinarith [hx.1]
  have h2 : z.re - j * L ≤ 3 * ρ := by nlinarith [hx.2]
  have h3 : z.re - (j + 1) * L ≤ z.re - j * L := by nlinarith
  rw [linePot_eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h3 ?_
    (intervalIntegrable_abs_log_add (Real.log (3 * ρ)) _ _)).trans ?_
  · have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with s hs hsI
    refine abs_log_norm_add_le hs ?_ (by linarith)
    have e : (s : ℂ) + z.im * I =
        (z - cellCentre L j) + ((s - z.re + cellCentre L j : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    have : |s - z.re + cellCentre L j| ≤ ρ := by
      rw [abs_le, cellCentre]
      constructor <;> nlinarith [hsI.1, hsI.2]
    linarith
  · refine integral_mono_interval h1 h3 h2 (Eventually.of_forall fun s ↦ ?_)
      (intervalIntegrable_abs_log_add _ _ _)
    exact add_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith))

/-! ### Decay of the potentials (two vanishing moments) -/

/-- Taylor expansion of `log ‖z - w‖` in `w` at `c`, to the first order. -/
private theorem abs_log_norm_sub_taylor_le {z w c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : 2 * ρ ≤ ‖z - c‖)
    (hw : ‖w - c‖ ≤ ρ) :
    |Real.log ‖z - w‖ - Real.log ‖z - c‖ + ((w - c) / (z - c)).re| ≤ ρ ^ 2 / ‖z - c‖ ^ 2 := by
  have hzc : 0 < ‖z - c‖ := by linarith
  have hzc' : z - c ≠ 0 := norm_pos_iff.1 hzc
  set ζ := (w - c) / (z - c) with hζ
  have hζn : ‖ζ‖ ≤ ρ / ‖z - c‖ := by rw [hζ, norm_div]; gcongr
  have hζ2 : ‖ζ‖ ≤ 1 / 2 := by
    refine hζn.trans ?_
    rw [div_le_iff₀ hzc]; linarith
  have h1 : z - w = (z - c) * (1 + -ζ) := by
    rw [hζ]; field_simp; ring
  have h2 : (1 : ℂ) + -ζ ≠ 0 := by
    intro h
    have : ζ = 1 := by linear_combination -h
    rw [this, norm_one] at hζ2
    norm_num at hζ2
  have h3 : Real.log ‖z - w‖ - Real.log ‖z - c‖ + ζ.re = (log (1 + -ζ) - -ζ).re := by
    rw [h1, norm_mul, Real.log_mul hzc.ne' (norm_ne_zero_iff.2 h2), sub_re, log_re, neg_re]
    ring
  rw [h3]
  refine (abs_re_le_norm _).trans ?_
  refine (norm_log_one_add_sub_self_le (z := -ζ) (by rw [norm_neg]; linarith)).trans ?_
  rw [norm_neg]
  have h4 : (1 - ‖ζ‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc ‖ζ‖ ^ 2 * (1 - ‖ζ‖)⁻¹ / 2 ≤ ‖ζ‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖ζ‖ ^ 2 := by ring
    _ ≤ (ρ / ‖z - c‖) ^ 2 := by gcongr
    _ = ρ ^ 2 / ‖z - c‖ ^ 2 := by rw [div_pow]

section

variable {τ L ρ : ℝ} {N : ℕ} {w : ℤ → Fin N → ℂ}

/-- The potential of a cell is small far from the cell. -/
private theorem IsCellZeros.abs_cellPot_le (h : IsCellZeros τ L ρ w) {j : ℤ} {z : ℂ}
    (hz : 2 * ρ ≤ ‖z - cellCentre L j‖) :
    |cellPot τ L w j z| ≤ 2 * N * ρ ^ 2 / ‖z - cellCentre L j‖ ^ 2 := by
  have hL := h.pos
  have hρ := h.one_le
  have hLρ := h.length_le
  set c : ℂ := (cellCentre L j : ℂ) with hc
  set f : ℂ → ℝ := fun v ↦ Real.log ‖z - v‖ - Real.log ‖z - c‖ + ((v - c) / (z - c)).re with hf
  have hτ : 0 ≤ τ / Real.pi := by
    refine nonneg_of_mul_nonneg_left ?_ hL
    rw [h.mass]
    positivity
  have hab : (j : ℝ) * L ≤ (j + 1) * L := by nlinarith
  have hlen : ((j : ℝ) + 1) * L - j * L = L := by ring
  have ht (t : ℝ) (ht : t ∈ uIcc ((j : ℝ) * L) ((j + 1) * L)) : ‖(t : ℂ) - c‖ ≤ ρ := by
    rw [uIcc_of_le hab] at ht
    rw [hc, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le, cellCentre]
    constructor <;> nlinarith [ht.1, ht.2]
  have hne (t : ℝ) (htm : t ∈ uIcc ((j : ℝ) * L) ((j + 1) * L)) : ‖z - t‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    linarith [ht t htm]
  have hlog : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖z - t‖) volume (j * L) ((j + 1) * L) :=
    (ContinuousOn.log (by fun_prop) hne).intervalIntegrable
  have hlin : IntervalIntegrable (fun t : ℝ ↦ (((t : ℂ) - c) / (z - c)).re) volume
      (j * L) ((j + 1) * L) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint0 : ∫ t in ((j : ℝ) * L)..((j + 1) * L), (((t : ℂ) - c) / (z - c)).re = 0 := by
    have e (t : ℝ) : (((t : ℂ) - c) / (z - c)).re = (t - cellCentre L j) * (z - c)⁻¹.re := by
      rw [hc, div_eq_mul_inv, ← ofReal_sub, re_ofReal_mul]
    simp_rw [e]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_id intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const, smul_eq_mul, cellCentre]
    ring
  have hfi : ∫ t in ((j : ℝ) * L)..((j + 1) * L), f t =
      linePot L j z - L * Real.log ‖z - c‖ := by
    rw [hf, intervalIntegral.integral_add (hlog.sub intervalIntegrable_const) hlin,
      intervalIntegral.integral_sub hlog intervalIntegrable_const, hint0,
      intervalIntegral.integral_const, smul_eq_mul, hlen, add_zero, linePot]
  have hsum : ∑ k, f (w j k) = ∑ k, Real.log ‖z - w j k‖ - N * Real.log ‖z - c‖ := by
    have e : ∑ k, ((w j k - c) / (z - c)).re = 0 := by
      rw [← re_sum, ← Finset.sum_div, Finset.sum_sub_distrib, h.moment]
      simp [← hc]
    simp only [hf]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_zero]
  have hu : cellPot τ L w j z =
      ∑ k, f (w j k) - τ / Real.pi * ∫ t in ((j : ℝ) * L)..((j + 1) * L), f t := by
    rw [hsum, hfi, cellPot]
    linear_combination -(Real.log ‖z - c‖) * h.mass
  set e := ρ ^ 2 / ‖z - c‖ ^ 2 with he
  have h1 : |∑ k, f (w j k)| ≤ N * e := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ e fun k _ ↦ ?_).trans_eq (by simp)
    exact abs_log_norm_sub_taylor_le (by linarith) hz (h.near j k)
  have h2 : |∫ t in ((j : ℝ) * L)..((j + 1) * L), f t| ≤ e * L := by
    have := norm_integral_le_of_norm_le_const (a := (j : ℝ) * L) (b := (j + 1) * L)
      (C := e) (f := fun t : ℝ ↦ f t) fun t htm ↦ by
        rw [Real.norm_eq_abs]
        exact abs_log_norm_sub_taylor_le (by linarith) hz (ht t (uIoc_subset_uIcc htm))
    rwa [Real.norm_eq_abs, hlen, abs_of_pos hL] at this
  rw [hu]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hτ]
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hτ)).trans_eq ?_
  rw [show τ / Real.pi * (e * L) = (τ / Real.pi * L) * e by ring, h.mass, he]
  ring

end

/-! ### The sum of the potentials -/

/-- The majorant of the potentials of the far cells. -/
def farBound (L ρ : ℝ) (N : ℕ) (k : ℤ) : ℝ := 32 * N * ρ ^ 2 / L ^ 2 * (1 / (|(k : ℝ)| + 1) ^ 2)

/-- The majorant of the far cells is not negative. -/
theorem farBound_nonneg (L ρ : ℝ) (N : ℕ) (k : ℤ) : 0 ≤ farBound L ρ N k := by
  unfold farBound; positivity

/-- The majorants of the far cells are summable. -/
theorem summable_farBound (L ρ : ℝ) (N : ℕ) : Summable (farBound L ρ N) := by
  refine Summable.mul_left _ ?_
  have h1 : Summable fun k : ℤ ↦ 1 / (k : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  refine (h1.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).of_nonneg_of_le
    (fun k ↦ by positivity) fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ite_eq_right hk, add_zero, ← sq_abs (k : ℝ)]
    have : 0 < |(k : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)

section

variable {τ L ρ : ℝ} {N : ℕ} {w : ℤ → Fin N → ℂ}

/-- Far from the cell `j`, the potential is bounded by a majorant in the distance of the indices. -/
theorem IsCellZeros.abs_cellPot_le_farBound (h : IsCellZeros τ L ρ w) {j : ℤ} {z : ℂ}
    (hz : 2 * ρ ≤ ‖z - cellCentre L j‖) :
    |cellPot τ L w j z| ≤ farBound L ρ N (j - ⌊z.re / L⌋) := by
  have hL := h.pos
  have hρ := h.one_le
  have hLρ := h.length_le
  set m := ⌊z.re / L⌋
  have h1 : (m : ℝ) * L ≤ z.re := (le_div_iff₀ hL).1 (Int.floor_le _)
  have h2 : z.re < (m + 1) * L := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one _)
  have h3 : |z.re - cellCentre L j| ≤ ‖z - cellCentre L j‖ := by
    simpa using abs_re_le_norm (z - cellCentre L j)
  set D := ‖z - cellCentre L j‖ with hD
  have key : (|((j - m : ℤ) : ℝ)| + 1) * L / 4 ≤ D := by
    rcases eq_or_ne (j - m) 0 with h0 | h0
    · rw [h0]; simp; linarith
    · have h4 : (1 : ℝ) ≤ |((j - m : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have h5 : (|((j - m : ℤ) : ℝ)| - 1 / 2) * L ≤ D := by
        refine le_trans ?_ h3
        rw [cellCentre] at *
        rcases lt_or_gt_of_ne h0 with h6 | h6
        · have h7 : ((j - m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h6.le
          rw [abs_of_nonpos h7]
          refine le_trans ?_ (le_abs_self _)
          push_cast
          linarith
        · have h7 : (0 : ℝ) ≤ ((j - m : ℤ) : ℝ) := by exact_mod_cast h6.le
          rw [abs_of_nonneg h7]
          refine le_trans ?_ (neg_le_abs _)
          push_cast
          linarith
      nlinarith
  refine (h.abs_cellPot_le hz).trans ?_
  have h8 : 0 < (|((j - m : ℤ) : ℝ)| + 1) * L / 4 := by positivity
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ h8.le key 2)).trans_eq ?_
  rw [farBound]
  field_simp
  ring

/-- The cells that are near a point are those of an interval of indices around it. -/
def nearCells (L ρ : ℝ) (z : ℂ) : Finset ℤ :=
  {j ∈ Finset.Icc (⌊z.re / L⌋ - ⌈3 * ρ / L⌉) (⌊z.re / L⌋ + ⌈3 * ρ / L⌉) |
    ‖z - cellCentre L j‖ < 2 * ρ}

/-- A cell is near `z` exactly if its centre is at distance less than `2ρ`. -/
theorem IsCellZeros.mem_nearCells (h : IsCellZeros τ L ρ w) {z : ℂ} {j : ℤ} :
    j ∈ nearCells L ρ z ↔ ‖z - cellCentre L j‖ < 2 * ρ := by
  have hL := h.pos
  have hρ := h.one_le
  have hLρ := h.length_le
  rw [nearCells, Finset.mem_filter, and_iff_right_of_imp]
  intro hj
  set m := ⌊z.re / L⌋
  have h1 : (m : ℝ) * L ≤ z.re := (le_div_iff₀ hL).1 (Int.floor_le _)
  have h2 : z.re < (m + 1) * L := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one _)
  have h3 : |z.re - cellCentre L j| < 2 * ρ :=
    lt_of_le_of_lt (by simpa using abs_re_le_norm (z - cellCentre L j)) hj
  rw [abs_lt, cellCentre] at h3
  have h4 : 3 * ρ ≤ ⌈3 * ρ / L⌉ * L := (div_le_iff₀ hL).1 (Int.le_ceil _)
  have h5 : ((j : ℝ) - m) * L < ⌈3 * ρ / L⌉ * L := by nlinarith [h3.1]
  have h6 : ((m : ℝ) - j) * L < ⌈3 * ρ / L⌉ * L := by nlinarith [h3.2]
  have h7 : (j : ℝ) - m < ⌈3 * ρ / L⌉ := lt_of_mul_lt_mul_right h5 hL.le
  have h8 : (m : ℝ) - j < ⌈3 * ρ / L⌉ := lt_of_mul_lt_mul_right h6 hL.le
  have h9 : j - m < ⌈3 * ρ / L⌉ := by exact_mod_cast h7
  have h10 : m - j < ⌈3 * ρ / L⌉ := by exact_mod_cast h8
  rw [Finset.mem_Icc]
  omega

/-- The number of cells near a point is uniformly bounded. -/
theorem card_nearCells_le (L ρ : ℝ) (z : ℂ) :
    (nearCells L ρ z).card ≤ (2 * ⌈3 * ρ / L⌉ + 1).toNat := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Int.card_Icc]
  congr 1
  ring

/-- The potentials of the cells are summable at every point. -/
theorem IsCellZeros.summable_cellPot (h : IsCellZeros τ L ρ w) (z : ℂ) :
    Summable fun j ↦ cellPot τ L w j z := by
  have h1 : Summable fun j ↦ farBound L ρ N (j - ⌊z.re / L⌋) :=
    (summable_farBound L ρ N).comp_injective (sub_left_injective (b := ⌊z.re / L⌋))
  refine h1.of_norm_bounded_eventually ?_
  refine (nearCells L ρ z).eventually_cofinite_notMem.mono fun j hj ↦ ?_
  rw [h.mem_nearCells, not_lt] at hj
  exact h.abs_cellPot_le_farBound hj

/-- **Step 3**: the sum of the potentials is, up to a bounded function, the sum of the logarithms
of the near cells. -/
theorem IsCellZeros.exists_abs_totalPot_sub_le (h : IsCellZeros τ L ρ w) :
    ∃ C : ℝ, ∀ z : ℂ,
      |totalPot τ L w z - ∑ j ∈ nearCells L ρ z, ∑ k, Real.log ‖z - w j k‖| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_linePot_le h.pos h.length_le h.one_le
  set K := (2 * ⌈3 * ρ / L⌉ + 1).toNat
  refine ⟨∑' k, farBound L ρ N k + K * (|τ / Real.pi| * |C|), fun z ↦ ?_⟩
  set s := nearCells L ρ z
  set m := ⌊z.re / L⌋
  have hsum := h.summable_cellPot z
  have hsplit := hsum.sum_add_tsum_compl (s := s)
  have h1 : |∑' j : ↑((s : Set ℤ)ᶜ), cellPot τ L w j z| ≤ ∑' k, farBound L ρ N k := by
    have hb : Summable fun j ↦ farBound L ρ N (j - m) :=
      (summable_farBound L ρ N).comp_injective (sub_left_injective (b := m))
    have hle (j : ↑((s : Set ℤ)ᶜ)) : ‖cellPot τ L w j z‖ ≤ farBound L ρ N (j - m) := by
      refine h.abs_cellPot_le_farBound (not_lt.1 fun hlt ↦ j.property ?_)
      exact h.mem_nearCells.2 hlt
    refine (tsum_of_norm_bounded (hb.subtype _).hasSum hle).trans ?_
    refine (hb.tsum_subtype_le _ _ fun j ↦ farBound_nonneg ..).trans_eq ?_
    exact (Equiv.subRight m).tsum_eq (farBound L ρ N)
  have h2 : |∑ j ∈ s, τ / Real.pi * linePot L j z| ≤ K * (|τ / Real.pi| * |C|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (|τ / Real.pi| * |C|) fun j hj ↦ ?_).trans ?_
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((hC j z (h.mem_nearCells.1 hj).le).trans (le_abs_self _)) (abs_nonneg _)
    · rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast card_nearCells_le L ρ z
  have h3 : totalPot τ L w z - ∑ j ∈ s, ∑ k, Real.log ‖z - w j k‖ =
      (∑' j : ↑((s : Set ℤ)ᶜ), cellPot τ L w j z) - ∑ j ∈ s, τ / Real.pi * linePot L j z := by
    rw [totalPot, ← hsplit]
    simp only [cellPot]
    rw [Finset.sum_sub_distrib]
    ring
  rw [h3]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end

end BandLip.Multiplier
