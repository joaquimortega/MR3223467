/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Beurling
public import BandlimitedLipschitz.Interpolation
public import BandlimitedLipschitz.Multiplier
public import BandlimitedLipschitz.Contour

/-!
# Sufficiency of the density condition for interpolation (Section 4)

Lemma 1, Claim 11 and the sufficiency part of Theorem 1. See
`blueprint/M10_InterpolationSufficiency.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ : ℝ} {Λ : Set ℝ} {l : ℤ → ℝ}

/-! ### The elementary solutions: the steps -/

/-- A separated increasing sequence has uniform gaps. -/
private lemma exists_gap (hl : StrictMono l) (hs : IsSeparated (range l)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℤ, δ ≤ l (k + 1) - l k := by
  obtain ⟨δ, hδ, h⟩ := hs
  refine ⟨δ, hδ, fun k ↦ ?_⟩
  have hk : l k < l (k + 1) := hl (lt_add_one k)
  have := h _ (mem_range_self (k + 1)) _ (mem_range_self k) hk.ne'
  rwa [abs_of_pos (sub_pos.2 hk)] at this

/-- A separated set has a bounded number of points in the intervals of length one. -/
private lemma exists_encard_inter_Icc_le (hs : IsSeparated Λ) :
    ∃ N : ℕ, ∀ x : ℝ, (Λ ∩ Icc x (x + 1)).encard ≤ N := by
  obtain ⟨δ, hδ, h⟩ := hs
  refine ⟨⌊1 / δ⌋₊ + 1, fun x ↦ ?_⟩
  have hmap : MapsTo (fun y ↦ ⌊(y - x) / δ⌋₊) (Λ ∩ Icc x (x + 1))
      (Finset.range (⌊1 / δ⌋₊ + 1) : Set ℕ) := by
    intro y hy
    rw [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    gcongr
    linarith [hy.2.2]
  have hinj : InjOn (fun y ↦ ⌊(y - x) / δ⌋₊) (Λ ∩ Icc x (x + 1)) := by
    intro y hy y' hy' he
    by_contra hne
    have hu : 0 ≤ (y - x) / δ := div_nonneg (sub_nonneg.2 hy.2.1) hδ.le
    have hu' : 0 ≤ (y' - x) / δ := div_nonneg (sub_nonneg.2 hy'.2.1) hδ.le
    have h3 : |(y - x) / δ - (y' - x) / δ| < 1 := by
      have a1 := Nat.floor_le hu
      have a2 := Nat.lt_floor_add_one ((y - x) / δ)
      have a3 := Nat.floor_le hu'
      have a4 := Nat.lt_floor_add_one ((y' - x) / δ)
      simp only at he
      rw [he] at a1 a2
      rw [abs_lt]
      constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ, sub_sub_sub_cancel_right] at h3
    exact absurd h3 (not_lt.2 (h y hy.1 y' hy'.1 hne))
  refine (encard_le_encard_of_injOn hmap hinj).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- The lines `Re z = c k`, in the gaps of `l`, away from `l` and from the real parts of the
additional zeros. -/
private lemma exists_lines (hl : StrictMono l) (hs : IsSeparated (range l)) {Z : Set ℂ}
    (hZ : ∃ N : ℕ, ∀ x : ℝ, (Complex.re '' Z ∩ Icc x (x + 1)).encard ≤ N) :
    ∃ (κ δ : ℝ) (c : ℤ → ℝ), 0 < κ ∧ κ ≤ 1 / 2 ∧ 0 < δ ∧ ∀ k : ℤ,
      l k + κ ≤ c k ∧ c k ≤ l k + δ - κ ∧ c k ≤ l (k + 1) - κ ∧
      (∀ j : ℤ, κ ≤ |c k - l j|) ∧ ∀ w ∈ Z, κ ≤ |c k - w.re| := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hl hs
  obtain ⟨N, hN⟩ := hZ
  obtain ⟨N', h1⟩ := exists_encard_inter_Icc_le hs
  obtain ⟨κ, hκ, hc⟩ := exists_mem_Ioo_forall_le_abs_sub (N' + N) hδ
  have hP : ∀ x : ℝ, ((range l ∪ Complex.re '' Z) ∩ Icc x (x + 1)).encard
      ≤ (N' + N : ℕ) := by
    intro x
    rw [union_inter_distrib_right, Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (h1 x) (hN x))
  choose c hc1 hc2 hc3 using fun k : ℤ ↦ hc _ hP (l k)
  refine ⟨min κ (1 / 2), δ, c, lt_min hκ (by norm_num), min_le_right _ _, hδ, fun k ↦ ?_⟩
  have hm : min κ (1 / 2) ≤ κ := min_le_left _ _
  exact ⟨by linarith [hc1 k], by linarith [hc2 k], by linarith [hc2 k, hgap k],
    fun j ↦ hm.trans (hc3 k _ (Or.inl (mem_range_self j))),
    fun w hw ↦ hm.trans (hc3 k _ (Or.inr (mem_image_of_mem _ hw)))⟩

/-- The function `S(z) / (z - σ)`, for a zero `σ` of `S` off the real line: its upper bound. -/
private lemma norm_dslope_le {S : ℂ → ℂ} {C₀ : ℝ} (hτ : 0 < τ) (hd : Differentiable ℂ S)
    (hC : ∀ z : ℂ, ‖S z‖ ≤ C₀ * Real.exp (τ * |z.im|)) {σ : ℂ} (hσ : S σ = 0)
    (hσ2 : |σ.im| ≤ 2) (z : ℂ) :
    ‖dslope S σ z‖ ≤ 2 * C₀ * Real.exp (3 * τ) * Real.exp (τ * |z.im|) / (1 + ‖z - σ‖) := by
  have hC0 : 0 ≤ C₀ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0)) (Real.exp_pos _)
  have hq : Differentiable ℂ (dslope S σ) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hd.differentiableOn)
  have hfar : ∀ w : ℂ, 1 ≤ ‖w - σ‖ → ‖dslope S σ w‖ ≤ ‖S w‖ / ‖w - σ‖ := by
    intro w hw
    have hne : w ≠ σ := by
      rintro rfl
      rw [sub_self, norm_zero] at hw
      linarith
    rw [dslope_of_ne _ hne, slope_def_field, hσ, sub_zero, norm_div]
  have h1e : (1 : ℝ) ≤ Real.exp (3 * τ) := Real.one_le_exp (by positivity)
  have hz0 : 0 < 1 + ‖z - σ‖ := by positivity
  rw [le_div_iff₀ hz0]
  rcases le_or_gt 1 ‖z - σ‖ with h | h
  · have hp : 0 < ‖z - σ‖ := by linarith
    have h2 := (le_div_iff₀ hp).1 (hfar z h)
    calc ‖dslope S σ z‖ * (1 + ‖z - σ‖) ≤ ‖dslope S σ z‖ * (2 * ‖z - σ‖) := by
          gcongr
          linarith
      _ = 2 * (‖dslope S σ z‖ * ‖z - σ‖) := by ring
      _ ≤ 2 * (C₀ * Real.exp (τ * |z.im|)) :=
          mul_le_mul_of_nonneg_left (h2.trans (hC z)) zero_le_two
      _ = 2 * C₀ * 1 * Real.exp (τ * |z.im|) := by ring
      _ ≤ 2 * C₀ * Real.exp (3 * τ) * Real.exp (τ * |z.im|) := by gcongr
  · have hsph : ∀ w ∈ frontier (Metric.ball σ 1), ‖dslope S σ w‖ ≤ C₀ * Real.exp (3 * τ) := by
      intro w hw
      rw [frontier_ball σ one_ne_zero, mem_sphere_iff_norm] at hw
      refine (hfar w hw.ge).trans ?_
      rw [hw, div_one]
      refine (hC w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
      have h3 := Complex.abs_im_le_norm (w - σ)
      rw [Complex.sub_im, hw] at h3
      have h4 := abs_sub_abs_le_abs_sub w.im σ.im
      nlinarith [abs_nonneg w.im]
    have hmem : z ∈ closure (Metric.ball σ 1) :=
      subset_closure (by rwa [mem_ball_iff_norm])
    have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hq.diffContOnCl hsph hmem
    calc ‖dslope S σ z‖ * (1 + ‖z - σ‖) ≤ C₀ * Real.exp (3 * τ) * 2 := by
          gcongr
          linarith
      _ = 2 * C₀ * Real.exp (3 * τ) * 1 := by ring
      _ ≤ 2 * C₀ * Real.exp (3 * τ) * Real.exp (τ * |z.im|) := by
          gcongr
          exact Real.one_le_exp (by positivity)

/-- The constant in the bound of the elementary solutions on the small discs: `A` and `M` are the
constants of the lower and upper bounds of `q`, `κ` the distance of the lines to the zeros and `δ`
the gap. -/
private def discConst (τ κ δ A M : ℝ) : ℝ :=
  A / (Real.pi * (τ / 2)) * M * Real.exp (τ * (κ / 4)) * (4 * (1 + δ + κ) / κ + 1) * (1 + κ) ^ 2

/-- The bound of the Cauchy integral of `q` along a line `Re z = c'`, on a disc of radius `κ / 4`
around `z` which stays away from the line. -/
private lemma norm_lineCauchy_le_of_near (hτ : 0 < τ) {q : ℂ → ℂ} {a c c' κ δ A M : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hc1 : a + κ ≤ c)
    (hc2 : c ≤ a + δ - κ)
    (hup : ∀ z : ℂ, ‖q z‖ ≤ M * Real.exp (τ * |z.im|) / (1 + |z.re - a|))
    (hlow : ∀ z : ℂ, c - κ / 2 ≤ z.re → z.re ≤ c + κ / 2 →
      Real.exp (τ / 2 * |z.im|) ≤ A * ‖q z‖)
    (hc' : |c' - c| = κ / 2) {z w : ℂ} (hre : |w.re - z.re| ≤ κ / 4)
    (him : |w.im| ≤ |z.im| + κ / 4) (hwc : κ / 4 ≤ |w.re - c'|) :
    ‖lineCauchy q c' w‖ ≤
      discConst τ κ δ A M * Real.exp (τ * |z.im|) / (1 + |z.re - a| ^ 2) := by
  have hb : 0 < τ / 2 := by positivity
  have hwc0 : 0 < |w.re - c'| := lt_of_lt_of_le (by positivity) hwc
  have hne : w.re ≠ c' := sub_ne_zero.1 (abs_pos.1 hwc0)
  have hc'2 := abs_le.1 hc'.le
  have hline : ∀ t : ℝ, Real.exp (τ / 2 * |t|) ≤ A * ‖q (c' + t * Complex.I)‖ := by
    intro t
    have h := hlow (c' + t * Complex.I) (by simpa using by linarith [hc'2.1])
      (by simpa using by linarith [hc'2.2])
    simpa using h
  refine (norm_lineCauchy_le hb hline hne).trans ?_
  set x : ℝ := z.re - a with hx
  set y : ℝ := w.re - a with hy
  have hxy : 1 + |x| ≤ (1 + κ) * (1 + |y|) := by
    have h1 := abs_sub_abs_le_abs_sub x y
    have h2 : x - y = -(w.re - z.re) := by rw [hx, hy]; ring
    rw [h2, abs_neg] at h1
    nlinarith [abs_nonneg y]
  have hyc : 1 + |y| ≤ (4 * (1 + δ + κ) / κ + 1) * |w.re - c'| := by
    have h1 : |y| ≤ |w.re - c'| + (δ + κ) := by
      have h2 : y = (w.re - c') + ((c' - c) + (c - a)) := by rw [hy]; ring
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [hc', abs_of_nonneg (by linarith : 0 ≤ c - a)]
      linarith
    have h3 : 1 + δ + κ ≤ 4 * (1 + δ + κ) / κ * |w.re - c'| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      have := mul_le_mul_of_nonneg_left hwc (by linarith : 0 ≤ 4 * (1 + δ + κ))
      linarith
    linarith
  have hy1 : (0 : ℝ) < 1 + |y| := by positivity
  have hinv : 1 / |w.re - c'| ≤ (4 * (1 + δ + κ) / κ + 1) / (1 + |y|) := by
    rw [div_le_div_iff₀ hwc0 hy1, one_mul]
    exact hyc
  have hsq : 1 / (1 + |y|) ^ 2 ≤ (1 + κ) ^ 2 / (1 + |x| ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc 1 + |x| ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x]
      _ ≤ ((1 + κ) * (1 + |y|)) ^ 2 := by gcongr
      _ = (1 + κ) ^ 2 * (1 + |y|) ^ 2 := by ring
  have hexp : Real.exp (τ * |w.im|) ≤ Real.exp (τ * (κ / 4)) * Real.exp (τ * |z.im|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hqw : ‖q w‖ ≤ M * (Real.exp (τ * (κ / 4)) * Real.exp (τ * |z.im|)) / (1 + |y|) :=
    (hup w).trans (by gcongr)
  have : 0 ≤ A / (Real.pi * (τ / 2)) := div_nonneg hA (by positivity)
  have : (0 : ℝ) ≤ 4 * (1 + δ + κ) / κ + 1 := by positivity
  calc A / (Real.pi * (τ / 2)) * ‖q w‖ / |w.re - c'|
      = A / (Real.pi * (τ / 2)) * ‖q w‖ * (1 / |w.re - c'|) := by ring
    _ ≤ A / (Real.pi * (τ / 2)) *
          (M * (Real.exp (τ * (κ / 4)) * Real.exp (τ * |z.im|)) / (1 + |y|)) *
          ((4 * (1 + δ + κ) / κ + 1) / (1 + |y|)) := by gcongr
    _ = A / (Real.pi * (τ / 2)) * M * Real.exp (τ * (κ / 4)) * (4 * (1 + δ + κ) / κ + 1) *
          Real.exp (τ * |z.im|) * (1 / (1 + |y|) ^ 2) := by
        simp only [div_eq_mul_inv, ← inv_pow]
        ring
    _ ≤ A / (Real.pi * (τ / 2)) * M * Real.exp (τ * (κ / 4)) * (4 * (1 + δ + κ) / κ + 1) *
          Real.exp (τ * |z.im|) * ((1 + κ) ^ 2 / (1 + |x| ^ 2)) := by gcongr
    _ = _ := by
        rw [discConst]
        ring

/-- One of the two lines `Re z = c ± d` is at distance at least `d` from a given abscissa. -/
private lemma exists_far_line (s c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ c' : ℝ, |c' - c| = d ∧ d ≤ |s - c'| := by
  rcases le_total s c with h | h
  · refine ⟨c + d, by rw [add_sub_cancel_left, abs_of_nonneg hd], ?_⟩
    rw [abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨c - d, by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hd], ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- One elementary solution before normalization: the block of `q` on the line `Re z = c`, with
its values on `l` and the bound of its derivative. The constants do not depend on `k`. -/
private lemma exists_solution (hτ : 0 < τ) (hl : StrictMono l) {q : ℂ → ℂ}
    (hq : Differentiable ℂ q) (hql : ∀ j : ℤ, q (l j) = 0) {k : ℤ} {c κ δ A M : ℝ} (hκ : 0 < κ)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hc1 : l k + κ ≤ c)
    (hc2 : c ≤ l k + δ - κ) (hc3 : c ≤ l (k + 1) - κ) (hcl : ∀ j : ℤ, κ ≤ |c - l j|)
    (hup : ∀ z : ℂ, ‖q z‖ ≤ M * Real.exp (τ * |z.im|) / (1 + |z.re - l k|))
    (hlow : ∀ z : ℂ, c - κ / 2 ≤ z.re → z.re ≤ c + κ / 2 →
      Real.exp (τ / 2 * |z.im|) ≤ A * ‖q z‖) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      (∀ j : ℤ, Φ (l j) = if k < j then 1 else 0) ∧
      ∀ z : ℂ, ‖deriv Φ z‖ ≤
        discConst τ κ δ A M * (4 / κ) * Real.exp (τ * |z.im|) / (1 + |z.re - l k| ^ 2) := by
  have hb : 0 < τ / 2 := by positivity
  obtain ⟨Φ, hΦ, hrep⟩ := exists_block hq (c₁ := c - κ / 2) (c₂ := c + κ / 2)
    (by linarith) hb hlow
  refine ⟨Φ, hΦ, fun j ↦ ?_, fun z ↦ ?_⟩
  · have hne : ((l j : ℂ)).re ≠ c := by
      intro h
      rw [Complex.ofReal_re] at h
      have := hcl j
      rw [h, sub_self, abs_zero] at this
      linarith
    rw [hrep c (by linarith) (by linarith) _ hne, lineCauchy, hql j]
    have hiff : c < l j ↔ k < j := by
      constructor
      · intro h
        exact hl.lt_iff_lt.1 (by linarith)
      · intro h
        have : k + 1 ≤ j := h
        linarith [hl.monotone this]
    simp [hiff]
  -- the farther of the two lines
  obtain ⟨c', hc', hfar⟩ := exists_far_line z.re c (d := κ / 2) (by positivity)
  have hc'2 := abs_le.1 hc'.le
  set e : ℂ := if c' < z.re then 1 else 0 with he
  have hsph : ∀ w ∈ Metric.sphere z (κ / 4), ‖Φ w - e‖ ≤
      discConst τ κ δ A M * Real.exp (τ * |z.im|) / (1 + |z.re - l k| ^ 2) := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hre : |w.re - z.re| ≤ κ / 4 := by
      rw [← Complex.sub_re, ← hw]
      exact Complex.abs_re_le_norm _
    have him : |w.im| ≤ |z.im| + κ / 4 := by
      have h1 := Complex.abs_im_le_norm (w - z)
      rw [Complex.sub_im, hw] at h1
      linarith [abs_sub_abs_le_abs_sub w.im z.im]
    have hwc : κ / 4 ≤ |w.re - c'| := by
      have h1 := abs_sub_abs_le_abs_sub (z.re - c') (w.re - c')
      rw [sub_sub_sub_cancel_right, abs_sub_comm z.re w.re] at h1
      linarith
    have hne : w.re ≠ c' := by
      intro h
      rw [h, sub_self, abs_zero] at hwc
      linarith
    have hside : c' < w.re ↔ c' < z.re := by
      rw [abs_le] at hre
      rcases le_abs'.1 hfar with h | h
      · exact iff_of_false (by linarith) (by linarith)
      · exact iff_of_true (by linarith) (by linarith)
    have hval : Φ w - e = lineCauchy q c' w := by
      rw [hrep c' (by linarith [hc'2.1]) (by linarith [hc'2.2]) w hne, he]
      simp only [hside, add_sub_cancel_right]
    rw [hval]
    exact norm_lineCauchy_le_of_near hτ hκ hδ hA hM hc1 hc2 hup hlow hc' hre him hwc
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := κ / 4)
    (f := fun w ↦ Φ w - e) (by positivity) (hΦ.sub_const e).diffContOnCl hsph
  rw [deriv_sub_const] at h
  refine h.trans_eq ?_
  field_simp

/-- A function with `‖f z‖ ≤ K e^{σ |Im z|}` is in `B_σ`. -/
private lemma memBernstein_of_norm_le {σ K : ℝ} (hσ : 0 ≤ σ) {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (h : ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (σ * |z.im|)) : MemBernstein σ f := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (Real.exp_pos _)
  refine ⟨hd, fun ε hε ↦ ⟨K, fun z ↦ (h z).trans ?_⟩, K, fun x ↦ by simpa using h x⟩
  gcongr
  · linarith
  · exact Complex.abs_im_le_norm z

/-- The upper bound of `S(z) / (z - σ)` in terms of the distance of `Re z` to a real point `a`
close to the zero `σ`. -/
private lemma norm_dslope_le_of_near {S : ℂ → ℂ} {C₀ G a : ℝ} (hτ : 0 < τ)
    (hd : Differentiable ℂ S) (hC : ∀ z : ℂ, ‖S z‖ ≤ C₀ * Real.exp (τ * |z.im|)) {σ : ℂ}
    (hσ : S σ = 0) (hσ2 : |σ.im| ≤ 2) (hσa : ‖σ - a‖ ≤ G) (z : ℂ) :
    ‖dslope S σ z‖ ≤
      2 * C₀ * Real.exp (3 * τ) * (1 + G) * Real.exp (τ * |z.im|) / (1 + |z.re - a|) := by
  have hC0 : 0 ≤ C₀ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0)) (Real.exp_pos _)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hσa
  refine (norm_dslope_le hτ hd hC hσ hσ2 z).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |z.re - a| ≤ ‖z - σ‖ + G := by
    have h2 := Complex.abs_re_le_norm (z - a)
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    refine h2.trans ((norm_sub_le_norm_sub_add_norm_sub _ σ _).trans ?_)
    gcongr
  have h3 : 1 + |z.re - a| ≤ (1 + G) * (1 + ‖z - σ‖) := by
    nlinarith [norm_nonneg (z - σ)]
  calc 2 * C₀ * Real.exp (3 * τ) * Real.exp (τ * |z.im|) * (1 + |z.re - a|)
      ≤ 2 * C₀ * Real.exp (3 * τ) * Real.exp (τ * |z.im|) * ((1 + G) * (1 + ‖z - σ‖)) := by
        gcongr
    _ = 2 * C₀ * Real.exp (3 * τ) * (1 + G) * Real.exp (τ * |z.im|) * (1 + ‖z - σ‖) := by ring

/-- At a point where `S` has its full size, the function `S(z) / (z - σ)` still grows like
`e^{τ |Im z| / 2}`. -/
private lemma exp_half_le_mul_norm_dslope {S : ℂ → ℂ} {c₀ B : ℝ} (hτ : 0 < τ) (hc₀ : 0 < c₀)
    (hB : 0 ≤ B) {σ z : ℂ} (hσ : S σ = 0) (hzσ : z ≠ σ)
    (hS : c₀ * Real.exp (τ * |z.im|) ≤ ‖S z‖) (hdist : ‖z - σ‖ ≤ B + |z.im|) :
    Real.exp (τ / 2 * |z.im|) ≤ (B + 2 / τ) / c₀ * ‖dslope S σ z‖ := by
  set D : ℝ := B + 2 / τ with hD
  have : 0 ≤ D := by positivity
  have hn : 0 < ‖z - σ‖ := norm_pos_iff.2 (sub_ne_zero.2 hzσ)
  have hdist' : ‖z - σ‖ ≤ D * Real.exp (τ / 2 * |z.im|) := by
    have h7 : |z.im| ≤ 2 / τ * Real.exp (τ / 2 * |z.im|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
      linarith [Real.add_one_le_exp (τ / 2 * |z.im|)]
    have h9 : B ≤ B * Real.exp (τ / 2 * |z.im|) :=
      le_mul_of_one_le_right hB (Real.one_le_exp (by positivity))
    rw [hD, add_mul]
    linarith
  rw [dslope_of_ne _ hzσ, slope_def_field, hσ, sub_zero, norm_div, div_mul_div_comm,
    le_div_iff₀ (mul_pos hc₀ hn)]
  calc Real.exp (τ / 2 * |z.im|) * (c₀ * ‖z - σ‖)
      ≤ Real.exp (τ / 2 * |z.im|) * (c₀ * (D * Real.exp (τ / 2 * |z.im|))) := by gcongr
    _ = D * (c₀ * Real.exp (τ * |z.im|)) := by
      have : Real.exp (τ * |z.im|) =
          Real.exp (τ / 2 * |z.im|) * Real.exp (τ / 2 * |z.im|) := by
        rw [← Real.exp_add]
        ring_nf
      rw [this]
      ring
    _ ≤ D * ‖S z‖ := by gcongr

/-- The lower bound of `S(z) / (z - σ)` on the strip `|Re z - c| ≤ κ / 2` around a line which
stays away from the points of `Λ` and from the real parts of the additional zeros. -/
private lemma exp_half_le_mul_norm_dslope_of_strip {S : ℂ → ℂ} {Z : Set ℂ}
    {c₀ κ δ G a c : ℝ} (hτ : 0 < τ) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hlow : ∀ z : ℂ, (∀ x ∈ Λ, κ / 2 ≤ ‖z - x‖) → (∀ w ∈ Z, κ / 2 ≤ ‖z - w‖) →
      c₀ * Real.exp (τ * |z.im|) ≤ ‖S z‖)
    (hcΛ : ∀ x ∈ Λ, κ ≤ |c - x|) (hcZ : ∀ w ∈ Z, κ ≤ |c - w.re|) (hca : |c - a| ≤ δ)
    {σ : ℂ} (hσZ : σ ∈ Z) (hσ : S σ = 0) (hσ2 : |σ.im| ≤ 2) (hσa : ‖σ - a‖ ≤ G) {z : ℂ}
    (hz : |z.re - c| ≤ κ / 2) :
    Real.exp (τ / 2 * |z.im|) ≤ (κ + δ + G + 2 + 2 / τ) / c₀ * ‖dslope S σ z‖ := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hσa
  have haway : ∀ p : ℝ, κ ≤ |c - p| → κ / 2 ≤ |z.re - p| := by
    intro p hp
    have h1 := abs_sub_le c z.re p
    rw [abs_sub_comm c z.re] at h1
    linarith
  have h1 : c₀ * Real.exp (τ * |z.im|) ≤ ‖S z‖ := by
    refine hlow z (fun x hx ↦ ?_) (fun w hw ↦ ?_)
    · have h2 := Complex.abs_re_le_norm (z - x)
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      exact (haway _ (hcΛ x hx)).trans h2
    · have h2 := Complex.abs_re_le_norm (z - w)
      rw [Complex.sub_re] at h2
      exact (haway _ (hcZ w hw)).trans h2
  have hzσ : z ≠ σ := by
    intro h
    have h2 := haway _ (hcZ _ hσZ)
    rw [h, sub_self, abs_zero] at h2
    linarith
  refine exp_half_le_mul_norm_dslope hτ hc₀ (by positivity) hσ hzσ h1 ?_
  have h2 : |(z - σ).re| ≤ κ + δ + G := by
    have h3 := Complex.abs_re_le_norm (σ - a)
    rw [Complex.sub_re, Complex.ofReal_re] at h3
    have h4 := h3.trans hσa
    rw [abs_le] at h4 hz hca
    rw [Complex.sub_re, abs_le]
    constructor <;> linarith
  have h5 : |(z - σ).im| ≤ |z.im| + 2 := by
    rw [Complex.sub_im]
    exact (abs_sub _ _).trans (by linarith)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-! ### Summation -/

/-- `∑ 1 / (1 + |x - l k|²)` is bounded uniformly in `x` for a separated sequence. -/
private lemma exists_tsum_le (hl : StrictMono l) (hs : IsSeparated (range l)) :
    ∃ K : ℝ, ∀ x : ℝ, Summable (fun k : ℤ ↦ 1 / (1 + |x - l k| ^ 2)) ∧
      ∑' k : ℤ, 1 / (1 + |x - l k| ^ 2) ≤ K := by
  obtain ⟨δ, hδ, h⟩ := hs
  have hg : Summable fun n : ℤ ↦ (3 + 2 / δ ^ 2) * (1 / (1 + (n : ℝ) ^ 2)) := by
    refine Summable.mul_left _ ?_
    have h2 : Summable fun n : ℤ ↦ 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_int_pow.2 one_lt_two
    have h0 : Summable fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0 := (hasSum_ite_eq 0 1).summable
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (h2.add h0)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, add_zero]
      have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      gcongr
      linarith
  refine ⟨∑' n : ℤ, (3 + 2 / δ ^ 2) * (1 / (1 + (n : ℝ) ^ 2)), fun x ↦ ?_⟩
  set e : ℤ → ℤ := fun k ↦ ⌊(x - l k) / δ⌋
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have h1 := h _ (mem_range_self i) _ (mem_range_self j) (hl.injective.ne hne)
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor hij
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ, sub_sub_sub_cancel_left,
      abs_sub_comm] at h3
    exact absurd h3 (not_lt.2 h1)
  have hle : ∀ k, 1 / (1 + |x - l k| ^ 2) ≤ (3 + 2 / δ ^ 2) * (1 / (1 + (e k : ℝ) ^ 2)) := by
    intro k
    rw [sq_abs, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    set t : ℝ := x - l k
    have h1 : (e k : ℝ) ≤ t / δ := Int.floor_le _
    have h2 : t / δ < e k + 1 := Int.lt_floor_add_one _
    have h3 : (e k : ℝ) ^ 2 ≤ 2 * (t / δ) ^ 2 + 2 := by
      nlinarith [sq_nonneg (t / δ + (t / δ - e k))]
    have h4 : (t / δ) ^ 2 = t ^ 2 / δ ^ 2 := div_pow _ _ _
    have h5 : (3 + 2 / δ ^ 2) * (1 + t ^ 2) = 3 + 2 * (t ^ 2 / δ ^ 2) + 3 * t ^ 2 + 2 / δ ^ 2 := by
      ring
    have h6 : 0 ≤ 2 / δ ^ 2 := by positivity
    nlinarith [sq_nonneg t]
  have hsum : Summable fun k : ℤ ↦ 1 / (1 + |x - l k| ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hle (hg.comp_injective hinj)
  exact ⟨hsum, hsum.tsum_le_tsum_of_inj e hinj (fun n _ ↦ by positivity) hle hg⟩

/-- The Weierstrass test for the series (12): functions which vanish at `0`, with derivatives
bounded by a summable family, have a uniformly convergent series on the discs. -/
private lemma tendstoUniformlyOn_sum_mul {Φ : ℤ → ℂ → ℂ} {C M R : ℝ} {b : ℤ → ℂ} (hτ : 0 ≤ τ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hΦd : ∀ k, Differentiable ℂ (Φ k)) (hΦ0 : ∀ k, Φ k 0 = 0)
    (hΦ' : ∀ (k : ℤ) (z : ℂ),
      ‖deriv (Φ k) z‖ ≤ C * Real.exp (τ * |z.im|) / (1 + |z.re - l k| ^ 2))
    (hb : ∀ k, ‖b k‖ ≤ M) (hsum : Summable fun k : ℤ ↦ 1 / (1 + |0 - l k| ^ 2)) :
    TendstoUniformlyOn (fun (s : Finset ℤ) z ↦ ∑ k ∈ s, b k * Φ k z)
      (fun z ↦ ∑' k, b k * Φ k z) atTop (Metric.closedBall 0 R) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  set u : ℤ → ℝ := fun k ↦ M * C * Real.exp (τ * R) * (2 + 2 * R ^ 2) * R *
    (1 / (1 + |0 - l k| ^ 2)) with hu
  refine tendstoUniformlyOn_tsum (u := u) (hsum.mul_left _) fun k z hz ↦ ?_
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
  have hder : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (Φ k) w‖ ≤
      C * Real.exp (τ * R) * (2 + 2 * R ^ 2) * (1 / (1 + |0 - l k| ^ 2)) := by
    intro w hw
    have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 hw
    refine (hΦ' k w).trans ?_
    have h1 : 1 / (1 + |w.re - l k| ^ 2) ≤ (2 + 2 * R ^ 2) * (1 / (1 + |0 - l k| ^ 2)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq_abs,
        sq_abs, zero_sub, neg_sq]
      have h2 : w.re ^ 2 ≤ R ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg hR]
        exact (Complex.abs_re_le_norm w).trans hwR
      nlinarith [sq_nonneg (2 * w.re - l k), sq_nonneg (w.re - l k),
        mul_nonneg (sq_nonneg R) (sq_nonneg (w.re - l k))]
    have h3 : Real.exp (τ * |w.im|) ≤ Real.exp (τ * R) := by
      gcongr
      exact (Complex.abs_im_le_norm w).trans hwR
    calc C * Real.exp (τ * |w.im|) / (1 + |w.re - l k| ^ 2)
        = C * Real.exp (τ * |w.im|) * (1 / (1 + |w.re - l k| ^ 2)) := by ring
      _ ≤ C * Real.exp (τ * R) * ((2 + 2 * R ^ 2) * (1 / (1 + |0 - l k| ^ 2))) := by gcongr
      _ = _ := by ring
  have h := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ hΦd k w) hder (Metric.mem_closedBall_self hR) hz
  rw [hΦ0, sub_zero, sub_zero] at h
  rw [norm_mul]
  refine (mul_le_mul (hb k) (h.trans (mul_le_mul_of_nonneg_left hzR (by positivity)))
    (norm_nonneg _) hM).trans_eq ?_
  rw [hu]
  ring

/-! ### The results -/

/-- **The elementary solutions** (9)–(11): functions `Φ_k ∈ B¹_τ` with `Φ_k(0) = 0` and
`Φ_k(λ_{j+1}) - Φ_k(λ_j) = δ_{kj}`, and with a bound for `Φ_k'` that can be summed. -/
theorem exists_elementary_solutions (hτ : 0 < τ) (hl : StrictMono l)
    (hs : IsSeparated (range l)) (hD : upperDensity (range l) < ENNReal.ofReal (τ / Real.pi)) :
    ∃ (Φ : ℤ → ℂ → ℂ) (C : ℝ), ∀ k : ℤ, MemLip τ (Φ k) ∧ Φ k 0 = 0 ∧
      (∀ j : ℤ, Φ k (l (j + 1)) - Φ k (l j) = if j = k then 1 else 0) ∧
      ∀ z : ℂ, ‖deriv (Φ k) z‖ ≤ C * Real.exp (τ * |z.im|) / (1 + |z.re - l k| ^ 2) := by
  obtain ⟨S, Z, hS⟩ := exists_isMultiplier hτ hs hD
  obtain ⟨κ, δ, c, hκ, hκ1, hδ, hc⟩ := exists_lines hl hs hS.encard_le
  obtain ⟨G, hG⟩ := hS.relDense
  choose σ hσZ hσG using fun k : ℤ ↦ hG (l k)
  obtain ⟨C₀, hC₀⟩ := hS.norm_le
  obtain ⟨c₀, hc₀, hlow⟩ := hS.le_norm (κ / 2) (by positivity)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hσG 0)
  have hC0 : 0 ≤ C₀ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC₀ 0)) (Real.exp_pos _)
  set M : ℝ := 2 * C₀ * Real.exp (3 * τ) * (1 + G)
  set A : ℝ := (κ + δ + G + 2 + 2 / τ) / c₀
  have hM0 : 0 ≤ M := by positivity
  have hA0 : 0 ≤ A := div_nonneg (by positivity) hc₀.le
  have H : ∀ k : ℤ, ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      (∀ j : ℤ, Φ (l j) = if k < j then 1 else 0) ∧
      ∀ z : ℂ, ‖deriv Φ z‖ ≤
        discConst τ κ δ A M * (4 / κ) * Real.exp (τ * |z.im|) / (1 + |z.re - l k| ^ 2) := by
    intro k
    obtain ⟨hc1, hc2, hc3, hcl, hcZ⟩ := hc k
    have him := hS.im_mem _ (hσZ k)
    have hσ0 : S (σ k) = 0 := hS.eq_zero' _ (hσZ k)
    have hne : ∀ x : ℝ, (x : ℂ) ≠ σ k := by
      intro x h
      have h1 := him.1
      rw [← h, Complex.ofReal_im, abs_zero] at h1
      linarith
    have hca : |c k - l k| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
    refine exists_solution (q := dslope S (σ k)) hτ hl ?_ (fun j ↦ ?_) hκ hδ hA0 hM0 hc1
      hc2 hc3 hcl (norm_dslope_le_of_near hτ hS.differentiable hC₀ hσ0 him.2 (hσG k))
      (fun z hz1 hz2 ↦ ?_)
    · exact differentiableOn_univ.1
        ((Complex.differentiableOn_dslope univ_mem).2 hS.differentiable.differentiableOn)
    · rw [dslope_of_ne _ (hne _), slope_def_field, hσ0, hS.eq_zero _ (mem_range_self j)]
      simp
    · exact exp_half_le_mul_norm_dslope_of_strip hτ hc₀ hκ hδ.le hlow
        (forall_mem_range.2 hcl) hcZ hca (hσZ k) hσ0 him.2 (hσG k)
        (abs_le.2 ⟨by linarith, by linarith⟩)
  choose Φ hΦd hΦl hΦ' using H
  set C : ℝ := discConst τ κ δ A M * (4 / κ)
  have : 0 ≤ C := by
    simp only [C, discConst]
    positivity
  refine ⟨fun k z ↦ Φ k z - Φ k 0, C, fun k ↦ ?_⟩
  have hder : deriv (fun z ↦ Φ k z - Φ k 0) = deriv (Φ k) := by
    funext z
    rw [deriv_sub_const]
  have hbd : ∀ z : ℂ, ‖deriv (Φ k) z‖ ≤ C * Real.exp (τ * |z.im|) := by
    intro z
    refine (hΦ' k z).trans (div_le_self (by positivity) ?_)
    linarith [sq_nonneg |z.re - l k|]
  refine ⟨⟨(hΦd k).sub_const _, ?_⟩, sub_self _, fun j ↦ ?_, fun z ↦ ?_⟩
  · rw [hder]
    exact memBernstein_of_norm_le hτ.le (hΦd k).deriv hbd
  · simp only [sub_sub_sub_cancel_right, hΦl]
    rcases lt_trichotomy j k with h | rfl | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.ne, sub_zero]
    · simp
    · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne', sub_self]
  · rw [hder]
    exact hΦ' k z

/-- **Claim 11.** For bounded coefficients the series (12) of the elementary solutions converges
uniformly on compact sets to a function of `B¹_τ`, with the expected differences on `Λ`. -/
theorem exists_tendstoLocallyUniformly_sum (hτ : 0 < τ) (hl : StrictMono l)
    (hs : IsSeparated (range l)) {Φ : ℤ → ℂ → ℂ} {C : ℝ} (hΦ : ∀ k : ℤ, MemLip τ (Φ k) ∧
      Φ k 0 = 0 ∧ (∀ j : ℤ, Φ k (l (j + 1)) - Φ k (l j) = if j = k then 1 else 0) ∧
      ∀ z : ℂ, ‖deriv (Φ k) z‖ ≤ C * Real.exp (τ * |z.im|) / (1 + |z.re - l k| ^ 2))
    {b : ℤ → ℂ} {M : ℝ} (hb : ∀ k, ‖b k‖ ≤ M) :
    ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ j : ℤ, F (l (j + 1)) - F (l j) = b j) ∧
      TendstoLocallyUniformly (fun (s : Finset ℤ) z ↦ ∑ k ∈ s, b k * Φ k z) F atTop := by
  obtain ⟨K, hK⟩ := exists_tsum_le hl hs
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans ((hΦ 0).2.2.2 0)
    have h1 : (0 : ℝ) < 1 + |(0 : ℂ).re - l 0| ^ 2 := by positivity
    rw [le_div_iff₀ h1, zero_mul] at h
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hterm : ∀ (k : ℤ) (z : ℂ), ‖b k * deriv (Φ k) z‖ ≤
      M * C * Real.exp (τ * |z.im|) * (1 / (1 + |z.re - l k| ^ 2)) := by
    intro k z
    rw [norm_mul]
    refine (mul_le_mul (hb k) ((hΦ k).2.2.2 z) (norm_nonneg _) hM).trans_eq ?_
    ring
  set F : ℂ → ℂ := fun z ↦ ∑' k, b k * Φ k z
  have hlu : TendstoLocallyUniformly (fun (s : Finset ℤ) z ↦ ∑ k ∈ s, b k * Φ k z) F atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro L hL
    obtain ⟨R, hR, hLR⟩ := hL.isBounded.subset_closedBall_lt 0 0
    exact (tendstoUniformlyOn_sum_mul hτ.le hC hR.le (fun k ↦ (hΦ k).1.1) (fun k ↦ (hΦ k).2.1)
      (fun k ↦ (hΦ k).2.2.2) hb (hK 0).1).mono hLR
  have hpt : ∀ z, Tendsto (fun s : Finset ℤ ↦ ∑ k ∈ s, b k * Φ k z) atTop (𝓝 (F z)) :=
    fun z ↦ hlu.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  have hpd : ∀ s : Finset ℤ, Differentiable ℂ (fun z ↦ ∑ k ∈ s, b k * Φ k z) := fun s ↦
    Differentiable.fun_sum fun k _ ↦ ((hΦ k).1.1).const_mul (b k)
  have hFd : Differentiable ℂ F := differentiableOn_univ.1
    (hlu.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun s ↦ (hpd s).differentiableOn) isOpen_univ)
  have hder : ∀ z, ‖deriv F z‖ ≤ M * C * K * Real.exp (τ * |z.im|) := by
    intro z
    have h := (hlu.tendstoLocallyUniformlyOn.deriv
      (Eventually.of_forall fun s ↦ (hpd s).differentiableOn) isOpen_univ).tendsto_at
      (mem_univ z)
    refine le_of_tendsto h.norm (Eventually.of_forall fun s ↦ ?_)
    have hd : deriv (fun w ↦ ∑ k ∈ s, b k * Φ k w) z = ∑ k ∈ s, b k * deriv (Φ k) z := by
      rw [deriv_fun_sum fun k _ ↦ (((hΦ k).1.1).const_mul (b k)).differentiableAt]
      exact Finset.sum_congr rfl fun k _ ↦ deriv_const_mul (b k) ((hΦ k).1.1 z)
    rw [Function.comp_apply, hd]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm k z).trans ?_)
    rw [← Finset.mul_sum]
    have h1 : ∑ k ∈ s, 1 / (1 + |z.re - l k| ^ 2) ≤ K :=
      ((hK z.re).1.sum_le_tsum s fun k _ ↦ by positivity).trans (hK z.re).2
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    ring
  refine ⟨F, ⟨hFd, memBernstein_of_norm_le hτ.le hFd.deriv hder⟩, fun j ↦ ?_, hlu⟩
  refine tendsto_nhds_unique ((hpt _).sub (hpt _)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop {j}] with s hs'
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, (hΦ _).2.2.1, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.singleton_subset_iff.1 hs')]

/-- A locally finite set of positive lower density is the range of an increasing sequence with
bounded gaps. -/
private lemma exists_strictMono_of_lowerDensity_pos
    (hfin : ∀ x y : ℝ, (Λ ∩ Icc x y).Finite) (hD : 0 < lowerDensity Λ) :
    ∃ (l : ℤ → ℝ) (G : ℝ), StrictMono l ∧ range l = Λ ∧ ∀ k : ℤ, l (k + 1) - l k ≤ G := by
  obtain ⟨G, -, hne⟩ := exists_nonempty_inter_Ioo_of_lowerDensity_pos hD
  have habove : ¬ BddAbove Λ := by
    rintro ⟨B, hB⟩
    obtain ⟨y, hy, hy1⟩ := hne B
    exact (hB hy).not_gt hy1.1
  have hbelow : ¬ BddBelow Λ := by
    rintro ⟨B, hB⟩
    obtain ⟨y, hy, hy1⟩ := hne (B - G)
    exact (hB hy).not_gt (by linarith [hy1.2])
  obtain ⟨l, hl, rfl⟩ := exists_strictMono_range_eq hfin habove hbelow
  refine ⟨l, G, hl, rfl, fun k ↦ ?_⟩
  obtain ⟨y, ⟨j, rfl⟩, hy⟩ := hne (l k)
  have hkj : k + 1 ≤ j := hl.lt_iff_lt.1 hy.1
  linarith [hl.monotone hkj, hy.2]

/-- **Lemma 1.** A separated sequence with `D⁺(Λ) < τ/π` and `D⁻(Λ) > 0` is interpolating. -/
theorem isInterpolating_of_isSeparated (hτ : 0 < τ) (hΛ : IsSeparated Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) (hD' : 0 < lowerDensity Λ) :
    IsInterpolating τ Λ := by
  obtain ⟨l, G, hl, rfl, hgap⟩ :=
    exists_strictMono_of_lowerDensity_pos hΛ.finite_inter_Icc hD'
  intro a ha
  set M : ℝ := (divDiffNorm (range l) a).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hlip : LipOn (range l) a M :=
    (divDiffNorm_le_ofReal_iff hM).1 (ENNReal.ofReal_toReal ha).ge
  set b : ℤ → ℂ := fun k ↦ a (l (k + 1)) - a (l k) with hb
  have hbM : ∀ k, ‖b k‖ ≤ M * G := by
    intro k
    refine (hlip _ (mem_range_self _) _ (mem_range_self _)).trans ?_
    rw [abs_of_pos (sub_pos.2 (hl (lt_add_one k)))]
    exact mul_le_mul_of_nonneg_left (hgap k) hM
  obtain ⟨Φ, C, hΦ⟩ := exists_elementary_solutions hτ hl hΛ hD
  obtain ⟨F, hF, hdiff, -⟩ := exists_tendstoLocallyUniformly_sum hτ hl hΛ hΦ hbM
  set e : ℂ := F (l 0) - a (l 0)
  have hconst : ∀ j : ℤ, F (l j) - a (l j) = e := by
    have hstep : ∀ j : ℤ, F (l (j + 1)) - a (l (j + 1)) = F (l j) - a (l j) := by
      intro j
      have h := hdiff j
      simp only [hb] at h
      linear_combination h
    intro j
    induction j using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih =>
      have h := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  refine ⟨fun z ↦ F z + -e, hF.add (memLip_const hτ.le _), ?_⟩
  rintro x ⟨j, rfl⟩
  linear_combination hconst j

/-- A multiplier for `Γ` does not vanish at the real points outside `Γ`. -/
private lemma ne_zero_of_notMem {S : ℂ → ℂ} {c x : ℝ} (hs : IsSeparated Λ) (hc : 0 < c)
    (hlow : ∀ x d : ℝ, d ≤ 1 → (∀ y ∈ Λ, d ≤ |x - y|) → c * d ≤ ‖S x‖) (hx : x ∉ Λ) :
    S x ≠ 0 := by
  intro h
  obtain ⟨d, hd, hsep⟩ : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Λ, d ≤ |x - y| := by
    obtain ⟨d, hd, hsep⟩ := hs.insert x
    exact ⟨d, hd, fun y hy ↦ hsep x (mem_insert _ _) y (mem_insert_of_mem _ hy)
      fun e ↦ hx (e ▸ hy)⟩
  have h3 := hlow x (min 1 d) (min_le_left _ _) fun y hy ↦ (min_le_right _ _).trans (hsep y hy)
  rw [h, norm_zero] at h3
  exact absurd h3 (not_le.2 (mul_pos hc (lt_min one_pos hd)))

/-- The data of the second step of the splitting trick: the quotients `(a - H₁) / S` are bounded
on `Γ₂`, because `H₁ = a` on the relatively dense set `Γ₁`. -/
private lemma exists_bound_quotient {Γ₁ Γ₂ : Set ℝ} {a : ℝ → ℂ} {S H₁ : ℂ → ℂ}
    {c G M M₁ σ : ℝ} (hs : IsSeparated Γ₁) (hc : 0 < c)
    (hlow : ∀ x d : ℝ, d ≤ 1 → (∀ y ∈ Γ₁, d ≤ |x - y|) → c * d ≤ ‖S x‖) (hG : 0 < G)
    (hne : ∀ x : ℝ, (Γ₁ ∩ Ioo x (x + G)).Nonempty) (hM : 0 ≤ M) (hlip : LipOn (Γ₁ ∪ Γ₂) a M)
    (hH₁ : MemLip σ H₁) (hM₁ : ∀ x : ℝ, ‖deriv H₁ x‖ ≤ M₁) (hH₁a : ∀ x ∈ Γ₁, H₁ x = a x) :
    ∃ B : ℝ, ∀ μ ∈ Γ₂, ‖(a μ - H₁ μ) / S μ‖ ≤ B := by
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  refine ⟨(M + M₁) * max 1 G / c, fun μ hμ ↦ ?_⟩
  have hB : 0 ≤ (M + M₁) * max 1 G / c :=
    div_nonneg (mul_nonneg (add_nonneg hM hM₁0) (zero_le_one.trans (le_max_left _ _))) hc.le
  by_cases hμ1 : μ ∈ Γ₁
  · simpa [hH₁a μ hμ1] using hB
  -- a nearest point of `Γ₁`
  obtain ⟨y₀, hy₀, hy₀'⟩ := hne μ
  have hfin := hs.finite_inter_Icc (μ - G) (μ + G)
  have hy₀mem : y₀ ∈ Γ₁ ∩ Icc (μ - G) (μ + G) :=
    ⟨hy₀, by linarith [hy₀'.1], hy₀'.2.le⟩
  obtain ⟨μ', hμ', hmin⟩ := Set.exists_min_image _ (fun y ↦ |μ - y|) hfin ⟨y₀, hy₀mem⟩
  set t : ℝ := |μ - μ'|
  have ht0 : 0 < t := abs_pos.2 (sub_ne_zero.2 fun h ↦ hμ1 (h ▸ hμ'.1))
  have htG : t ≤ G := abs_le.2 ⟨by linarith [hμ'.2.2], by linarith [hμ'.2.1]⟩
  have hd : ∀ y ∈ Γ₁, min 1 t ≤ |μ - y| := by
    intro y hy
    refine (min_le_right _ _).trans ?_
    by_cases h : y ∈ Icc (μ - G) (μ + G)
    · exact hmin y ⟨hy, h⟩
    · refine htG.trans (le_of_not_gt fun h' ↦ h ?_)
      rw [abs_lt] at h'
      exact ⟨by linarith, by linarith⟩
  have hSμ := hlow μ (min 1 t) (min_le_left _ _) hd
  have hmin0 : 0 < min 1 t := lt_min one_pos ht0
  have hSpos : 0 < ‖S μ‖ := lt_of_lt_of_le (mul_pos hc hmin0) hSμ
  have hnum : ‖a μ - H₁ μ‖ ≤ (M + M₁) * t := by
    have h1 := hlip μ (Or.inr hμ) μ' (Or.inl hμ'.1)
    have h2 := hH₁.norm_sub_le hM₁ μ μ'
    have h3 : a μ - H₁ μ = (a μ - a μ') - (H₁ μ - H₁ μ') := by rw [hH₁a μ' hμ'.1]; ring
    rw [h3, add_mul]
    exact (_root_.norm_sub_le _ _).trans (add_le_add h1 h2)
  have htmax : t ≤ max 1 G * min 1 t := by
    rcases le_total t 1 with h | h
    · rw [min_eq_right h]
      exact le_mul_of_one_le_left ht0.le (le_max_left _ _)
    · rw [min_eq_left h, mul_one]
      exact htG.trans (le_max_right _ _)
  rw [norm_div, div_le_div_iff₀ hSpos hc]
  calc ‖a μ - H₁ μ‖ * c ≤ (M + M₁) * (max 1 G * min 1 t) * c := by
        gcongr
        exact hnum.trans (mul_le_mul_of_nonneg_left htmax (add_nonneg hM hM₁0))
    _ = (M + M₁) * max 1 G * (c * min 1 t) := by ring
    _ ≤ (M + M₁) * max 1 G * ‖S μ‖ :=
        mul_le_mul_of_nonneg_left hSμ
          (mul_nonneg (add_nonneg hM hM₁0) (zero_le_one.trans (le_max_left _ _)))

/-- If `H₁ ∈ B¹_σ` and `S, H₂ ∈ B_σ`, then `H₁ + S H₂ ∈ B¹_{2σ}`. -/
private lemma memLip_add_mul {σ : ℝ} (hσ : 0 ≤ σ) {H₁ S H₂ : ℂ → ℂ} (hH₁ : MemLip σ H₁)
    (hS : MemBernstein σ S) (hH₂ : MemBernstein σ H₂) :
    MemLip (σ + σ) (fun z ↦ H₁ z + S z * H₂ z) := by
  have hFd : Differentiable ℂ (fun z ↦ H₁ z + S z * H₂ z) := hH₁.1.add (hS.1.mul hH₂.1)
  -- every factor is bounded by a multiple of `e^{σ |Im z|}`
  have hbd : ∀ f : ℂ → ℂ, MemBernstein σ f → ∃ K : ℝ, 0 ≤ K ∧
      ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (σ * |z.im|) := by
    intro f hf
    obtain ⟨K, hK⟩ := hf.2.2
    exact ⟨K, (norm_nonneg _).trans (hK 0), hf.2.1.norm_le_mul_exp_abs_im hf.1 hK⟩
  obtain ⟨K1, hK1, b1⟩ := hbd _ hH₁.2
  obtain ⟨K2, hK2, b2⟩ := hbd _ hS
  obtain ⟨K3, hK3, b3⟩ := hbd _ (hS.deriv hσ)
  obtain ⟨K4, -, b4⟩ := hbd _ hH₂
  obtain ⟨K5, -, b5⟩ := hbd _ (hH₂.deriv hσ)
  refine ⟨hFd, memBernstein_of_norm_le (K := K1 + K3 * K4 + K2 * K5) (add_nonneg hσ hσ)
    hFd.deriv fun z ↦ ?_⟩
  have hder : deriv (fun z ↦ H₁ z + S z * H₂ z) z =
      deriv H₁ z + (deriv S z * H₂ z + S z * deriv H₂ z) :=
    ((hH₁.1 z).hasDerivAt.add ((hS.1 z).hasDerivAt.mul (hH₂.1 z).hasDerivAt)).deriv
  set E : ℝ := Real.exp (σ * |z.im|) with hE
  have hEE : Real.exp ((σ + σ) * |z.im|) = E * E := by rw [hE, ← Real.exp_add, add_mul]
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have t1 : ‖deriv H₁ z‖ ≤ K1 * (E * E) :=
    (b1 z).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hE0 hE1) hK1)
  have t2 : ‖deriv S z * H₂ z‖ ≤ K3 * K4 * (E * E) := by
    rw [norm_mul]
    exact (mul_le_mul (b3 z) (b4 z) (norm_nonneg _) (mul_nonneg hK3 hE0)).trans_eq (by ring)
  have t3 : ‖S z * deriv H₂ z‖ ≤ K2 * K5 * (E * E) := by
    rw [norm_mul]
    exact (mul_le_mul (b2 z) (b5 z) (norm_nonneg _) (mul_nonneg hK2 hE0)).trans_eq (by ring)
  rw [hder, hEE]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add t1 ((norm_add_le _ _).trans (add_le_add t2 t3))).trans_eq ?_
  ring

/-- The splitting trick of Bøe and Nicolau, (14)–(15): if `Γ₁` and `Γ₂` are separated, both with
upper density less than `τ/(2π)`, `Γ₁` is relatively dense and is interpolating for `B¹_{τ/2}`, then
`Γ₁ ∪ Γ₂` is interpolating for `B¹_τ`. -/
theorem isInterpolating_union {Γ₁ Γ₂ : Set ℝ} (hτ : 0 < τ) (h₁ : IsSeparated Γ₁)
    (h₂ : IsSeparated Γ₂)
    (hD₁ : upperDensity Γ₁ < ENNReal.ofReal (τ / 2 / Real.pi))
    (hD₂ : upperDensity Γ₂ < ENNReal.ofReal (τ / 2 / Real.pi))
    (hdense : 0 < lowerDensity Γ₁) (hi : IsInterpolating (τ / 2) Γ₁) :
    IsInterpolating τ (Γ₁ ∪ Γ₂) := by
  have hτ2 : 0 < τ / 2 := by positivity
  obtain ⟨S, Z, hS⟩ := exists_isMultiplier hτ2 h₁ hD₁
  obtain ⟨CS, hCS⟩ := hS.norm_le
  obtain ⟨c, hc, hlow⟩ := hS.le_norm_real
  obtain ⟨G, hG, hne⟩ := exists_nonempty_inter_Ioo_of_lowerDensity_pos hdense
  intro a ha
  set M : ℝ := (divDiffNorm (Γ₁ ∪ Γ₂) a).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hlip : LipOn (Γ₁ ∪ Γ₂) a M :=
    (divDiffNorm_le_ofReal_iff hM).1 (ENNReal.ofReal_toReal ha).ge
  obtain ⟨H₁, hH₁, hH₁a⟩ := hi a (ne_top_of_le_ne_top ha (divDiffNorm_mono subset_union_left))
  obtain ⟨M₁, hM₁⟩ := hH₁.2.2.2
  set b : ℝ → ℂ := fun μ ↦ (a μ - H₁ μ) / S μ with hb
  have hbound : ∃ B : ℝ, ∀ μ ∈ Γ₂, ‖b μ‖ ≤ B :=
    exists_bound_quotient h₁ hc hlow hG hne hM hlip hH₁ hM₁ hH₁a
  obtain ⟨H₂, hH₂, hH₂b⟩ := (beurling_interpolation hτ2).2 ⟨h₂, hD₂⟩ b hbound
  set F : ℂ → ℂ := fun z ↦ H₁ z + S z * H₂ z with hF
  refine ⟨F, ?_, fun x hx ↦ ?_⟩
  · have h := memLip_add_mul hτ2.le hH₁
      (memBernstein_of_norm_le hτ2.le hS.differentiable hCS) hH₂
    rwa [add_halves] at h
  · by_cases h1 : x ∈ Γ₁
    · simp [hF, hS.eq_zero x h1, hH₁a x h1]
    have h2 : x ∈ Γ₂ := hx.resolve_left h1
    have hS0 : S x ≠ 0 := ne_zero_of_notMem h₁ hc hlow h1
    rw [hF]
    simp only [hH₂b x h2, hb]
    rw [mul_div_cancel₀ _ hS0]
    ring

/-- Adding to a set with at most two points in short intervals a separated set at positive
distance keeps this property. -/
private lemma exists_encard_inter_Ioo_union_le_two {T : Set ℝ} {κ : ℝ}
    (h2 : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2) (hT : IsSeparated T)
    (hκ : 0 < κ) (hdist : ∀ x ∈ Λ, ∀ t ∈ T, κ ≤ |x - t|) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, ((Λ ∪ T) ∩ Ioo x (x + ε)).encard ≤ 2 := by
  obtain ⟨ε, hε, hΛ⟩ := h2
  obtain ⟨d, hd, hT⟩ := hT
  refine ⟨min ε (min κ d), lt_min hε (lt_min hκ hd), fun x ↦ ?_⟩
  have hmε : min ε (min κ d) ≤ ε := min_le_left _ _
  have hmκ : min ε (min κ d) ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hmd : min ε (min κ d) ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hclose : ∀ u ∈ Ioo x (x + min ε (min κ d)), ∀ v ∈ Ioo x (x + min ε (min κ d)),
      |u - v| < min ε (min κ d) := by
    intro u hu v hv
    rw [abs_lt]
    exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  by_cases h : (T ∩ Ioo x (x + min ε (min κ d))).Nonempty
  · obtain ⟨t, ht, htI⟩ := h
    have hsub : (Λ ∪ T) ∩ Ioo x (x + min ε (min κ d)) ⊆ {t} := by
      rintro u ⟨hu | hu, huI⟩
      · exact absurd (hdist u hu t ht) (not_le.2 ((hclose u huI t htI).trans_le hmκ))
      · by_contra hne
        exact absurd (hT u hu t ht hne) (not_le.2 ((hclose u huI t htI).trans_le hmd))
    exact (encard_le_encard hsub).trans (by rw [encard_singleton]; exact one_le_two)
  · refine (encard_le_encard ?_).trans (hΛ x)
    rintro u ⟨hu | hu, huI⟩
    · exact ⟨hu, huI.1, huI.2.trans_le (by linarith)⟩
    · exact absurd ⟨u, hu, huI⟩ h

/-- If intervals of length `ε` contain at most two points of an increasing sequence, the two
subsequences of every other point are separated. -/
private lemma isSeparated_range_two_mul_add (hl : StrictMono l) {ε : ℝ} (hε : 0 < ε)
    (h3 : ∀ x : ℝ, (range l ∩ Ioo x (x + ε)).encard ≤ 2) (i : ℤ) :
    IsSeparated (range fun k : ℤ ↦ l (2 * k + i)) := by
  -- three consecutive points are not close
  have hsep : ∀ k : ℤ, ε ≤ l (k + 2) - l k := by
    intro k
    by_contra h
    rw [not_le] at h
    have h01 : l k < l (k + 1) := hl (by omega)
    have h12 : l (k + 1) < l (k + 2) := hl (by omega)
    set x : ℝ := l k - (ε - (l (k + 2) - l k)) / 2 with hx
    have hsub : ({l k, l (k + 1), l (k + 2)} : Set ℝ) ⊆ range l ∩ Ioo x (x + ε) := by
      rintro u (rfl | rfl | rfl)
      all_goals refine ⟨mem_range_self _, ?_, ?_⟩ <;> rw [hx] <;> linarith
    have h4 : ({l k, l (k + 1), l (k + 2)} : Set ℝ).encard = 3 := by
      rw [encard_insert_of_notMem, encard_pair h12.ne]
      · rfl
      · simp [h01.ne, (h01.trans h12).ne]
    have h5 := h4 ▸ (encard_le_encard hsub).trans (h3 x)
    exact absurd h5 (by decide)
  have key : ∀ m n : ℤ, m < n → ε ≤ l (2 * n + i) - l (2 * m + i) := by
    intro m n hmn
    have h1 : 2 * m + i + 2 ≤ 2 * n + i := by omega
    linarith [hsep (2 * m + i), hl.monotone h1]
  refine ⟨ε, hε, ?_⟩
  rintro u ⟨m, rfl⟩ v ⟨n, rfl⟩ huv
  rcases lt_trichotomy m n with h | rfl | h
  · rw [abs_sub_comm]
    exact (key m n h).trans (le_abs_self _)
  · exact absurd rfl huv
  · exact (key n m h).trans (le_abs_self _)

/-- A sequence is the union of its terms of even and of odd index. -/
private lemma range_eq_union_range_two_mul (l : ℤ → ℝ) :
    range l = (range fun k : ℤ ↦ l (2 * k + 0)) ∪ range fun k : ℤ ↦ l (2 * k + 1) := by
  refine Subset.antisymm ?_ (union_subset (range_subset_iff.2 fun k ↦ mem_range_self _)
    (range_subset_iff.2 fun k ↦ mem_range_self _))
  rintro u ⟨n, rfl⟩
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨k, by simp⟩
  · exact Or.inr ⟨k, rfl⟩

/-- **Theorem 1, sufficiency.** -/
theorem isInterpolating_of_upperDensity_lt (hτ : 0 < τ)
    (h2 : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) : IsInterpolating τ Λ := by
  obtain ⟨T, -, hTs, ⟨κ, hκ, hdist⟩, hDu, hDl⟩ :=
    exists_union_lowerDensity_pos (div_pos hτ Real.pi_pos) h2 hD
  set Γ : Set ℝ := Λ ∪ T
  refine (IsInterpolating.mono hτ (?_ : IsInterpolating τ Γ) subset_union_left).1
  have h2Γ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Γ ∩ Ioo x (x + ε)).encard ≤ 2 :=
    exists_encard_inter_Ioo_union_le_two h2 hTs hκ hdist
  obtain ⟨Λ₁, Λ₂, hs1, hs2, -, hunion⟩ := exists_separated_union_iff.2 h2Γ
  have hfin : ∀ x y : ℝ, (Γ ∩ Icc x y).Finite := by
    intro x y
    rw [hunion, union_inter_distrib_right]
    exact (hs1.finite_inter_Icc x y).union (hs2.finite_inter_Icc x y)
  obtain ⟨l, -, hl, hrange, -⟩ := exists_strictMono_of_lowerDensity_pos hfin hDl
  rw [← hrange] at hDu hDl hfin h2Γ ⊢
  obtain ⟨ε, hε, h3⟩ := h2Γ
  have hhalf := isSeparated_range_two_mul_add hl hε h3
  have hhalfD : ∀ i : ℤ,
      upperDensity (range fun k : ℤ ↦ l (2 * k + i)) < ENNReal.ofReal (τ / 2 / Real.pi) := by
    intro i
    rw [(density_half hl i hfin).1, div_right_comm, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat]
    exact ENNReal.div_lt_div_right two_ne_zero ENNReal.ofNat_ne_top hDu
  have hhalfl : 0 < lowerDensity (range fun k : ℤ ↦ l (2 * k + 0)) := by
    rw [(density_half hl 0 hfin).2]
    exact ENNReal.div_pos hDl.ne' ENNReal.ofNat_ne_top
  rw [range_eq_union_range_two_mul l]
  exact isInterpolating_union hτ (hhalf 0) (hhalf 1) (hhalfD 0) (hhalfD 1) hhalfl
    (isInterpolating_of_isSeparated (by positivity) (hhalf 0) (hhalfD 0) hhalfl)

end BandLip
