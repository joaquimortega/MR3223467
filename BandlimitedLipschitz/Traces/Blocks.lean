/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Contour
public import BandlimitedLipschitz.SineType
public import BandlimitedLipschitz.Traces.Estimates

/-!
# The functions `Ψ_n` of Section 5

The residue theorem between two vertical lines for the integrand of the discrete Hilbert transform,
the block functions of (24) and Claim 12. See `blueprint/M13_Traces.md`.
-/

open Set Filter Topology AnalysisToolkit MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {S : ℂ → ℂ} {l : ℤ → ℝ} {a b : ℤ → ℂ}

/-- The setting of Section 5: `S` is a sine-type function with zeros `l n`, all real and not zero,
in increasing order. -/
structure IsSineTypeSeq (S : ℂ → ℂ) (l : ℤ → ℝ) : Prop where
  isSineType : IsSineType S
  strictMono : StrictMono l
  eq_zero_iff : ∀ z : ℂ, S z = 0 ↔ ∃ n : ℤ, z = l n
  ne_zero : ∀ n : ℤ, l n ≠ 0

/-- The main example with `0 ∉ Λ`: the zeros `n + 1/2` of `sin (π (z + 1/2)) = cos (π z)`. -/
theorem isSineTypeSeq_sin_add_half :
    IsSineTypeSeq (fun z ↦ Complex.sin (Real.pi * (z + 1 / 2))) (fun n ↦ (n : ℝ) + 1 / 2) where
  isSineType := by
    have h := isSineType_sin
    obtain ⟨t, ht⟩ := h.expType
    obtain ⟨δ, hδ, hsep⟩ := h.separated
    obtain ⟨c, C, A, hc, hg⟩ := h.growth
    have hd (z : ℂ) : deriv (fun z ↦ Complex.sin (Real.pi * (z + 1 / 2))) z =
        deriv (fun z ↦ Complex.sin (Real.pi * z)) (z + 1 / 2) :=
      deriv_comp_add_const (f := fun z ↦ Complex.sin (Real.pi * z)) (a := 1 / 2) (x := z)
    refine ⟨by fun_prop, ⟨t, ht.comp_add_const _⟩, fun z hz ↦ ?_, ⟨δ, hδ, fun z w hz hw hne ↦ ?_⟩,
      ⟨c, C, A, hc, fun z hz ↦ ?_⟩⟩
    · rw [hd]; exact h.simple _ hz
    · simpa using hsep (z + 1 / 2) (w + 1 / 2) hz hw (by simpa using hne)
    · simpa using hg (z + 1 / 2) (by simpa using hz)
  strictMono := fun a b hab ↦ by simpa using hab
  eq_zero_iff := fun z ↦ by
    rw [Complex.sin_eq_zero_iff]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      have : z + 1 / 2 = k := mul_left_cancel₀ hpi (by rw [hk]; ring)
      push_cast; linear_combination this
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by push_cast; ring⟩
  ne_zero := fun n h ↦ by
    have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (n : ℝ) + 1) = 0)
    omega

/-- `(1/2πi) ∫_{Re ζ = c} (1/(ζ - z) - 1/ζ) dζ / S(ζ)`, the integral of (24) and of `I_n`
in (26). -/
def lineKernel (S : ℂ → ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  1 / (2 * Real.pi) *
    ∫ t : ℝ, (1 / (c + t * Complex.I - z) - 1 / (c + t * Complex.I)) / S (c + t * Complex.I)

/-! ### Lower bounds on lines and at the zeros -/

/-- Real zeros: `S` is large on a vertical line that stays away from them. -/
theorem IsSineTypeSeq.exists_le_norm_line (h : IsSineTypeSeq S l) {κ : ℝ} (hκ : 0 < κ) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : ℂ, (∀ n, κ ≤ |z.re - l n|) →
      k * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖ := by
  obtain ⟨k, hk, hb⟩ := h.isSineType.exists_le_norm hκ
  refine ⟨k, hk, fun z hz ↦ hb z fun w hw ↦ ?_⟩
  obtain ⟨n, rfl⟩ := (h.eq_zero_iff w).1 hw
  refine (hz n).trans (le_trans ?_ (Complex.abs_re_le_norm _))
  simp

/-- `S` vanishes at the points of the sequence. -/
theorem IsSineTypeSeq.apply_zero (h : IsSineTypeSeq S l) (n : ℤ) : S (l n) = 0 :=
  (h.eq_zero_iff _).2 ⟨n, rfl⟩

/-- `S` does not vanish at a real point outside the sequence. -/
theorem IsSineTypeSeq.apply_ne_zero (h : IsSineTypeSeq S l) {x : ℝ}
    (hx : ∀ n, x ≠ l n) : S x ≠ 0 := fun h0 ↦ by
  obtain ⟨n, hn⟩ := (h.eq_zero_iff _).1 h0
  exact hx n (by exact_mod_cast hn)

/-- `S` does not vanish at the origin. -/
theorem IsSineTypeSeq.apply_zero_ne (h : IsSineTypeSeq S l) : S 0 ≠ 0 := by
  have := h.apply_ne_zero (x := 0) fun n ↦ (h.ne_zero n).symm
  simpa using this

/-- A point that is not a zero has positive distance from the zeros. -/
theorem IsSineTypeSeq.exists_le_abs_sub (h : IsSineTypeSeq S l) {x : ℝ}
    (hx : ∀ n, x ≠ l n) : ∃ d : ℝ, 0 < d ∧ ∀ n, d ≤ |x - l n| := by
  have hne : ∀ᶠ z in 𝓝 (x : ℂ), S z ≠ 0 :=
    h.isSineType.differentiable.continuous.continuousAt.eventually_ne (h.apply_ne_zero hx)
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.1 hne
  refine ⟨d, hd, fun n ↦ le_of_not_gt fun hn ↦ hb (y := (l n : ℂ)) ?_ (h.apply_zero n)⟩
  rwa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-- Lines at a fixed distance to the right of the zeros, away from the zeros and from the points
of `B`. -/
theorem IsSineTypeSeq.exists_shift (h : IsSineTypeSeq S l) {d : ℝ} (hd : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ 2 * s ≤ d ∧ (∀ n, 2 * s ≤ l (n + 1) - l n) ∧ ∀ n, 2 * s ≤ |l n| := by
  obtain ⟨δ, G, hδ, hg⟩ := h.isSineType.exists_gap_le h.strictMono h.eq_zero_iff
  obtain ⟨r, hr, h0⟩ := h.exists_le_abs_sub (x := 0) fun n ↦ (h.ne_zero n).symm
  refine ⟨min (min δ r) d / 2, by have := lt_min (lt_min hδ hr) hd; positivity, ?_, fun n ↦ ?_,
    fun n ↦ ?_⟩
  · linarith [min_le_right (min δ r) d]
  · linarith [min_le_left (min δ r) d, min_le_left δ r, (hg n).1]
  · have := h0 n
    rw [zero_sub, abs_neg] at this
    linarith [min_le_left (min δ r) d, min_le_right δ r]

/-- The line `Re z = l n + s` stays at distance `κ` from all the points `l m`. -/
theorem le_abs_line_sub (hl : StrictMono l) {s κ : ℝ} (hs : κ ≤ s)
    (hg : ∀ n, l n + s + κ ≤ l (n + 1)) (n m : ℤ) : κ ≤ |l n + s - l m| := by
  rcases le_or_gt m n with hm | hm
  · have := hl.monotone hm
    exact le_trans (by linarith) (le_abs_self _)
  · have := hl.monotone (show n + 1 ≤ m by omega)
    exact le_trans (by linarith [hg n]) (neg_le_abs _)

/-- Real zeros: `S` is uniformly large on the lines within `κ / 2` of the lines
`Re z = l n + s`. -/
theorem IsSineTypeSeq.exists_le_norm_near_line (h : IsSineTypeSeq S l) {s κ : ℝ} (hκ : 0 < κ)
    (hs : κ ≤ s) (hs' : ∀ n, l n + s + κ ≤ l (n + 1)) :
    ∃ k : ℝ, 0 < k ∧ ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → ∀ t : ℝ,
      k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖ := by
  obtain ⟨k, hk, hlow⟩ := h.exists_le_norm_line (half_pos hκ)
  refine ⟨k, hk, fun n c hc t ↦ ?_⟩
  refine (le_of_eq (by simp)).trans (hlow (c + t * Complex.I) fun m ↦ ?_)
  have h1 := le_abs_line_sub h.strictMono hs hs' n m
  have h2 := abs_sub_le (l n + s) c (l m)
  rw [abs_sub_comm (l n + s) c] at h2
  have h3 : ((c : ℂ) + t * Complex.I).re = c := by simp
  rw [h3]
  linarith

/-- The derivative of `S` is bounded below on the zeros. -/
theorem IsSineTypeSeq.exists_le_norm_deriv (h : IsSineTypeSeq S l) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖deriv S (l n)‖ := by
  obtain ⟨δ, G, hδ, hg⟩ := h.isSineType.exists_gap_le h.strictMono h.eq_zero_iff
  obtain ⟨k, hk, hb⟩ := h.isSineType.exists_le_norm (κ := δ / 2) (half_pos hδ)
  have hsep : ∀ n m : ℤ, m ≠ n → δ ≤ |l n - l m| := fun n m hm ↦ by
    rcases lt_or_gt_of_ne hm with hm | hm
    · have h1 := h.strictMono.monotone (show m ≤ n - 1 by omega)
      have h2 := (hg (n - 1)).1
      rw [sub_add_cancel] at h2
      exact le_trans (by linarith) (le_abs_self _)
    · have h1 := h.strictMono.monotone (show n + 1 ≤ m by omega)
      exact le_trans (by linarith [(hg n).1]) (neg_le_abs _)
  refine ⟨k / (δ / 2), by positivity, fun n ↦ ?_⟩
  set g := dslope S (l n) with hgdef
  have hgd : Differentiable ℂ g := fun z ↦
    ((Complex.differentiableOn_dslope (s := univ) univ_mem).2
      h.isSineType.differentiable.differentiableOn).differentiableAt univ_mem
  have hfac : ∀ z, (z - l n) * g z = S z := fun z ↦ by
    have := sub_smul_dslope S (l n) z
    rwa [h.apply_zero, sub_zero, smul_eq_mul] at this
  have hgn : g (l n) = deriv S (l n) := dslope_same _ _
  have hne : ∀ z ∈ Metric.closedBall (l n : ℂ) (δ / 2), g z ≠ 0 := by
    intro z hz hz0
    rcases eq_or_ne z (l n) with rfl | hzn
    · exact h.isSineType.simple _ (h.apply_zero n) (hgn ▸ hz0)
    · have hS : S z = 0 := by rw [← hfac, hz0, mul_zero]
      obtain ⟨m, rfl⟩ := (h.eq_zero_iff _).1 hS
      have hmn : m ≠ n := fun e ↦ hzn (by rw [e])
      rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm] at hz
      linarith [hsep n m hmn]
  have hsph : ∀ z ∈ Metric.sphere (l n : ℂ) (δ / 2), k / (δ / 2) ≤ ‖g z‖ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have h1 : k ≤ ‖S z‖ := by
      refine le_trans (le_mul_of_one_le_right hk.le (Real.one_le_exp (by positivity)))
        (hb z fun w hw ↦ ?_)
      obtain ⟨m, rfl⟩ := (h.eq_zero_iff _).1 hw
      rcases eq_or_ne m n with rfl | hmn
      · exact hz.ge
      · have h2 : δ ≤ ‖(l n : ℂ) - l m‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real]
          exact hsep n m hmn
        have h3 := norm_sub_le_norm_sub_add_norm_sub (l n : ℂ) z (l m)
        rw [norm_sub_rev (l n : ℂ) z, hz] at h3
        linarith
    rw [div_le_iff₀ (half_pos hδ), mul_comm, ← hz, ← norm_mul, hfac]
    exact h1
  have hinv : ‖(g (l n))⁻¹‖ ≤ (k / (δ / 2))⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z ↦ (g z)⁻¹)
      (U := Metric.ball (l n : ℂ) (δ / 2)) Metric.isBounded_ball ?_ (fun z hz ↦ ?_)
      (subset_closure (Metric.mem_ball_self (half_pos hδ)))
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (half_pos hδ).ne']
      exact fun z hz ↦ ((hgd z).inv (hne z hz)).differentiableWithinAt
    · rw [frontier_ball _ (half_pos hδ).ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ (by positivity) (hsph z hz)
  rw [norm_inv, hgn] at hinv
  have hpos : 0 < ‖deriv S (l n)‖ :=
    norm_pos_iff.2 (h.isSineType.simple _ (h.apply_zero n))
  exact (inv_le_inv₀ hpos (by positivity)).1 hinv

/-! ### The line kernel -/

/-- A point of the line `Re ζ = c` is at distance at least `|c - Re z|` from `z`. -/
theorem norm_line_sub_ge (c t : ℝ) (z : ℂ) : |c - z.re| ≤ ‖(c : ℂ) + t * Complex.I - z‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp

/-- The line `Re ζ = c` does not pass through `z` if `Re z ≠ c`. -/
private lemma line_sub_ne_zero {c t : ℝ} {z : ℂ} (hz : z.re ≠ c) :
    (c : ℂ) + t * Complex.I - z ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.re h0
  simp [sub_eq_zero] at this
  exact hz this.symm

/-- The line `Re ζ = c` does not pass through `0` if `c ≠ 0`. -/
private lemma line_ne_zero {c t : ℝ} (hc : c ≠ 0) : (c : ℂ) + t * Complex.I ≠ 0 := by
  simpa using line_sub_ne_zero (t := t) (z := 0) (by simpa using hc.symm)

/-- `S` has no zeros on a line on which it has the lower bound of a sine-type function. -/
private lemma ne_zero_of_le_norm_line {c k : ℝ} (hk : 0 < k)
    (hlow : ∀ t : ℝ, k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) (t : ℝ) :
    S (c + t * Complex.I) ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hlow t))

/-- A function that is `O(e^{-π|t|})` divided by `S` on the line. -/
private lemma norm_div_line_le {c k K t : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hlow : ∀ t : ℝ, k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) {w : ℂ}
    (hw : ‖w‖ ≤ K) :
    ‖w / S (c + t * Complex.I)‖ ≤ K / k * Real.exp (-(Real.pi * |t|)) := by
  rw [norm_div, Real.exp_neg, ← div_eq_mul_inv, div_div]
  exact div_le_div₀ hK hw (by positivity) (hlow t)

/-- A continuous bounded function divided by `S` is integrable on the line. -/
private lemma integrable_div_line (hS : Continuous S) {c k K : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hlow : ∀ t : ℝ, k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) {g : ℝ → ℂ}
    (hg : Continuous g) (hb : ∀ t, ‖g t‖ ≤ K) :
    Integrable fun t : ℝ ↦ g t / S (c + t * Complex.I) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).const_mul (K / k)).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun t ↦ norm_div_line_le hk hK hlow (hb t))
  exact hg.div (by fun_prop) (ne_zero_of_le_norm_line hk hlow)

/-- The integral over a line of a bounded function divided by `S`. -/
theorem norm_integral_div_line_le {c k K : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hlow : ∀ t : ℝ, k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) {g : ℝ → ℂ}
    (hb : ∀ t, ‖g t‖ ≤ K) :
    ‖∫ t : ℝ, g t / S (c + t * Complex.I)‖ ≤ K / k * (2 / Real.pi) := by
  refine (norm_integral_le_of_norm_le
    ((TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).const_mul (K / k))
    (.of_forall fun t ↦ norm_div_line_le hk hK hlow (hb t))).trans_eq ?_
  rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs Real.pi_pos]

/-- The size of the line kernel. -/
theorem norm_lineKernel_le {c k A B : ℝ} (hk : 0 < k) (hA : 0 < A) (hB : 0 < B)
    (hlow : ∀ t : ℝ, k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) (hAc : A ≤ |c|)
    {z : ℂ} (hBz : B ≤ |c - z.re|) :
    ‖lineKernel S c z‖ ≤ ‖z‖ / (Real.pi ^ 2 * k) / (A * B) := by
  have hc : c ≠ 0 := abs_pos.1 (hA.trans_le hAc)
  have hz : z.re ≠ c := fun e ↦ by
    rw [e, sub_self, abs_zero] at hBz
    exact hB.not_ge hBz
  have hb : ∀ t : ℝ, ‖1 / ((c : ℂ) + t * Complex.I - z) - 1 / ((c : ℂ) + t * Complex.I)‖ ≤
      ‖z‖ / (A * B) := by
    intro t
    have h1 := line_sub_ne_zero (t := t) hz
    have h2 := line_ne_zero (t := t) hc
    rw [div_sub_div _ _ h1 h2, one_mul, mul_one, sub_sub_cancel, norm_div, norm_mul, mul_comm A]
    have h3 : A ≤ ‖(c : ℂ) + t * Complex.I‖ := by
      have := norm_line_sub_ge c t 0
      simp only [Complex.zero_re, sub_zero] at this
      exact hAc.trans this
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul (hBz.trans (norm_line_sub_ge c t z)) h3 hA.le (norm_nonneg _))
  have := norm_integral_div_line_le hk (by positivity) hlow hb
  have h2pi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    simp [abs_of_pos Real.pi_pos]
  rw [lineKernel, norm_mul, h2pi]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  field_simp

/-- The two parts of the integrand of the line kernel are integrable. -/
private lemma integrable_lineKernel (hS : Continuous S) {c k : ℝ} (hk : 0 < k)
    (hlow : ∀ t : ℝ, k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) (hc : c ≠ 0)
    {z : ℂ} (hz : z.re ≠ c) :
    Integrable (fun t : ℝ ↦ 1 / (((c : ℂ) + t * Complex.I - z) * S (c + t * Complex.I))) ∧
      Integrable fun t : ℝ ↦ 1 / (((c : ℂ) + t * Complex.I) * S (c + t * Complex.I)) := by
  have key : ∀ w : ℂ, w.re ≠ c →
      Integrable fun t : ℝ ↦ 1 / (((c : ℂ) + t * Complex.I - w) * S (c + t * Complex.I)) := by
    intro w hw
    have hpos : 0 < |c - w.re| := abs_pos.2 (sub_ne_zero.2 hw.symm)
    have := integrable_div_line hS hk (K := 1 / |c - w.re|) (by positivity) hlow
      (g := fun t : ℝ ↦ 1 / ((c : ℂ) + t * Complex.I - w))
      (continuous_const.div (by fun_prop) fun t ↦ line_sub_ne_zero hw) (fun t ↦ by
        rw [norm_div, norm_one]
        exact one_div_le_one_div_of_le hpos (norm_line_sub_ge c t w))
    simpa only [div_div] using this
  exact ⟨key z hz, by simpa using key 0 (by simpa using hc.symm)⟩

/-- Differentiation of the line kernel under the integral sign. -/
private lemma hasDerivAt_lineKernel (hS : Continuous S) {c k : ℝ} (hk : 0 < k)
    (hlow : ∀ t : ℝ, k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) (hc : c ≠ 0)
    {z : ℂ} (hz : z.re ≠ c) :
    HasDerivAt (lineKernel S c) (1 / (2 * Real.pi) *
      ∫ t : ℝ, 1 / (((c : ℂ) + t * Complex.I - z) ^ 2 * S (c + t * Complex.I))) z := by
  set B : ℝ := |c - z.re| / 2 with hBdef
  have hB : 0 < B := by
    have := abs_pos.2 (sub_ne_zero.2 hz.symm)
    positivity
  have hball : ∀ w ∈ Metric.ball z B, B ≤ |c - w.re| := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := (Complex.abs_re_le_norm (w - z)).trans hw.le
    rw [Complex.sub_re] at h1
    have h2 := abs_sub_le c w.re z.re
    linarith
  have hre : ∀ w ∈ Metric.ball z B, w.re ≠ c := fun w hw e ↦ by
    have := hball w hw
    rw [e, sub_self, abs_zero] at this
    exact hB.not_ge this
  have hne := ne_zero_of_le_norm_line hk hlow
  have hcont : ∀ w ∈ Metric.ball z B, Continuous fun t : ℝ ↦
      (1 / ((c : ℂ) + t * Complex.I - w) - 1 / ((c : ℂ) + t * Complex.I)) /
        S (c + t * Complex.I) := fun w hw ↦
    ((continuous_const.div (by fun_prop) fun t ↦ line_sub_ne_zero (hre w hw)).sub
      (continuous_const.div (by fun_prop) fun t ↦ line_ne_zero hc)).div (by fun_prop) hne
  have hcont' : Continuous fun t : ℝ ↦
      1 / (((c : ℂ) + t * Complex.I - z) ^ 2 * S (c + t * Complex.I)) :=
    continuous_const.div (by fun_prop) fun t ↦
      mul_ne_zero (pow_ne_zero _ (line_sub_ne_zero hz)) (hne t)
  have hint : Integrable fun t : ℝ ↦
      (1 / ((c : ℂ) + t * Complex.I - z) - 1 / ((c : ℂ) + t * Complex.I)) /
        S (c + t * Complex.I) := by
    obtain ⟨h1, h2⟩ := integrable_lineKernel hS hk hlow hc hz
    refine (h1.sub h2).congr (.of_forall fun t ↦ ?_)
    simp only [Pi.sub_apply]
    rw [sub_div, div_div, div_div]
  refine HasDerivAt.const_mul _ (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (t : ℝ) ↦ (1 / ((c : ℂ) + t * Complex.I - w) - 1 / ((c : ℂ) + t * Complex.I)) /
      S (c + t * Complex.I))
    (F' := fun w (t : ℝ) ↦ 1 / (((c : ℂ) + t * Complex.I - w) ^ 2 * S (c + t * Complex.I)))
    (bound := fun t ↦ 1 / B ^ 2 / k * Real.exp (-(Real.pi * |t|)))
    (Metric.ball_mem_nhds z hB) ?_ hint hcont'.aestronglyMeasurable ?_
    ((TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).const_mul _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds z hB] with w hw
    exact (hcont w hw).aestronglyMeasurable
  · refine .of_forall fun t w hw ↦ ?_
    rw [← div_div]
    refine norm_div_line_le hk (by positivity) hlow ?_
    rw [norm_div, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hB.le ((hball w hw).trans (norm_line_sub_ge c t w)) 2)
  · refine .of_forall fun t w hw ↦ ?_
    have h1 := line_sub_ne_zero (t := t) (hre w hw)
    have h2 := ((((hasDerivAt_id w).const_sub ((c : ℂ) + t * Complex.I)).fun_inv h1).sub_const
      (((c : ℂ) + t * Complex.I)⁻¹)).div_const (S (c + t * Complex.I))
    simp only [id, neg_neg] at h2
    simp only [one_div, mul_inv, ← div_eq_mul_inv]
    simpa only [one_div] using h2

/-! ### The residues of the integrand of the discrete Hilbert transform -/

/-- The residue at a real point `x ∉ Λ` of `g(z) (1/(x - z) + 1/z) / S(z)` is `-g(x) / S(x)`. -/
private lemma IsSineTypeSeq.tendsto_sub_mul_point (h : IsSineTypeSeq S l) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {x : ℝ} (hx : ∀ n, x ≠ l n) (hx0 : x ≠ 0) :
    Tendsto (fun z ↦ (z - x) * (g z * (1 / (x - z) + 1 / z) / S z)) (𝓝[≠] (x : ℂ))
      (𝓝 (-(g x / S x))) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hcont : ∀ F : ℂ → ℂ, Differentiable ℂ F → Tendsto F (𝓝[≠] (x : ℂ)) (𝓝 (F x)) :=
    fun F hF ↦ (hF x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (x : ℂ)) (𝓝 x) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z : ℂ ↦ g z * ((z - x) / z - 1) / S z) (𝓝[≠] (x : ℂ))
      (𝓝 (g x * (((x : ℂ) - x) / x - 1) / S x)) :=
    ((hcont g hg).mul (((hid.sub_const _).div hid hxC).sub_const _)).div
      (hcont S h.isSineType.differentiable) (h.apply_ne_zero hx)
  have e0 : -(g x / S x) = g x * (((x : ℂ) - x) / x - 1) / S x := by
    rw [sub_self, zero_div, zero_sub]
    ring
  rw [e0]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h2 : z - x ≠ 0 := sub_ne_zero.2 hz
  have e : (z - x) * (1 / (x - z)) = -1 := by
    rw [← neg_sub z (x : ℂ), one_div_neg_eq_neg_one_div, mul_neg, mul_one_div_cancel h2]
  have e' : (z - x) * (1 / (x - z) + 1 / z) = (z - x) / z - 1 := by
    rw [mul_add, e, mul_one_div]
    ring
  rw [← e']
  ring

/-- The residue at the origin of `g(z) (1/(x - z) + 1/z) / S(z)` is `g(0) / S(0)`. -/
private lemma IsSineTypeSeq.tendsto_sub_mul_origin (h : IsSineTypeSeq S l) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {x : ℝ} (hx0 : x ≠ 0) :
    Tendsto (fun z ↦ (z - 0) * (g z * (1 / (x - z) + 1 / z) / S z)) (𝓝[≠] (0 : ℂ))
      (𝓝 (g 0 / S 0)) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hcont : ∀ F : ℂ → ℂ, Differentiable ℂ F → Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
    fun F hF ↦ (hF 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z : ℂ ↦ g z * (z / (x - z) + 1) / S z) (𝓝[≠] (0 : ℂ))
      (𝓝 (g 0 * (0 / (x - 0) + 1) / S 0)) :=
    ((hcont g hg).mul ((hid.div (tendsto_const_nhds.sub hid)
      (by simpa using hxC)).add_const _)).div
      (hcont S h.isSineType.differentiable) h.apply_zero_ne
  have e0 : g 0 / S 0 = g 0 * (0 / (x - 0) + 1) / S 0 := by
    rw [zero_div, zero_add, mul_one]
  rw [e0]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  have e' : z * (1 / (x - z) + 1 / z) = z / (x - z) + 1 := by
    rw [mul_add, mul_one_div, mul_one_div_cancel hz']
  rw [← e', sub_zero]
  ring

/-- The residue at the zero `l n` of `g(z) (1/(x - z) + 1/z) / S(z)`. -/
private lemma IsSineTypeSeq.tendsto_sub_mul_zero (h : IsSineTypeSeq S l) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {x : ℝ} (hx : ∀ n, x ≠ l n) (n : ℤ) :
    Tendsto (fun z ↦ (z - l n) * (g z * (1 / (x - z) + 1 / z) / S z)) (𝓝[≠] (l n : ℂ))
      (𝓝 (g (l n) / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ)))) := by
  have hnx : (x : ℂ) - l n ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hx n)
  have hn0 : (l n : ℂ) ≠ 0 := by exact_mod_cast h.ne_zero n
  have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (l n : ℂ)) (𝓝 (l n)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hslope := (hasDerivAt_iff_tendsto_slope.1
    (h.isSineType.differentiable (l n)).hasDerivAt).inv₀ (h.isSineType.simple _ (h.apply_zero n))
  have h1 : Tendsto (fun z : ℂ ↦ g z * (1 / (x - z) + 1 / z)) (𝓝[≠] (l n : ℂ))
      (𝓝 (g (l n) * (1 / (x - l n) + 1 / (l n : ℂ)))) :=
    ((hg (l n)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((tendsto_const_nhds.div (tendsto_const_nhds.sub hid) hnx).add
        (tendsto_const_nhds.div hid hn0))
  have e0 : g (l n) / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ)) =
      (deriv S (l n))⁻¹ * (g (l n) * (1 / (x - l n) + 1 / (l n : ℂ))) := by ring
  rw [e0]
  refine (hslope.mul h1).congr fun z ↦ ?_
  rw [slope_def_field, h.apply_zero, sub_zero, inv_div]
  ring

/-- A sum over the image of `e` together with possibly the points `x` and `0`, which are not in
the image. -/
private lemma sum_image_union_ite (Z : Finset ℤ) {e : ℤ → ℂ} (he : Function.Injective e) {x : ℂ}
    (hne : ∀ n, e n ≠ x ∧ e n ≠ 0) (hx0 : x ≠ 0) (r : ℂ → ℂ) {p q : Prop} [Decidable p]
    [Decidable q] :
    ∑ z ∈ Z.image e ∪ (if p then {x} else ∅) ∪ (if q then {0} else ∅), r z =
      (∑ n ∈ Z, r (e n)) + (if p then r x else 0) + if q then r 0 else 0 := by
  have h1 : x ∉ Z.image e := fun h ↦ by
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 h
    exact (hne n).1 hn
  have h2 : (0 : ℂ) ∉ Z.image e := fun h ↦ by
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 h
    exact (hne n).2 hn
  have hs : ∑ z ∈ Z.image e, r z = ∑ n ∈ Z, r (e n) := Finset.sum_image fun _ _ _ _ h ↦ he h
  have h3 : (0 : ℂ) ∉ insert x (Z.image e) := by simpa [Finset.mem_insert, hx0.symm] using h2
  split_ifs <;>
    simp only [Finset.union_empty, Finset.union_singleton, Finset.sum_insert h1,
      Finset.sum_insert h2, Finset.sum_insert h3, hs] <;> ring

/-- **The residue theorem** between the lines `Re z = c` and `Re z = c'`, for
`g(z) (1/(x - z) + 1/z) / S(z)`: the poles are the zeros of `S` between the lines (indexed by `Z`)
and possibly `x` and `0`. -/
theorem IsSineTypeSeq.integral_line_sub_eq_sum_residues (h : IsSineTypeSeq S l) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {x : ℝ} (hx : ∀ n, x ≠ l n) (hx0 : x ≠ 0) {c c' : ℝ}
    (hcc : c < c') (h0 : c ≠ 0) (h0' : c' ≠ 0) (hxc : x ≠ c) (hxc' : x ≠ c') (Z : Finset ℤ)
    (hZ : ∀ n, n ∈ Z ↔ c < l n ∧ l n < c') (hlc : ∀ n, l n ≠ c ∧ l n ≠ c') {D : ℝ}
    (hdecay : ∀ z : ℂ, c ≤ z.re → z.re ≤ c' → 1 ≤ |z.im| →
      ‖g z * (1 / (x - z) + 1 / z) / S z‖ ≤ D / z.im ^ 2) :
    1 / (2 * Real.pi) *
        ((∫ t : ℝ, g (c' + t * Complex.I) *
            (1 / (x - (c' + t * Complex.I)) + 1 / (c' + t * Complex.I)) / S (c' + t * Complex.I)) -
          ∫ t : ℝ, g (c + t * Complex.I) *
            (1 / (x - (c + t * Complex.I)) + 1 / (c + t * Complex.I)) / S (c + t * Complex.I)) =
      (∑ n ∈ Z, g (l n) / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ)))
        - (if c < x ∧ x < c' then g x / S x else 0)
        + (if c < 0 ∧ 0 < c' then g 0 / S 0 else 0) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hdiff := h.isSineType.differentiable
  have hZne : ∀ n : ℤ, (l n : ℂ) ≠ x ∧ (l n : ℂ) ≠ 0 := fun n ↦
    ⟨by exact_mod_cast (hx n).symm, by exact_mod_cast h.ne_zero n⟩
  set G : ℂ → ℂ := fun z ↦ g z * (1 / (x - z) + 1 / z) / S z
  set Zc : Finset ℂ := Z.image fun n ↦ (l n : ℂ) with hZc
  set Px : Finset ℂ := if c < x ∧ x < c' then {(x : ℂ)} else ∅ with hPx
  set P0 : Finset ℂ := if c < 0 ∧ 0 < c' then {0} else ∅ with hP0
  set P : Finset ℂ := Zc ∪ Px ∪ P0 with hP
  set r : ℂ → ℂ := fun p ↦ if p = x then -(g x / S x) else if p = 0 then g 0 / S 0
    else g p / deriv S p * (1 / (x - p) + 1 / p) with hr
  have hrZ : ∀ n : ℤ, r (l n) = g (l n) / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ)) :=
    fun n ↦ by simp only [hr, ite_eq_right (hZne n).1, ite_eq_right (hZne n).2]
  have hrx : r x = -(g x / S x) := by simp [hr]
  have hr0 : r 0 = g 0 / S 0 := by simp only [hr, ite_eq_right hxC.symm, ite_true]
  have hmem : ∀ p ∈ P, (∃ n ∈ Z, (l n : ℂ) = p) ∨ (p = x ∧ c < x ∧ x < c') ∨
      (p = 0 ∧ c < 0 ∧ 0 < c') := by
    intro p hp
    rw [hP, Finset.mem_union, Finset.mem_union] at hp
    rcases hp with (hp | hp) | hp
    · exact .inl (Finset.mem_image.1 hp)
    · rw [hPx] at hp
      split_ifs at hp with hh
      · exact .inr (.inl ⟨Finset.mem_singleton.1 hp, hh⟩)
      · simp at hp
    · rw [hP0] at hp
      split_ifs at hp with hh
      · exact .inr (.inr ⟨Finset.mem_singleton.1 hp, hh⟩)
      · simp at hp
  have hPre : ∀ p ∈ P, c < p.re ∧ p.re < c' := by
    intro p hp
    rcases hmem p hp with ⟨n, hn, rfl⟩ | ⟨rfl, hh⟩ | ⟨rfl, hh⟩
    · simpa using (hZ n).1 hn
    · simpa using hh
    · simpa using hh
  have hGd : ∀ z : ℂ, c ≤ z.re → z.re ≤ c' → z ∉ P → DifferentiableAt ℂ G z := by
    intro z h1 h2 hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Complex.zero_re] at h1 h2
      refine hz (Finset.mem_union_right _ ?_)
      rw [hP0, ite_eq_left ⟨lt_of_le_of_ne h1 h0, lt_of_le_of_ne h2 h0'.symm⟩]
      exact Finset.mem_singleton_self _
    have hzx : z ≠ x := by
      rintro rfl
      rw [Complex.ofReal_re] at h1 h2
      refine hz (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      rw [hPx, ite_eq_left ⟨lt_of_le_of_ne h1 hxc.symm, lt_of_le_of_ne h2 hxc'⟩]
      exact Finset.mem_singleton_self _
    have hSz : S z ≠ 0 := by
      intro h3
      obtain ⟨n, rfl⟩ := (h.eq_zero_iff _).1 h3
      rw [Complex.ofReal_re] at h1 h2
      have hn : n ∈ Z := (hZ n).2
        ⟨lt_of_le_of_ne h1 (hlc n).1.symm, lt_of_le_of_ne h2 (hlc n).2⟩
      exact hz (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨n, hn, rfl⟩)))
    have hxz : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzx)
    change DifferentiableAt ℂ (fun w : ℂ ↦ g w * (1 / (x - w) + 1 / w) / S w) z
    refine DifferentiableAt.div ((hg z).mul ?_) (hdiff z) hSz
    fun_prop (disch := assumption)
  have hres : ∀ p ∈ P, Tendsto (fun z ↦ (z - p) * G z) (𝓝[≠] p) (𝓝 (r p)) := by
    intro p hp
    rcases hmem p hp with ⟨n, -, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [hrZ]
      exact h.tendsto_sub_mul_zero hg hx n
    · rw [hrx]
      exact h.tendsto_sub_mul_point hg hx hx0
    · rw [hr0]
      exact h.tendsto_sub_mul_origin hg hx0
  have hsum : ∑ p ∈ P, r p =
      (∑ n ∈ Z, g (l n) / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ)))
        - (if c < x ∧ x < c' then g x / S x else 0)
        + (if c < 0 ∧ 0 < c' then g 0 / S 0 else 0) := by
    rw [hP, hZc, hPx, hP0, sum_image_union_ite Z
      (fun a b e ↦ h.strictMono.injective (Complex.ofReal_injective e)) hZne hxC r,
      Finset.sum_congr rfl fun n _ ↦ hrZ n, hrx, hr0]
    split_ifs <;> ring
  have hmain := integral_verticalLine_sub_integral_verticalLine_of_tendsto hcc P hPre r hGd
    hres (T := 1) (C := D) hdecay
  rw [← hsum]
  change 1 / (2 * (Real.pi : ℂ)) *
    ((∫ t : ℝ, G (c' + t * Complex.I)) - ∫ t : ℝ, G (c + t * Complex.I)) = _
  rw [hmain]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- The residues between two lines `γ_{n-1}`, `γ_n`, for a real point `x`: this is the identity
behind (30)–(34). Between the lines there are the zero `l n`, and possibly `x` and `0`. -/
theorem IsSineTypeSeq.lineKernel_sub_lineKernel (h : IsSineTypeSeq S l) {n : ℤ} {c c' : ℝ}
    (hc : l (n - 1) < c) (hcn : c < l n) (hc' : l n < c') (hcn' : c' < l (n + 1)) {x : ℝ}
    (hx : ∀ k, x ≠ l k) (hxc : x ≠ c) (hxc' : x ≠ c') (h0 : c ≠ 0) (h0' : c' ≠ 0) :
    lineKernel S c x - lineKernel S c' x =
      1 / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ))
        - (if c < x ∧ x < c' then 1 / S x else 0) + (if c < 0 ∧ 0 < c' then 1 / S 0 else 0) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h1 : ∀ c : ℝ, lineKernel S c ((0 : ℝ) : ℂ) = 0 := fun c ↦ by simp [lineKernel]
    rw [h1, h1]
    simp
  have hZ : ∀ k, k ∈ ({n} : Finset ℤ) ↔ c < l k ∧ l k < c' := by
    intro k
    rw [Finset.mem_singleton]
    refine ⟨fun e ↦ e ▸ ⟨hcn, hc'⟩, fun hk ↦ ?_⟩
    have h1 := h.strictMono.lt_iff_lt.1 (hc.trans hk.1)
    have h2 := h.strictMono.lt_iff_lt.1 (hk.2.trans hcn')
    omega
  have hlc : ∀ k, l k ≠ c ∧ l k ≠ c' := by
    intro k
    rcases lt_trichotomy k n with hk | rfl | hk
    · have := h.strictMono.monotone (show k ≤ n - 1 by omega)
      exact ⟨by linarith, by linarith⟩
    · exact ⟨hcn.ne', hc'.ne⟩
    · have := h.strictMono.monotone (show n + 1 ≤ k by omega)
      exact ⟨by linarith, by linarith⟩
  obtain ⟨k₁, hk₁, hb₁⟩ := h.isSineType.exists_le_norm (κ := 1) one_pos
  have hdecay : ∀ z : ℂ, c ≤ z.re → z.re ≤ c' → 1 ≤ |z.im| →
      ‖(1 : ℂ) * (1 / (x - z) + 1 / z) / S z‖ ≤ |x| / k₁ / z.im ^ 2 := by
    intro z _ _ hz
    have him : z.im ≠ 0 := abs_pos.1 (one_pos.trans_le hz)
    have hz0 : z ≠ 0 := fun e ↦ him (by simp [e])
    have hxz : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 fun e ↦ him (by simp [← e])
    have hSz : k₁ ≤ ‖S z‖ := by
      refine le_trans (le_mul_of_one_le_right hk₁.le (Real.one_le_exp (by positivity)))
        (hb₁ z fun w hw ↦ ?_)
      obtain ⟨m, rfl⟩ := (h.eq_zero_iff _).1 hw
      refine hz.trans (le_trans ?_ (Complex.abs_im_le_norm _))
      simp
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h2 : |z.im| ≤ ‖(x : ℂ) - z‖ := le_trans (by simp) (Complex.abs_im_le_norm (x - z))
    have h3 : z.im ^ 2 ≤ ‖(x : ℂ) - z‖ * ‖z‖ := by
      rw [← sq_abs, sq]
      exact mul_le_mul h2 h1 (abs_nonneg _) (norm_nonneg _)
    rw [one_mul, div_add_div _ _ hxz hz0, one_mul, mul_one, add_sub_cancel, norm_div, norm_div,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, div_div, div_div]
    refine div_le_div_of_nonneg_left (abs_nonneg _)
      (mul_pos hk₁ (sq_pos_of_ne_zero him)) ?_
    rw [mul_comm k₁]
    exact mul_le_mul h3 hSz hk₁.le (by positivity)
  have hmain := h.integral_line_sub_eq_sum_residues (g := fun _ ↦ 1) (differentiable_const _) hx
    hx0 (hcn.trans hc') h0 h0' hxc hxc' {n} hZ hlc hdecay
  have hlk : ∀ a : ℝ, lineKernel S a x = -(1 / (2 * Real.pi) *
      ∫ t : ℝ, (1 : ℂ) * (1 / (x - (a + t * Complex.I)) + 1 / (a + t * Complex.I)) /
        S (a + t * Complex.I)) := by
    intro a
    rw [lineKernel, ← mul_neg, ← integral_neg]
    congr 2
    ext t
    rw [← neg_sub (x : ℂ), one_div_neg_eq_neg_one_div]
    ring
  rw [Finset.sum_singleton] at hmain
  rw [hlk, hlk, neg_sub_neg, ← mul_sub, hmain]

/-- The properties of the functions `Ψ_n` of (24) for the lines `Re z = l n + s`: (22), (23), the
formula (26) for the derivative, and a bound that is uniform in `n`. -/
structure IsBlockFamily (S : ℂ → ℂ) (l : ℤ → ℝ) (s : ℝ) (Ψ : ℤ → ℂ → ℂ) (C : ℝ) : Prop where
  memLip : ∀ n, MemLip Real.pi (Ψ n)
  zero : ∀ n, Ψ n 0 = 0
  sub_eq : ∀ n k : ℤ, Ψ n (l (k + 1)) - Ψ n (l k) = if k = n then 1 else 0
  deriv_eq : ∀ (n : ℤ) (z : ℂ), z.re ≠ l n + s →
    deriv (Ψ n) z = deriv S z * lineKernel S (l n + s) z + S z / (2 * Real.pi) *
      ∫ t : ℝ, 1 / (((l n + s : ℝ) + t * Complex.I - z) ^ 2 * S ((l n + s : ℝ) + t * Complex.I))
  norm_deriv_le : ∀ (n : ℤ) (z : ℂ), ‖deriv (Ψ n) z‖ ≤
    C * Real.exp (Real.pi * |z.im|) * ((1 + ‖z‖) / ((1 + |l n|) * (1 + |z.re - l n|)))

/-- A point within `κ / 2` of a number with `|x| ≥ κ` is not zero. -/
private lemma ne_zero_of_near {κ x c : ℝ} (hκ : 0 < κ) (h : κ ≤ |x|) (hc : |c - x| ≤ κ / 2) :
    c ≠ 0 ∧ κ / 2 ≤ |c| := by
  have h2 := abs_sub_abs_le_abs_sub x c
  rw [abs_sub_comm] at h2
  have : κ / 2 ≤ |c| := by linarith
  exact ⟨abs_pos.1 ((half_pos hκ).trans_le this), this⟩

/-- The elementary blocks, normalized at `0`, on every line near `l n + s`. -/
private lemma IsSineTypeSeq.exists_blocks (h : IsSineTypeSeq S l) {s κ k : ℝ} (hk : 0 < k)
    (h0 : ∀ n, κ ≤ |l n + s|) (hκ : 0 < κ)
    (hline : ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → ∀ t : ℝ,
      k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) :
    ∃ Ψ : ℤ → ℂ → ℂ, (∀ n, Differentiable ℂ (Ψ n)) ∧ (∀ n, Ψ n 0 = 0) ∧
      ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → ∀ z : ℂ, z.re ≠ c →
        Ψ n z = S z * lineKernel S c z +
          ((if c < z.re then 1 else 0) - if c < 0 then 1 else 0) := by
  have hdiff := h.isSineType.differentiable
  have hS := hdiff.continuous
  have hS0 : S 0 ≠ 0 := h.apply_zero_ne
  have hc0 : ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → c ≠ 0 := fun n c hc ↦
    (ne_zero_of_near hκ (h0 n) hc).1
  have hself : ∀ n : ℤ, |l n + s - (l n + s)| ≤ κ / 2 := fun n ↦ by
    rw [sub_self, abs_zero]; positivity
  -- the elementary blocks
  have hblock : ∀ n : ℤ, ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∀ c : ℝ, l n + s - κ / 2 ≤ c → c ≤ l n + s + κ / 2 → ∀ z : ℂ, z.re ≠ c →
        Φ z = lineCauchy S c z + if c < z.re then 1 else 0 := by
    intro n
    refine exists_block hdiff (by linarith) (A := 1 / k) (b := Real.pi) Real.pi_pos
      fun z h1 h2 ↦ ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hk, mul_comm]
    have := hline n z.re (abs_le.2 ⟨by linarith, by linarith⟩) z.im
    rwa [Complex.re_add_im] at this
  choose Φ hΦd hΦ using hblock
  set K : ℤ → ℂ := fun n ↦ 1 / (2 * Real.pi) *
    ∫ t : ℝ, 1 / ((((l n + s : ℝ) : ℂ) + t * Complex.I) * S ((l n + s : ℝ) + t * Complex.I))
  set Ψ : ℤ → ℂ → ℂ := fun n z ↦ Φ n z - K n * S z - (Φ n 0 - K n * S 0) with hΨdef
  have hΨd : ∀ n, Differentiable ℂ (Ψ n) := fun n ↦
    ((hΦd n).sub (hdiff.const_mul _)).sub_const _
  -- `lineCauchy` and `lineKernel`
  have hsplit : ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → ∀ z : ℂ, z.re ≠ c →
      lineCauchy S c z = S z * lineKernel S c z + S z * (1 / (2 * Real.pi) *
        ∫ t : ℝ, 1 / (((c : ℂ) + t * Complex.I) * S (c + t * Complex.I))) := by
    intro n c hc z hz
    obtain ⟨h1, h2⟩ := integrable_lineKernel hS hk (hline n c hc) (hc0 n c hc) hz
    have e1 : (∫ t : ℝ, 1 / (S (c + t * Complex.I) * ((c : ℂ) + t * Complex.I - z))) =
        ∫ t : ℝ, 1 / (((c : ℂ) + t * Complex.I - z) * S (c + t * Complex.I)) := by
      simp only [mul_comm]
    have e2 : (∫ t : ℝ, (1 / ((c : ℂ) + t * Complex.I - z) - 1 / ((c : ℂ) + t * Complex.I)) /
        S (c + t * Complex.I)) =
        (∫ t : ℝ, 1 / (((c : ℂ) + t * Complex.I - z) * S (c + t * Complex.I))) -
          ∫ t : ℝ, 1 / (((c : ℂ) + t * Complex.I) * S (c + t * Complex.I)) := by
      rw [← integral_sub h1 h2]
      congr 1
      ext t
      rw [sub_div, div_div, div_div]
    rw [lineCauchy, lineKernel, e1, e2]
    ring
  refine ⟨Ψ, hΨd, fun n ↦ by simp only [hΨdef, sub_self], ?_⟩
  -- the value at `0` does not depend on the line
  have hrepr : ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → ∀ z : ℂ, z.re ≠ c →
      Ψ n z = S z * lineKernel S c z + ((if c < z.re then 1 else 0) - if c < 0 then 1 else 0) := by
    intro n c hc z hz
    have hc' := abs_le.1 hc
    have h00 : ∀ a : ℝ, |a - (l n + s)| ≤ κ / 2 → Φ n 0 = S 0 * (1 / (2 * Real.pi) *
        ∫ t : ℝ, 1 / (((a : ℂ) + t * Complex.I) * S (a + t * Complex.I)))
        + if a < 0 then 1 else 0 := by
      intro a ha
      have ha' := abs_le.1 ha
      have hz0 : (0 : ℂ).re ≠ a := by simpa using (hc0 n a ha).symm
      rw [hΦ n a (by linarith) (by linarith) 0 hz0, hsplit n a ha 0 hz0]
      simp [lineKernel]
    have hif : (if l n + s < 0 then (1 : ℂ) else 0) = if c < 0 then 1 else 0 := by
      have : l n + s < 0 ↔ c < 0 := by
        rcases le_abs.1 (h0 n) with h2 | h2
        · constructor <;> intro <;> linarith
        · constructor <;> intro <;> linarith
      simp only [this]
    have hK : S 0 * K n = S 0 * (1 / (2 * Real.pi) *
        ∫ t : ℝ, 1 / (((c : ℂ) + t * Complex.I) * S (c + t * Complex.I))) := by
      have h1 := h00 c hc
      rw [h00 _ (hself n), hif] at h1
      exact add_right_cancel h1
    have hKc := mul_left_cancel₀ hS0 hK
    simp only [hΨdef]
    rw [hΦ n c (by linarith) (by linarith) z hz, hsplit n c hc z hz, h00 c hc, ← hKc]
    ring
  exact hrepr

/-- (23): the increments of the blocks on the zeros of `S`. -/
private lemma IsSineTypeSeq.sub_eq_of_repr (h : IsSineTypeSeq S l) {s κ : ℝ} (hκ : 0 < κ)
    (hs : κ ≤ s) (hs' : ∀ n, l n + s + κ ≤ l (n + 1)) {Ψ : ℤ → ℂ → ℂ}
    (hrepr : ∀ (n : ℤ) (z : ℂ), z.re ≠ l n + s → Ψ n z = S z * lineKernel S (l n + s) z +
      ((if l n + s < z.re then 1 else 0) - if l n + s < 0 then 1 else 0)) (n j : ℤ) :
    Ψ n (l (j + 1)) - Ψ n (l j) = if j = n then 1 else 0 := by
  have hval : ∀ i : ℤ, Ψ n (l i) =
      (if n < i then 1 else 0) - if l n + s < 0 then 1 else 0 := by
    intro i
    have hne : ((l i : ℂ)).re ≠ l n + s := by
      rw [Complex.ofReal_re]
      intro e
      have := le_abs_line_sub h.strictMono hs hs' n i
      rw [e, sub_self, abs_zero] at this
      exact this.not_gt hκ
    rw [hrepr n _ hne, h.apply_zero, zero_mul, zero_add, Complex.ofReal_re]
    have : l n + s < l i ↔ n < i := by
      constructor
      · intro hh
        exact h.strictMono.lt_iff_lt.1 (by linarith)
      · intro hh
        have := h.strictMono.monotone (show n + 1 ≤ i by omega)
        linarith [hs' n]
    simp only [this]
  rw [hval, hval, sub_sub_sub_cancel_right]
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [ite_eq_right (show ¬n < j + 1 by omega), ite_eq_right (show ¬n < j by omega),
      ite_eq_right hj.ne, sub_zero]
  · simp
  · rw [ite_eq_left (show n < j + 1 by omega), ite_eq_left hj, ite_eq_right hj.ne', sub_self]

/-- (26): the derivative of a function which is `S · lineKernel S c` plus a step function. -/
private lemma IsSineTypeSeq.hasDerivAt_of_repr (h : IsSineTypeSeq S l)
    {c k : ℝ} {C : ℂ} (hk : 0 < k)
    (hlow : ∀ t : ℝ, k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖) (hc : c ≠ 0)
    {Ψ : ℂ → ℂ} (hrepr : ∀ z : ℂ, z.re ≠ c →
      Ψ z = S z * lineKernel S c z + ((if c < z.re then 1 else 0) - C))
    {z : ℂ} (hz : z.re ≠ c) :
    HasDerivAt Ψ (deriv S z * lineKernel S c z + S z * (1 / (2 * Real.pi) *
      ∫ t : ℝ, 1 / (((c : ℂ) + t * Complex.I - z) ^ 2 * S (c + t * Complex.I)))) z := by
  have hdiff := h.isSineType.differentiable
  have h1 := (hdiff z).hasDerivAt.mul (hasDerivAt_lineKernel hdiff.continuous hk hlow hc hz)
  have h2 := h1.add_const ((if c < z.re then (1 : ℂ) else 0) - C)
  refine h2.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ w : ℂ in 𝓝 z, w.re ≠ c ∧ (c < w.re ↔ c < z.re) := by
    rcases lt_or_gt_of_ne hz with hlt | hlt
    · filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const hlt] with w hw
      exact ⟨hw.ne, iff_of_false hw.not_gt hlt.not_gt⟩
    · filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt hlt] with w hw
      exact ⟨hw.ne', iff_of_true hw hlt⟩
  filter_upwards [hev] with w hw
  rw [hrepr w hw.1]
  simp only [hw.2, Pi.mul_apply]

/-- The bound of `Ψ_n'` uniform in `n`, by Cauchy's inequality on a disc which avoids one of the
lines near `l n + s`. -/
private lemma IsSineTypeSeq.exists_norm_deriv_le_of_repr (h : IsSineTypeSeq S l) {s κ k : ℝ}
    (hκ : 0 < κ) (hs : κ ≤ s) (hk : 0 < k) (h0 : ∀ n, κ ≤ |l n + s|)
    (hline : ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → ∀ t : ℝ,
      k * Real.exp (Real.pi * |t|) ≤ ‖S (c + t * Complex.I)‖)
    {Ψ : ℤ → ℂ → ℂ} (hrepr : ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → ∀ z : ℂ, z.re ≠ c →
      Ψ n z = S z * lineKernel S c z + ((if c < z.re then 1 else 0) - if c < 0 then 1 else 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (z : ℂ), ‖deriv (Ψ n) z‖ ≤
      C * Real.exp (Real.pi * |z.im|) * ((1 + ‖z‖) / ((1 + |l n|) * (1 + |z.re - l n|))) := by
  have hdiff := h.isSineType.differentiable
  have hS := hdiff.continuous
  have hc0 : ∀ (n : ℤ) (c : ℝ), |c - (l n + s)| ≤ κ / 2 → c ≠ 0 := fun n c hc ↦
    (ne_zero_of_near hκ (h0 n) hc).1
  obtain ⟨CS, hCS⟩ := h.isSineType.exists_norm_le
  have hCS0 : 0 ≤ CS := by
    have := (norm_nonneg _).trans (hCS 0)
    simpa using this
  have hs0 : 0 ≤ s := hκ.le.trans hs
  obtain ⟨c₀, hc₀, hA⟩ := exists_mul_one_add_abs_le (κ := κ / 2) (R := s + κ / 2)
    (half_pos hκ) (by positivity)
  obtain ⟨c₁, hc₁, hB⟩ := exists_mul_one_add_abs_le (κ := κ / 4) (R := s + 3 * κ / 4)
    (by positivity) (by positivity)
  set C : ℝ := CS * Real.exp (Real.pi * (κ / 4)) * ((1 + κ / 4) / (Real.pi ^ 2 * k)) / (c₀ * c₁) /
    (κ / 4) with hC
  refine ⟨C, by rw [hC]; positivity, fun n z ↦ ?_⟩
  obtain ⟨c, hc, hzc⟩ : ∃ c : ℝ, |c - (l n + s)| ≤ κ / 2 ∧ κ / 2 ≤ |z.re - c| := by
    obtain ⟨c, hc, hzc⟩ := exists_abs_sub_eq_le_abs_sub z.re (l n + s) (half_pos hκ).le
    exact ⟨c, hc.le, hzc⟩
  have hw : ∀ w ∈ Metric.closedBall z (κ / 4),
      |w.re - z.re| ≤ κ / 4 ∧ |w.im - z.im| ≤ κ / 4 ∧ ‖w‖ ≤ ‖z‖ + κ / 4 := by
    intro w hw
    rw [mem_closedBall_iff_norm] at hw
    refine ⟨?_, ?_, ?_⟩
    · rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hw
    · rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hw
    · linarith [norm_le_norm_add_norm_sub' w z]
  have hwc : ∀ w ∈ Metric.closedBall z (κ / 4), κ / 4 ≤ |w.re - c| := by
    intro w hw'
    have h1 := (hw w hw').1
    have h2 := abs_sub_le z.re w.re c
    rw [abs_sub_comm z.re w.re] at h2
    linarith
  have hne : ∀ w ∈ Metric.closedBall z (κ / 4), w.re ≠ c := by
    intro w hw' e
    have := hwc w hw'
    rw [e, sub_self, abs_zero] at this
    linarith
  set F : ℂ → ℂ := fun w ↦ S w * lineKernel S c w with hF
  have hFd : ∀ w ∈ Metric.closedBall z (κ / 4), DifferentiableAt ℂ F w := fun w hw' ↦
    (hdiff w).mul (hasDerivAt_lineKernel hS hk (hline n c hc) (hc0 n c hc)
      (hne w hw')).differentiableAt
  have hev : deriv (Ψ n) z = deriv F z := by
    have hzm := Metric.mem_closedBall_self (x := z) (ε := κ / 4) (by positivity)
    rw [(h.hasDerivAt_of_repr hk (hline n c hc) (hc0 n c hc) (hrepr n c hc) (hne z hzm)).deriv]
    exact ((hdiff z).hasDerivAt.mul (hasDerivAt_lineKernel hS hk (hline n c hc) (hc0 n c hc)
      (hne z hzm))).deriv.symm
  set M : ℝ := CS * Real.exp (Real.pi * (κ / 4)) * ((1 + κ / 4) / (Real.pi ^ 2 * k)) / (c₀ * c₁)
    * Real.exp (Real.pi * |z.im|) * ((1 + ‖z‖) / ((1 + |l n|) * (1 + |z.re - l n|))) with hM
  have hsph : ∀ w ∈ Metric.sphere z (κ / 4), ‖F w‖ ≤ M := by
    intro w hw'
    have hw'' := Metric.sphere_subset_closedBall hw'
    obtain ⟨hre, him, hnorm⟩ := hw w hw''
    have hAn : c₀ * (1 + |l n|) ≤ |c| := by
      refine hA _ _ (ne_zero_of_near hκ (h0 n) hc).2 ?_
      have h1 := abs_sub_abs_le_abs_sub (l n) c
      have h2 := abs_sub_le (l n) (l n + s) c
      rw [abs_sub_comm (l n + s) c] at h2
      have h3 : |l n - (l n + s)| = s := by
        rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hs0]
      linarith
    have hBn : c₁ * (1 + |z.re - l n|) ≤ |c - w.re| := by
      rw [abs_sub_comm c]
      refine hB _ _ (hwc w hw'') ?_
      have h1 := abs_sub_le z.re w.re (l n)
      have h2 := abs_sub_le w.re c (l n)
      have h3 := abs_sub_le c (l n + s) (l n)
      rw [abs_sub_comm z.re w.re] at h1
      rw [add_sub_cancel_left, abs_of_nonneg hs0] at h3
      linarith
    have hKb := norm_lineKernel_le hk (by positivity) (by positivity) (hline n c hc) hAn hBn
    have hSw : ‖S w‖ ≤ CS * Real.exp (Real.pi * (κ / 4)) * Real.exp (Real.pi * |z.im|) := by
      refine (hCS w).trans ?_
      rw [mul_assoc, ← Real.exp_add, ← mul_add]
      gcongr
      have := abs_sub_abs_le_abs_sub w.im z.im
      linarith
    have hwn : ‖w‖ ≤ (1 + κ / 4) * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
    rw [hF, norm_mul]
    refine (mul_le_mul hSw (hKb.trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hwn (by positivity)) (by positivity))) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [hM]
    field_simp
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := κ / 4)
    (f := F) (C := M) (by positivity)
    (DifferentiableOn.diffContOnCl (by
      rw [closure_ball _ (by positivity : κ / 4 ≠ 0)]
      exact fun w hw' ↦ (hFd w hw').differentiableWithinAt)) hsph
  rw [hev]
  refine hcauchy.trans_eq ?_
  rw [hM, hC]
  ring

/-- A function with the bound of `Ψ_n'` belongs to `B¹_π`. -/
private lemma memLip_of_norm_deriv_le_weight {f : ℂ → ℂ} {C a : ℝ} (hC : 0 ≤ C)
    (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, ‖deriv f z‖ ≤
      C * Real.exp (Real.pi * |z.im|) * ((1 + ‖z‖) / ((1 + |a|) * (1 + |z.re - a|)))) :
    MemLip Real.pi f := by
  have htype : IsExpTypeLE Real.pi f := by
    refine isExpTypeLE_of_norm_deriv_le (C := C) Real.pi_pos.le hf fun z ↦ (hb z).trans ?_
    refine mul_le_mul_of_nonneg_left (div_le_self (by positivity) ?_) (by positivity)
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_right (abs_nonneg _))
  refine memLip_of_isExpTypeLE (M := C) hf htype fun x ↦ (hb x).trans ?_
  rw [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one, Complex.norm_real,
    Real.norm_eq_abs, Complex.ofReal_re]
  refine mul_le_of_le_one_right hC ((div_le_one (by positivity)).2 ?_)
  have h1 := abs_sub_abs_le_abs_sub x a
  nlinarith [abs_nonneg a, abs_nonneg (x - a)]

/-- **The functions `Ψ_n`** of (24) exist, if the lines stay away from `Λ` and from `0`. -/
theorem IsSineTypeSeq.exists_isBlockFamily (h : IsSineTypeSeq S l) {s κ : ℝ} (hκ : 0 < κ)
    (hs : κ ≤ s) (hs' : ∀ n, l n + s + κ ≤ l (n + 1)) (h0 : ∀ n, κ ≤ |l n + s|) :
    ∃ (Ψ : ℤ → ℂ → ℂ) (C : ℝ), IsBlockFamily S l s Ψ C := by
  obtain ⟨k, hk, hline⟩ := h.exists_le_norm_near_line hκ hs hs'
  have hself : ∀ n : ℤ, |l n + s - (l n + s)| ≤ κ / 2 := fun n ↦ by
    rw [sub_self, abs_zero]; positivity
  obtain ⟨Ψ, hΨd, hzero, hrepr⟩ := h.exists_blocks hk h0 hκ hline
  have hsub := h.sub_eq_of_repr hκ hs hs' fun n ↦ hrepr n _ (hself n)
  have hderiv_eq : ∀ (n : ℤ) (z : ℂ), z.re ≠ l n + s →
      deriv (Ψ n) z = deriv S z * lineKernel S (l n + s) z + S z / (2 * Real.pi) *
        ∫ t : ℝ, 1 / (((l n + s : ℝ) + t * Complex.I - z) ^ 2 *
          S ((l n + s : ℝ) + t * Complex.I)) := by
    intro n z hz
    rw [(h.hasDerivAt_of_repr hk (hline n _ (hself n)) (ne_zero_of_near hκ (h0 n) (hself n)).1
      (hrepr n _ (hself n)) hz).deriv]
    ring
  obtain ⟨C, hC, hbound⟩ := h.exists_norm_deriv_le_of_repr hκ hs hk h0 hline hrepr
  exact ⟨Ψ, C, fun n ↦ memLip_of_norm_deriv_le_weight hC (hΨd n) (hbound n), hzero, hsub,
    hderiv_eq, hbound⟩

/-- A separated sequence in increasing order has gaps bounded below. -/
private lemma exists_le_gap_of_isSeparated (hl : StrictMono l) (hsep : IsSeparated (range l)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ l (n + 1) - l n := by
  obtain ⟨δ, hδ, hs⟩ := hsep
  refine ⟨δ, hδ, fun n ↦ ?_⟩
  have h1 : l n < l (n + 1) := hl (by omega)
  have h2 := hs _ (mem_range_self (n + 1)) _ (mem_range_self n) h1.ne'
  rwa [abs_of_pos (sub_pos.2 h1)] at h2

/-- The weights of Claim 12. -/
private lemma exists_tsum_weight_le {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n) :
    ∃ K : ℝ, ∀ x : ℝ, Summable (fun n ↦ 1 / ((1 + |l n|) * (1 + |x - l n|))) ∧
      ∑' n, 1 / ((1 + |l n|) * (1 + |x - l n|)) ≤ K := by
  obtain ⟨K, hK⟩ := exists_tsum_inv_sq_le hδ hgap
  refine ⟨K, fun x ↦ ?_⟩
  have h0 : (fun n ↦ 1 / (1 + |l n|) ^ 2) = fun n ↦ 1 / (1 + |0 - l n|) ^ 2 := by
    simp
  have hs0 : Summable fun n ↦ 1 / (1 + |l n|) ^ 2 := h0 ▸ (hK 0).1
  have hle0 : ∑' n, 1 / (1 + |l n|) ^ 2 ≤ K := h0 ▸ (hK 0).2
  have key : ∀ n, 1 / ((1 + |l n|) * (1 + |x - l n|)) ≤
      (1 / (1 + |l n|) ^ 2 + 1 / (1 + |x - l n|) ^ 2) / 2 := by
    intro n
    have := two_mul_le_add_sq (1 / (1 + |l n|)) (1 / (1 + |x - l n|))
    rw [div_pow, div_pow, one_pow, mul_assoc, div_mul_div_comm, one_mul] at this
    linarith
  have hsum := (hs0.add (hK x).1).div_const 2
  have hs := Summable.of_nonneg_of_le (fun n ↦ by positivity) key hsum
  refine ⟨hs, (hs.tsum_le_tsum key hsum).trans ?_⟩
  rw [tsum_div_const, hs0.tsum_add (hK x).1]
  linarith [(hK x).2]

/-- On each disc the terms `b n Ψ n` are bounded by a summable sequence. -/
private lemma IsBlockFamily.exists_summable_bound {s C : ℝ} {Ψ : ℤ → ℂ → ℂ}
    (hΨ : IsBlockFamily S l s Ψ C) {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ n, δ ≤ l (n + 1) - l n)
    {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M) (hC : 0 ≤ C) {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ n z, ‖z‖ ≤ R → ‖b n * Ψ n z‖ ≤ u n := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hd : ∀ n, Differentiable ℂ (Ψ n) := fun n ↦ (hΨ.memLip n).1
  set A : ℝ := M * C * Real.exp (Real.pi * R) * (1 + R) * (1 + R) * R with hA
  have h0 : Summable fun n ↦ 1 / (1 + |l n|) ^ 2 := by
    obtain ⟨K', hK'⟩ := exists_tsum_inv_sq_le hδ hgap
    simpa using (hK' 0).1
  refine ⟨fun n ↦ A * (1 / (1 + |l n|) ^ 2), h0.mul_left A, fun n z hz ↦ ?_⟩
  have hbd : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (fun w ↦ b n * Ψ n w) w‖ ≤
      M * C * Real.exp (Real.pi * R) * (1 + R) * (1 + R) * (1 / (1 + |l n|) ^ 2) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [deriv_const_mul _ (hd n w)]
    rw [norm_mul]
    refine (mul_le_mul (hb n) (hΨ.norm_deriv_le n w) (norm_nonneg _) hM).trans ?_
    rw [show ∀ E p q : ℝ, M * (C * E * (p / q)) = M * C * E * p * (1 / q) from
      fun _ _ _ ↦ by ring]
    have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hw
    have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hw
    have hw1 : 1 / ((1 + |l n|) * (1 + |w.re - l n|)) ≤ (1 + R) * (1 / (1 + |l n|) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq]
      have h1 : 1 + |l n| ≤ (1 + R) * (1 + |w.re - l n|) := by
        have := abs_sub_abs_le_abs_sub (l n) w.re
        rw [abs_sub_comm] at this
        nlinarith [abs_nonneg (w.re - l n)]
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + |l n| by positivity)]
    refine (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left him
        Real.pi_pos.le)) (mul_nonneg hM hC)) (by linarith : 1 + ‖w‖ ≤ 1 + R) (by positivity)
      (by positivity)) hw1 (by positivity) (by positivity)).trans_eq ?_
    ring
  have h := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ ((hd n).const_mul (b n)) w) hbd (x := 0) (y := z)
    (Metric.mem_closedBall_self hR) (mem_closedBall_zero_iff.2 hz)
  rw [hΨ.zero, mul_zero, sub_zero, sub_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_)
  rw [hA]
  ring

/-- The derivative of a locally uniform sum `∑ b n Ψ n` of entire functions is computed term by
term. -/
theorem hasSum_deriv_of_tendstoLocallyUniformly {Ψ : ℤ → ℂ → ℂ} {f : ℂ → ℂ}
    (hd : ∀ n, Differentiable ℂ (Ψ n))
    (hunif : TendstoLocallyUniformly (fun (T : Finset ℤ) z ↦ ∑ n ∈ T, b n * Ψ n z) f atTop)
    (z : ℂ) : HasSum (fun n ↦ b n * deriv (Ψ n) z) (deriv f z) := by
  have h := ((tendstoLocallyUniformlyOn_univ.2 hunif).deriv
    (.of_forall fun T ↦ (Differentiable.fun_sum fun n _ ↦ (hd n).const_mul _).differentiableOn)
    isOpen_univ).tendsto_at (mem_univ z)
  refine h.congr fun T ↦ ?_
  rw [Function.comp_apply, deriv_fun_sum fun n _ ↦ ((hd n).const_mul _) z]
  exact Finset.sum_congr rfl fun n _ ↦ deriv_const_mul _ (hd n z)

/-- **Claim 12.** For bounded `b` the series `∑ b_n Ψ_n` converges uniformly on compact sets to an
entire function of exponential type `π`. -/
theorem IsBlockFamily.exists_tendstoLocallyUniformly {s C : ℝ} {Ψ : ℤ → ℂ → ℂ}
    (hΨ : IsBlockFamily S l s Ψ C) (hl : StrictMono l) (hsep : IsSeparated (range l)) {M : ℝ}
    (hb : ∀ n, ‖b n‖ ≤ M) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ IsExpTypeLE Real.pi f ∧
      (∃ C' : ℝ, ∀ x : ℝ, ‖deriv f x‖ ≤ C' * (1 + |x|)) ∧
      (∀ k : ℤ, f (l (k + 1)) - f (l k) = b k) ∧
      TendstoLocallyUniformly (fun (T : Finset ℤ) z ↦ ∑ n ∈ T, b n * Ψ n z) f atTop := by
  obtain ⟨δ, hδ, hgap⟩ := exists_le_gap_of_isSeparated hl hsep
  obtain ⟨K, hK⟩ := exists_tsum_weight_le hδ hgap
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hΨ.norm_deriv_le 0 0)
    simp only [Complex.zero_im, abs_zero, mul_zero, Real.exp_zero, mul_one, norm_zero,
      add_zero, Complex.zero_re, zero_sub, abs_neg] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hd : ∀ n, Differentiable ℂ (Ψ n) := fun n ↦ (hΨ.memLip n).1
  have hder : ∀ n z, ‖b n * deriv (Ψ n) z‖ ≤
      M * C * Real.exp (Real.pi * |z.im|) * (1 + ‖z‖) *
        (1 / ((1 + |l n|) * (1 + |z.re - l n|))) := by
    intro n z
    rw [norm_mul]
    refine (mul_le_mul (hb n) (hΨ.norm_deriv_le n z) (norm_nonneg _) hM).trans_eq ?_
    ring
  set f : ℂ → ℂ := fun z ↦ ∑' n, b n * Ψ n z with hf
  have hsummable : ∀ z, Summable fun n ↦ b n * Ψ n z := fun z ↦ by
    obtain ⟨u, hu, hle⟩ := hΨ.exists_summable_bound hδ hgap hb hC (norm_nonneg z)
    exact .of_norm_bounded hu fun n ↦ hle n z le_rfl
  have hunif : TendstoLocallyUniformly
      (fun (T : Finset ℤ) z ↦ ∑ n ∈ T, b n * Ψ n z) f atTop := by
    rw [← tendstoLocallyUniformlyOn_univ,
      tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro Q _ hQ
    obtain ⟨R, hR, hQR⟩ := hQ.isBounded.subset_closedBall_lt 0 0
    obtain ⟨u, hu, hle⟩ := hΨ.exists_summable_bound hδ hgap hb hC hR.le
    exact tendstoUniformlyOn_tsum hu fun n z hz ↦ hle n z (mem_closedBall_zero_iff.1 (hQR hz))
  have hfd : Differentiable ℂ f := by
    rw [← differentiableOn_univ]
    exact (tendstoLocallyUniformlyOn_univ.2 hunif).differentiableOn
      (.of_forall fun T ↦ (Differentiable.fun_sum fun n _ ↦ (hd n).const_mul _).differentiableOn)
      isOpen_univ
  have hfderiv := hasSum_deriv_of_tendstoLocallyUniformly (b := b) hd hunif
  have hfbound : ∀ z, ‖deriv f z‖ ≤
      M * C * Real.exp (Real.pi * |z.im|) * (1 + ‖z‖) * K := by
    intro z
    rw [← (hfderiv z).tsum_eq]
    have hs := (hK z.re).1.mul_left (M * C * Real.exp (Real.pi * |z.im|) * (1 + ‖z‖))
    refine (tsum_of_norm_bounded hs.hasSum (hder · z)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hK z.re).2 (by positivity)
  refine ⟨f, hfd, ?_, ⟨M * C * K, fun x ↦ ?_⟩, fun j ↦ ?_, hunif⟩
  · refine isExpTypeLE_of_norm_deriv_le (C := M * C * K) Real.pi_pos.le hfd fun z ↦
      (hfbound z).trans_eq ?_
    ring
  · refine (hfbound x).trans_eq ?_
    rw [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, Complex.norm_real, Real.norm_eq_abs]
    ring
  · simp only [hf]
    rw [← (hsummable _).tsum_sub (hsummable _)]
    refine (tsum_eq_single j fun n hn ↦ ?_).trans ?_
    · rw [← mul_sub, hΨ.sub_eq, ite_eq_right hn.symm, mul_zero]
    · rw [← mul_sub, hΨ.sub_eq, ite_eq_left rfl, mul_one]

end BandLip
