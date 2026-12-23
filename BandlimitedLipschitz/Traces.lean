/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Beurling
public import BandlimitedLipschitz.Spectral
public import BandlimitedLipschitz.Traces.Blocks

/-!
# Traces on the zeros of a sine-type function (Section 5)

Claims 12 and 13 and Theorem 4. See `blueprint/M13_Traces.md`.
-/

open Set Filter Topology AnalysisToolkit MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {S : ℂ → ℂ} {l : ℤ → ℝ} {a b : ℤ → ℂ}

/-! ### Lipschitz data and summation by parts -/

private lemma norm_sub_le_of_seqDivDiffNorm (hl : StrictMono l) (ha : seqDivDiffNorm l a ≠ ∞) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n, ‖a (n + 1) - a n‖ ≤ M * (l (n + 1) - l n)) ∧
      ∀ p q : ℤ, p ≤ q → ‖a q - a p‖ ≤ M * (l q - l p) := by
  have hstep : ∀ n, ‖a (n + 1) - a n‖ ≤ (seqDivDiffNorm l a).toReal * (l (n + 1) - l n) := by
    intro n
    have hpos : 0 < l (n + 1) - l n := sub_pos.2 (hl (by omega))
    have h1 : ‖(a (n + 1) - a n) / ((l (n + 1) : ℂ) - l n)‖ₑ ≤ seqDivDiffNorm l a :=
      le_iSup (fun n ↦ ‖(a (n + 1) - a n) / ((l (n + 1) : ℂ) - l n)‖ₑ) n
    have h2 := ENNReal.toReal_mono ha h1
    rwa [toReal_eNorm, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, div_le_iff₀ hpos] at h2
  refine ⟨_, ENNReal.toReal_nonneg, hstep, fun p q hpq ↦ ?_⟩
  induction q, hpq using Int.leInduction with
  | base => simp
  | succ n _ ih =>
    have := norm_sub_le_norm_sub_add_norm_sub (a (n + 1)) (a n) (a p)
    linarith [hstep n]

/-- Lipschitz data on a sequence with bounded gaps grow at most linearly. -/
private lemma exists_norm_le_of_lip {M G : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ n, ‖a (n + 1) - a n‖ ≤ M * (l (n + 1) - l n))
    (htel : ∀ p q : ℤ, p ≤ q → ‖a q - a p‖ ≤ M * (l q - l p))
    (hG : ∀ n, l (n + 1) - l n ≤ G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ‖a n‖ ≤ A * (1 + |l n|) ∧ ‖a (n + 1)‖ ≤ A * (1 + |l n|) := by
  have hMG : ∀ n, ‖a (n + 1) - a n‖ ≤ M * G := fun n ↦
    (hstep n).trans (mul_le_mul_of_nonneg_left (hG n) hM)
  have hMG0 : 0 ≤ M * G := (norm_nonneg _).trans (hMG 0)
  refine ⟨‖a 0‖ + M * |l 0| + M * G + M, by positivity, fun n ↦ ?_⟩
  have h1 : ‖a n - a 0‖ ≤ M * (|l n| + |l 0|) := by
    rcases le_total 0 n with hn | hn
    · refine (htel 0 n hn).trans (mul_le_mul_of_nonneg_left ?_ hM)
      linarith [le_abs_self (l n), neg_le_abs (l 0)]
    · rw [norm_sub_rev]
      refine (htel n 0 hn).trans (mul_le_mul_of_nonneg_left ?_ hM)
      linarith [le_abs_self (l 0), neg_le_abs (l n)]
  have h2 : ‖a n‖ ≤ ‖a 0‖ + M * (|l n| + |l 0|) := by
    linarith [norm_le_norm_add_norm_sub' (a n) (a 0)]
  have h3 := hMG n
  have h4 := norm_le_norm_add_norm_sub' (a (n + 1)) (a n)
  have h5 : ‖a 0‖ + M * (|l n| + |l 0|) + M * G ≤
      (‖a 0‖ + M * |l 0| + M * G + M) * (1 + |l n|) := by
    have h6 : M * |l n| ≤ (‖a 0‖ + M * |l 0| + M * G + M) * |l n| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := norm_nonneg (a 0)
      have : 0 ≤ M * |l 0| := by positivity
      linarith
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma sum_Icc_sub_mul (u K : ℤ → ℂ) {p q : ℤ} (hpq : p ≤ q) :
    ∑ n ∈ Finset.Icc p q, (u (n + 1) - u n) * K n =
      u (q + 1) * K q - u p * K p + ∑ n ∈ Finset.Icc (p + 1) q, u n * (K (n - 1) - K n) := by
  induction q, hpq using Int.leInduction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    ring
  | succ q hq ih =>
    have e : ∀ m : ℤ, m ≤ q + 1 → Finset.Icc m (q + 1) = insert (q + 1) (Finset.Icc m q) :=
      fun m hm ↦ (Finset.insert_Icc_right_eq_Icc_add_one hm).symm
    have hni : ∀ m : ℤ, q + 1 ∉ Finset.Icc m q := fun m hm ↦ by
      have := (Finset.mem_Icc.1 hm).2
      omega
    rw [e p (by omega), e (p + 1) (by omega), Finset.sum_insert (hni _),
      Finset.sum_insert (hni _), ih, add_sub_cancel_right]
    ring

/-- The summation by parts (31)–(34), for lines `l n + s` that separate the zeros from `x` and from
`0` in the same way as the zeros do. -/
private lemma IsSineTypeSeq.tendsto_of_hasSum_lineKernel (h : IsSineTypeSeq S l) {s : ℝ}
    (hs : 0 < s) (hgap : ∀ n, 2 * s ≤ l (n + 1) - l n) (h0 : ∀ n, 2 * s ≤ |l n|)
    {x : ℝ} (hx : ∀ n, 2 * s ≤ |x - l n|) (ha : seqDivDiffNorm l a ≠ ∞) :
    Summable (fun n ↦ ‖(a (n + 1) - a n) * lineKernel S (l n + s) x‖) ∧
      Tendsto (fun N : ℕ ↦ hilbertSum S l a x N - a (lastBefore l x) / S x) atTop
        (𝓝 ((∑' n, (a (n + 1) - a n) * lineKernel S (l n + s) x)
          + (a (lastBefore l x + 1) - a (lastBefore l x)) / S x
          - a (lastBefore l 0 + 1) / S 0)) := by
  have hδ : 0 < 2 * s := by positivity
  obtain ⟨M, hM, hstep, htel⟩ := norm_sub_le_of_seqDivDiffNorm h.strictMono ha
  obtain ⟨δ, G, hδ', hg⟩ := h.isSineType.exists_gap_le h.strictMono h.eq_zero_iff
  have hxl : ∀ n, x ≠ l n := fun n e ↦ by
    have := hx n
    rw [e, sub_self, abs_zero] at this
    linarith
  -- the lines
  have hxs : ∀ n, |x - l n| - s ≤ |l n + s - x| := by
    intro n
    have h1 := abs_sub_le x (l n + s) (l n)
    rw [add_sub_cancel_left, abs_of_pos hs, abs_sub_comm x (l n + s)] at h1
    linarith
  have h0s : ∀ n, s ≤ |l n + s| := by
    intro n
    have h1 := abs_sub_abs_le_abs_sub (l n) (-s)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hs] at h1
    linarith [h0 n]
  have hline_pos : ∀ y : ℝ, (∀ n, 2 * s ≤ |y - l n|) → ∀ n, l n < y ↔ l n + s < y := by
    intro y hy n
    refine ⟨fun hh ↦ ?_, fun hh ↦ by linarith⟩
    have := hy n
    rw [abs_of_pos (sub_pos.2 hh)] at this
    linarith
  have hlast : ∀ y : ℝ, (∀ n, 2 * s ≤ |y - l n|) → ∀ n, l n + s < y ↔ n ≤ lastBefore l y := by
    intro y hy n
    rw [← hline_pos y hy]
    obtain ⟨h1, h2⟩ := lastBefore_spec hδ hgap y
    refine ⟨fun hh ↦ ?_, fun hh ↦ (h.strictMono.monotone hh).trans_lt h1⟩
    have := h.strictMono.lt_iff_lt.1 (hh.trans_le h2)
    omega
  have h00 : ∀ n, 2 * s ≤ |0 - l n| := fun n ↦ by rw [zero_sub, abs_neg]; exact h0 n
  have hx0ne : ∀ n, x ≠ l n + s := fun n e ↦ by
    have h1 := hxs n
    rw [← e, sub_self, abs_zero] at h1
    linarith [hx n]
  have hln0 : ∀ n, l n + s ≠ 0 := fun n e ↦ by
    have := h0s n
    rw [e, abs_zero] at this
    linarith
  -- the residues
  set term : ℤ → ℂ := fun n ↦ 1 / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ))
    with hterm
  set K : ℤ → ℂ := fun n ↦ lineKernel S (l n + s) x
  set m := lastBefore l x with hm
  set m₀ := lastBefore l 0 with hm₀
  have hdiffK : ∀ n, K (n - 1) - K n =
      term n - (if n = m + 1 then 1 / S x else 0) + if n = m₀ + 1 then 1 / S 0 else 0 := by
    intro n
    have hg1 := hgap (n - 1)
    rw [sub_add_cancel] at hg1
    have := h.lineKernel_sub_lineKernel (n := n) (c := l (n - 1) + s) (c' := l n + s)
      (by linarith) (by linarith) (by linarith) (by linarith [hgap n]) (x := x) hxl
      (hx0ne _) (hx0ne _) (hln0 _) (hln0 _)
    have hiff : ∀ y : ℝ, (∀ k, 2 * s ≤ |y - l k|) → (∀ k, y ≠ l k + s) →
        (l (n - 1) + s < y ∧ y < l n + s ↔ n = lastBefore l y + 1) := by
      intro y hy hne
      have h2 : y < l n + s ↔ ¬ l n + s < y :=
        ⟨fun hh ↦ hh.not_gt, fun hh ↦ lt_of_le_of_ne (not_lt.1 hh) (hne n)⟩
      rw [h2, hlast y hy, hlast y hy]
      omega
    have h0ne : ∀ k, (0 : ℝ) ≠ l k + s := fun k ↦ (hln0 k).symm
    simp only [hiff x hx hx0ne, hiff 0 h00 h0ne, ← hm, ← hm₀] at this
    exact this
  -- the bounds
  obtain ⟨c, hc, hc'⟩ := h.exists_le_norm_deriv
  obtain ⟨k, hk, hlow⟩ := h.exists_le_norm_line hs
  have hline : ∀ (n : ℤ) (t : ℝ),
      k * Real.exp (Real.pi * |t|) ≤ ‖S ((l n + s : ℝ) + t * Complex.I)‖ := by
    intro n t
    refine (le_of_eq (by simp)).trans (hlow ((l n + s : ℝ) + t * Complex.I) fun j ↦ ?_)
    have h3 : (((l n + s : ℝ) : ℂ) + t * Complex.I).re = l n + s := by simp
    rw [h3]
    exact le_abs_line_sub h.strictMono (fun n ↦ by linarith [hgap n]) n j
  obtain ⟨c₀, hc₀, hA⟩ := exists_mul_one_add_abs_le (κ := s) (R := s) hs hs.le
  obtain ⟨c₁, hc₁, hB⟩ := exists_mul_one_add_abs_le (κ := s) (R := |x| + s) hs (by positivity)
  set CK : ℝ := |x| / (Real.pi ^ 2 * k) / (c₀ * c₁) with hCK
  have : 0 ≤ CK := by positivity
  have hK : ∀ n, ‖K n‖ ≤ CK / (1 + |l n|) ^ 2 := by
    intro n
    have hA' : c₀ * (1 + |l n|) ≤ |l n + s| := by
      refine hA _ _ (h0s n) ?_
      have h1 := abs_sub_abs_le_abs_sub (l n) (-s)
      rwa [sub_neg_eq_add, abs_neg, abs_of_pos hs] at h1
    have hB' : c₁ * (1 + |l n|) ≤ |l n + s - (x : ℂ).re| := by
      rw [Complex.ofReal_re]
      refine hB _ _ (by linarith [hxs n, hx n]) ?_
      have h1 := abs_sub_abs_le_abs_sub (l n) x
      rw [abs_sub_comm (l n)] at h1
      linarith [hxs n]
    refine (norm_lineKernel_le hk (by positivity) (by positivity) (hline n) hA' hB').trans_eq ?_
    rw [Complex.norm_real, Real.norm_eq_abs, hCK]
    field_simp
  have hbK : ∀ n, ‖(a (n + 1) - a n) * K n‖ ≤ M * G * CK * (1 / (1 + |l n|) ^ 2) := by
    intro n
    rw [norm_mul]
    refine (mul_le_mul ((hstep n).trans (mul_le_mul_of_nonneg_left (hg n).2 hM)) (hK n)
      (norm_nonneg _) (mul_nonneg hM (by linarith [(hg n).1, (hg n).2]))).trans_eq ?_
    ring
  have hsq : Summable fun n ↦ 1 / (1 + |l n|) ^ 2 := by
    obtain ⟨K', hK'⟩ := exists_tsum_inv_sq_le hδ hgap
    simpa using (hK' 0).1
  have hsumn : Summable fun n ↦ ‖(a (n + 1) - a n) * K n‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hbK (hsq.mul_left _)
  refine ⟨hsumn, ?_⟩
  have hsum : Summable fun n ↦ (a (n + 1) - a n) * K n := hsumn.of_norm
  -- the boundary terms
  obtain ⟨A₀, hA₀0, haB⟩ := exists_norm_le_of_lip hM hstep htel fun n ↦ (hg n).2
  have hlim : ∀ f : ℕ → ℤ, Tendsto (fun N ↦ |l (f N)|) atTop atTop →
      ∀ (C : ℝ) (u : ℕ → ℂ), (∀ N, ‖u N‖ ≤ C / (1 + |l (f N)|)) → Tendsto u atTop (𝓝 0) := by
    intro f hf C u hu
    exact squeeze_zero_norm hu
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hf))
  have htop : Tendsto (fun N : ℕ ↦ |l N|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp
      ((tendsto_atTop_of_gap hδ hgap).comp tendsto_natCast_atTop_atTop)
  have hbot : Tendsto (fun N : ℕ ↦ |l (-N)|) atTop atTop :=
    tendsto_abs_atBot_atTop.comp ((tendsto_atBot_of_gap hδ hgap).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  have hbdK : ∀ (n : ℤ) (v : ℂ), ‖v‖ ≤ A₀ * (1 + |l n|) →
      ‖v * K n‖ ≤ A₀ * CK / (1 + |l n|) := by
    intro n v hv
    rw [norm_mul]
    refine (mul_le_mul hv (hK n) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hT1 : Tendsto (fun N : ℕ ↦ a (N + 1) * K N) atTop (𝓝 0) :=
    hlim (fun N ↦ (N : ℤ)) htop _ _ fun N ↦ hbdK _ _ (haB _).2
  have hT2 : Tendsto (fun N : ℕ ↦ a (-N) * K (-N)) atTop (𝓝 0) :=
    hlim (fun N ↦ -(N : ℤ)) hbot _ _ fun N ↦ hbdK _ _ (haB _).1
  have hT3 : Tendsto (fun N : ℕ ↦ a (-N) * term (-N)) atTop (𝓝 0) := by
    refine hlim (fun N ↦ -(N : ℤ)) hbot (A₀ * (|x| / (c * c₀ * c₁))) _ fun N ↦ ?_
    set n : ℤ := -(N : ℤ)
    have hln : (l n : ℂ) ≠ 0 := by exact_mod_cast h.ne_zero n
    have hxn : (x : ℂ) - l n ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hxl n)
    have e : 1 / ((x : ℂ) - l n) + 1 / (l n : ℂ) = x / (((x : ℂ) - l n) * l n) := by
      rw [div_add_div _ _ hxn hln, one_mul, mul_one, add_sub_cancel]
    have h1 : c₁ * (1 + |l n|) ≤ |x - l n| := by
      refine hB _ _ (by linarith [hx n]) ?_
      rw [abs_sub_comm x]
      linarith [abs_sub_abs_le_abs_sub (l n) x]
    have h2 : c₀ * (1 + |l n|) ≤ |l n| := hA _ _ (by linarith [h0 n]) (by linarith)
    have h3 : ‖term n‖ ≤ |x| / (c * c₀ * c₁) / (1 + |l n|) ^ 2 := by
      simp only [hterm]
      rw [e, norm_mul, norm_div, norm_div, norm_one, norm_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul (one_div_le_one_div_of_le hc (hc' n))
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul h1 h2 (by positivity) (abs_nonneg _))) (by positivity)
        (by positivity)).trans_eq ?_
      field_simp
    rw [norm_mul]
    refine (mul_le_mul (haB n).1 h3 (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  -- assembly
  have hpartial : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-N : ℤ) N, (a (n + 1) - a n) * K n)
      atTop (𝓝 (∑' n, (a (n + 1) - a n) * K n)) :=
    hsum.hasSum.comp Finset.tendsto_Icc_neg
  have key : ∀ᶠ N : ℕ in atTop, hilbertSum S l a x N - a m / S x =
      (∑ n ∈ Finset.Icc (-N : ℤ) N, (a (n + 1) - a n) * K n) + (a (m + 1) - a m) / S x
        - a (m₀ + 1) / S 0 - a (N + 1) * K N + a (-N) * K (-N) + a (-N) * term (-N) := by
    filter_upwards [eventually_ge_atTop (m.natAbs + 1), eventually_ge_atTop (m₀.natAbs + 1)]
      with N h1 h2
    have hH : hilbertSum S l a x N = ∑ n ∈ Finset.Icc (-N : ℤ) N, a n * term n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [hterm]
      ring
    have hsplit : ∑ n ∈ Finset.Icc (-N : ℤ) N, a n * term n =
        a (-N) * term (-N) + ∑ n ∈ Finset.Icc (-N + 1 : ℤ) N, a n * term n := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (show (-N : ℤ) ≤ N by omega),
        Finset.sum_insert (by simp)]
    have hind : ∀ (j : ℤ) (w : ℂ), j.natAbs + 1 ≤ N →
        ∑ n ∈ Finset.Icc (-N + 1 : ℤ) N, a n * (if n = j + 1 then w else 0) = a (j + 1) * w := by
      intro j w hj
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' _ (j + 1), ite_eq_left (Finset.mem_Icc.2 (by omega))]
    have habel := sum_Icc_sub_mul a K (show (-N : ℤ) ≤ N by omega)
    have hinner : ∑ n ∈ Finset.Icc (-N + 1 : ℤ) N, a n * (K (n - 1) - K n) =
        (∑ n ∈ Finset.Icc (-N + 1 : ℤ) N, a n * term n) - a (m + 1) * (1 / S x)
          + a (m₀ + 1) * (1 / S 0) := by
      rw [← hind m (1 / S x) h1, ← hind m₀ (1 / S 0) h2, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hdiffK]
      ring
    rw [habel, hinner, hH, hsplit]
    ring
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have := ((((hpartial.add_const ((a (m + 1) - a m) / S x)).sub_const (a (m₀ + 1) / S 0)).sub
    hT1).add hT2).add hT3
  simpa using this

/-- **The limit (17) exists** for every `a ∈ ℓ^∞_1(Λ)` and `x ∉ Λ`. -/
theorem IsSineTypeSeq.exists_tendsto_regHilbert (h : IsSineTypeSeq S l)
    (ha : seqDivDiffNorm l a ≠ ∞) {x : ℝ} (hx : ∀ n, x ≠ l n) :
    Tendsto (fun N : ℕ ↦ hilbertSum S l a x N - a (lastBefore l x) / S x) atTop
      (𝓝 (regHilbert S l a x)) := by
  obtain ⟨d, hd, hxd⟩ := h.exists_le_abs_sub hx
  obtain ⟨s, hs, hsd, hgap, h0⟩ := h.exists_shift hd
  have h1 := (h.tendsto_of_hasSum_lineKernel hs hgap h0 (x := x)
    (fun n ↦ hsd.trans (hxd n)) ha).2
  rw [regHilbert, h1.limUnder_eq]
  exact h1

/-- **Claim 13** with the "if" part of Theorem 4: if the regularized Hilbert transform of `a` is
bounded on `B`, then `a` is the trace of a function of `B¹_π`. -/
theorem IsSineTypeSeq.exists_memLip_of_bounded (h : IsSineTypeSeq S l) {B : Set ℝ}
    (hB : IsSeparated B) (hBl : ∃ d : ℝ, 0 < d ∧ ∀ β ∈ B, ∀ n : ℤ, d ≤ |β - l n|)
    (hD : 1 < lowerDensity B) (ha : seqDivDiffNorm l a ≠ ∞) {M : ℝ}
    (hM : ∀ β ∈ B, ‖regHilbert S l a β‖ ≤ M) :
    ∃ f : ℂ → ℂ, MemLip Real.pi f ∧ ∀ n, f (l n) = a n := by
  obtain ⟨d, hd, hBd⟩ := hBl
  obtain ⟨s, hs, hsd, hgap, h0⟩ := h.exists_shift hd
  obtain ⟨MA, hMA, hstep, -⟩ := norm_sub_le_of_seqDivDiffNorm h.strictMono ha
  obtain ⟨_, G, _, hg⟩ := h.isSineType.exists_gap_le h.strictMono h.eq_zero_iff
  have hbn : ∀ n, ‖a (n + 1) - a n‖ ≤ MA * G := fun n ↦
    (hstep n).trans (mul_le_mul_of_nonneg_left (hg n).2 hMA)
  have h0s : ∀ n, s ≤ |l n + s| := by
    intro n
    have h1 := abs_sub_abs_le_abs_sub (l n) (-s)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hs] at h1
    linarith [h0 n]
  obtain ⟨Ψ, C, hΨ⟩ := h.exists_isBlockFamily (s := s) (κ := s) hs le_rfl
    (fun n ↦ by linarith [hgap n]) h0s
  have hsep : IsSeparated (range l) := by
    refine ⟨2 * s, by positivity, ?_⟩
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
    have key : ∀ i j : ℤ, i < j → 2 * s ≤ l j - l i := fun i j hij ↦ by
      have := h.strictMono.monotone (show i + 1 ≤ j by omega)
      linarith [hgap i]
    rcases lt_trichotomy n m with hh | rfl | hh
    · rw [abs_sub_comm]
      exact (key n m hh).trans (le_abs_self _)
    · exact absurd rfl hne
    · exact (key m n hh).trans (le_abs_self _)
  obtain ⟨f, hfd, hft, ⟨C₁, hC₁⟩, hfsub, hunif⟩ :=
    hΨ.exists_tendstoLocallyUniformly (b := fun n ↦ a (n + 1) - a n) h.strictMono hsep hbn
  have hfderiv : ∀ z, HasSum (fun n ↦ (a (n + 1) - a n) * deriv (Ψ n) z) (deriv f z) := by
    intro z
    have hd' : ∀ n, Differentiable ℂ (Ψ n) := fun n ↦ (hΨ.memLip n).1
    have h1 := ((tendstoLocallyUniformlyOn_univ.2 hunif).deriv
      (.of_forall fun T ↦ (Differentiable.fun_sum fun n _ ↦ (hd' n).const_mul _).differentiableOn)
      isOpen_univ).tendsto_at (mem_univ z)
    refine h1.congr fun T ↦ ?_
    rw [Function.comp_apply, deriv_fun_sum fun n _ ↦ ((hd' n).const_mul _) z]
    exact Finset.sum_congr rfl fun n _ ↦ deriv_const_mul _ (hd' n z)
  -- `f'` is bounded on `B`
  have hbound : ∃ M' : ℝ, ∀ β ∈ B, ‖deriv f β‖ ≤ M' := by
    obtain ⟨CS, hCS⟩ := h.isSineType.exists_norm_le
    have hCS' : ∀ x : ℝ, ‖S x‖ ≤ CS := fun x ↦ by simpa using hCS x
    have hCS0 : 0 ≤ CS := (norm_nonneg _).trans (hCS' 0)
    have hdS : ∀ x : ℝ, ‖deriv S x‖ ≤ CS * Real.exp Real.pi := by
      intro x
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (x : ℂ)) (R := 1)
        (C := CS * Real.exp Real.pi) one_pos
        h.isSineType.differentiable.diffContOnCl fun w hw ↦ (hCS w).trans ?_).trans_eq
        (div_one _)
      rw [mem_sphere_iff_norm] at hw
      have h1 := Complex.abs_im_le_norm (w - x)
      rw [hw, Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
      gcongr
      exact mul_le_of_le_one_right Real.pi_pos.le h1
    obtain ⟨k, hk, hSβ⟩ := h.isSineType.exists_le_norm hd
    obtain ⟨kl, hkl, hlow⟩ := h.exists_le_norm_line hs
    have hline : ∀ (n : ℤ) (t : ℝ),
        kl * Real.exp (Real.pi * |t|) ≤ ‖S ((l n + s : ℝ) + t * Complex.I)‖ := by
      intro n t
      refine (le_of_eq (by simp)).trans (hlow ((l n + s : ℝ) + t * Complex.I) fun j ↦ ?_)
      have h3 : (((l n + s : ℝ) : ℂ) + t * Complex.I).re = l n + s := by simp
      rw [h3]
      exact le_abs_line_sub h.strictMono (fun n ↦ by linarith [hgap n]) n j
    obtain ⟨K₂, hK₂⟩ := exists_tsum_inv_sq_le (l := l) (show 0 < 2 * s by positivity) hgap
    obtain ⟨c₁, hc₁, hBc⟩ := exists_mul_one_add_abs_le (κ := s) (R := s) hs hs.le
    set CJ : ℝ := CS * (MA * G) / (Real.pi ^ 2 * kl * c₁ ^ 2) with hCJ
    have hG0 : 0 ≤ MA * G := (norm_nonneg _).trans (hbn 0)
    have hCJ0 : 0 ≤ CJ := by positivity
    refine ⟨CS * Real.exp Real.pi * (M + MA * G / k + ‖a (lastBefore l 0 + 1) / S 0‖)
      + CJ * K₂, fun β hβ ↦ ?_⟩
    have hβd : ∀ n, 2 * s ≤ |β - l n| := fun n ↦ hsd.trans (hBd β hβ n)
    obtain ⟨hsumn, hlim⟩ := h.tendsto_of_hasSum_lineKernel hs hgap h0 hβd ha
    set L : ℂ := ∑' n, (a (n + 1) - a n) * lineKernel S (l n + s) β with hL
    have hβs : ∀ n, s ≤ |l n + s - β| := by
      intro n
      have h1 := abs_sub_le β (l n + s) (l n)
      rw [add_sub_cancel_left, abs_of_pos hs, abs_sub_comm β (l n + s)] at h1
      linarith [hβd n]
    have hLb : ‖L‖ ≤ M + MA * G / k + ‖a (lastBefore l 0 + 1) / S 0‖ := by
      have hreg : regHilbert S l a β = L
          + (a (lastBefore l β + 1) - a (lastBefore l β)) / S β
          - a (lastBefore l 0 + 1) / S 0 := hlim.limUnder_eq
      have h1 : ‖(a (lastBefore l β + 1) - a (lastBefore l β)) / S β‖ ≤ MA * G / k := by
        rw [norm_div]
        refine div_le_div₀ hG0 (hbn _) hk (le_trans ?_ (hSβ β fun w hw ↦ ?_))
        · exact le_mul_of_one_le_right hk.le (Real.one_le_exp (by positivity))
        · obtain ⟨n, rfl⟩ := (h.eq_zero_iff _).1 hw
          rw [← Complex.ofReal_sub, Complex.norm_real]
          exact hBd β hβ n
      have h2 : L = regHilbert S l a β
          - (a (lastBefore l β + 1) - a (lastBefore l β)) / S β
          + a (lastBefore l 0 + 1) / S 0 := by
        rw [hreg]; ring
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hM β hβ) h1)) le_rfl)
    -- the two series
    set J : ℤ → ℂ := fun n ↦ S β / (2 * Real.pi) *
      ∫ t : ℝ, 1 / (((l n + s : ℝ) + t * Complex.I - β) ^ 2 * S ((l n + s : ℝ) + t * Complex.I))
      with hJ
    have hJb : ∀ n, ‖(a (n + 1) - a n) * J n‖ ≤ CJ * (1 / (1 + |β - l n|) ^ 2) := by
      intro n
      have hB' : c₁ * (1 + |β - l n|) ≤ |l n + s - β| := by
        refine hBc _ _ (hβs n) ?_
        have h1 := abs_sub_le β (l n + s) (l n)
        rw [add_sub_cancel_left, abs_of_pos hs, abs_sub_comm β (l n + s)] at h1
        linarith
      have hpos : 0 < c₁ * (1 + |β - l n|) := by positivity
      have hint : ‖∫ t : ℝ, 1 / (((l n + s : ℝ) + t * Complex.I - β) ^ 2 *
          S ((l n + s : ℝ) + t * Complex.I))‖ ≤
          1 / (c₁ * (1 + |β - l n|)) ^ 2 / kl * (2 / Real.pi) := by
        simp only [← div_div]
        refine norm_integral_div_line_le hkl (by positivity) (hline n) fun t ↦ ?_
        rw [norm_div, norm_one, norm_pow]
        refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpos.le ?_ 2)
        have := norm_line_sub_ge (l n + s) t β
        rw [Complex.ofReal_re] at this
        exact hB'.trans this
      have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      rw [norm_mul]
      simp only [hJ]
      rw [norm_mul, norm_div, h2pi]
      refine (mul_le_mul (hbn n) (mul_le_mul (div_le_div_of_nonneg_right (hCS' β)
        (by positivity)) hint (norm_nonneg _) (by positivity)) (by positivity) hG0).trans_eq ?_
      rw [hCJ]
      field_simp
    have hJs : Summable fun n ↦ (a (n + 1) - a n) * J n :=
      .of_norm_bounded ((hK₂ β).1.mul_left CJ) hJb
    have hJsum : ‖∑' n, (a (n + 1) - a n) * J n‖ ≤ CJ * K₂ := by
      refine (tsum_of_norm_bounded ((hK₂ β).1.mul_left CJ).hasSum hJb).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hK₂ β).2 hCJ0
    have heq : deriv f β = deriv S β * L + ∑' n, (a (n + 1) - a n) * J n := by
      rw [← (hfderiv β).tsum_eq, hL, ← tsum_mul_left,
        ← (hsumn.of_norm.mul_left _).tsum_add hJs]
      refine tsum_congr fun n ↦ ?_
      have hne : (β : ℂ).re ≠ l n + s := by
        rw [Complex.ofReal_re]
        intro e
        have h1 := hβs n
        rw [e, sub_self, abs_zero] at h1
        linarith
      rw [hΨ.deriv_eq n _ hne]
      simp only [hJ]
      ring
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ hJsum)
    rw [norm_mul]
    refine mul_le_mul (hdS β) (hLb.trans_eq ?_) (norm_nonneg _) (by positivity)
    ring
  obtain ⟨M', hM'⟩ := hbound
  have hpi : Real.pi / Real.pi = 1 := div_self Real.pi_ne_zero
  have hB' := memBernstein_of_bounded_on Real.pi_pos hB
    (by rwa [hpi, ENNReal.ofReal_one]) hfd.deriv (hft.deriv hfd) hC₁ hM'
  have hconst : ∀ n : ℤ, f (l n) - a n = f (l 0) - a 0 := by
    have hstep' : ∀ n : ℤ, f (l (n + 1)) - a (n + 1) = f (l n) - a n := fun n ↦ by
      linear_combination hfsub n
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep', ih]
    | pred i ih =>
      rw [← ih, ← hstep' (-(i : ℤ) - 1), sub_add_cancel]
  refine ⟨fun z ↦ f z - (f (l 0) - a 0), ⟨hfd.sub_const _, ?_⟩, fun n ↦ ?_⟩
  · have : deriv (fun z ↦ f z - (f (l 0) - a 0)) = deriv f := by
      ext z
      rw [deriv_sub_const]
    rwa [this]
  · linear_combination hconst n

/-! ### The Hilbert transform of a function on the zeros -/

/-- The integral over the line `Re z = c` of a function with the bound of the integrand of
`tendsto_hilbertSum`. -/
private lemma norm_integral_line_le {F : ℂ → ℂ} {x c D : ℝ} (hD : 0 ≤ D) (hc : c ≠ 0)
    (hcx : c ≠ x)
    (hF : ∀ t : ℝ, ‖F (c + t * Complex.I)‖ ≤
      D * (1 / (‖(c : ℂ) + t * Complex.I‖ * ‖x - ((c : ℂ) + t * Complex.I)‖)
        + Real.exp (-(Real.pi / 2) * |t|) / ‖x - ((c : ℂ) + t * Complex.I)‖)) :
    ‖∫ t : ℝ, F (c + t * Complex.I)‖ ≤
      D * (Real.pi / |c| / 2 + Real.pi / |c - x| / 2 + 4 / Real.pi / |c - x|) := by
  have hcx' : c - x ≠ 0 := sub_ne_zero.2 hcx
  have hcxpos : 0 < |c - x| := abs_pos.2 hcx'
  have hπ : 0 < Real.pi / 2 := by positivity
  have i1 : Integrable fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹ / 2 :=
    (integrable_inv_sq_add_sq hc).div_const 2
  have i2 : Integrable fun t : ℝ ↦ ((c - x) ^ 2 + t ^ 2)⁻¹ / 2 :=
    (integrable_inv_sq_add_sq hcx').div_const 2
  have i3 : Integrable fun t : ℝ ↦ Real.exp (-(Real.pi / 2) * |t|) / |c - x| :=
    (integrable_exp_neg_mul_abs hπ).div_const _
  have i12 : Integrable fun t : ℝ ↦
      (c ^ 2 + t ^ 2)⁻¹ / 2 + ((c - x) ^ 2 + t ^ 2)⁻¹ / 2 := i1.add i2
  have i123 : Integrable fun t : ℝ ↦
      (c ^ 2 + t ^ 2)⁻¹ / 2 + ((c - x) ^ 2 + t ^ 2)⁻¹ / 2
        + Real.exp (-(Real.pi / 2) * |t|) / |c - x| := i12.add i3
  refine (norm_integral_le_of_norm_le (i123.const_mul D) (.of_forall fun t ↦ ?_)).trans_eq ?_
  · refine (hF t).trans (mul_le_mul_of_nonneg_left ?_ hD)
    set z : ℂ := c + t * Complex.I with hz
    have hzre : z.re = c := by simp [hz]
    have hzim : z.im = t := by simp [hz]
    have n1 : ‖z‖ ^ 2 = c ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]; ring
    have n2 : ‖(x : ℂ) - z‖ ^ 2 = (c - x) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, hzre, hzim]
      ring
    refine add_le_add ?_ (div_le_div_of_nonneg_left (Real.exp_pos _).le hcxpos ?_)
    · rw [← n1, ← n2, one_div, mul_inv, ← inv_pow, ← inv_pow]
      have := two_mul_le_add_sq ‖z‖⁻¹ ‖(x : ℂ) - z‖⁻¹
      linarith
    · rw [norm_sub_rev]
      have := norm_line_sub_ge c t x
      rwa [Complex.ofReal_re] at this
  · rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2, integral_div, integral_div,
      integral_div, integral_inv_sq_add_sq hc, integral_inv_sq_add_sq hcx',
      integral_exp_neg_mul_abs hπ]
    field_simp
    ring

/-- The residue theorem between a line before `l (-N)` and a line after `l N`. -/
private lemma IsSineTypeSeq.hilbertSum_eq_integral_sub (h : IsSineTypeSeq S l) {g G : ℂ → ℂ}
    (hg : Differentiable ℂ g) {x : ℝ} (hx : ∀ n, x ≠ l n) (hx0 : x ≠ 0)
    (hG : G = fun z ↦ g z * (1 / (x - z) + 1 / z) / S z) {D : ℝ}
    (hdecay : ∀ z : ℂ, 1 ≤ |z.im| → ‖G z‖ ≤ D / z.im ^ 2) {c₁ c₂ : ℝ} {N : ℕ}
    (h1 : c₁ < min x 0) (h2 : max x 0 < c₂) (h1l : l (-N - 1) < c₁) (h1r : c₁ < l (-N))
    (h2l : l N < c₂) (h2r : c₂ < l (N + 1)) :
    hilbertSum S l (fun n ↦ g (l n)) x N =
      1 / (2 * Real.pi) * ((∫ t : ℝ, G (c₂ + t * Complex.I)) -
        ∫ t : ℝ, G (c₁ + t * Complex.I)) + g x / S x - g 0 / S 0 := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hSx : S x ≠ 0 := h.apply_ne_zero hx
  have hS0 : S 0 ≠ 0 := h.apply_zero_ne
  have hdiff := h.isSineType.differentiable
  have hcc : c₁ < c₂ := h1.trans_le ((min_le_left _ _).trans ((le_max_left _ _).trans h2.le))
  have hx2 : x < c₂ := (le_max_left _ _).trans_lt h2
  have h02 : 0 < c₂ := (le_max_right _ _).trans_lt h2
  have hx1 : c₁ < x := h1.trans_le (min_le_left _ _)
  have h01 : c₁ < 0 := h1.trans_le (min_le_right _ _)
  set Z : Finset ℂ := (Finset.Icc (-N : ℤ) N).image fun n ↦ (l n : ℂ) with hZ
  set P : Finset ℂ := insert (x : ℂ) (insert 0 Z) with hP
  set r : ℂ → ℂ := fun p ↦ if p = x then -(g x / S x) else if p = 0 then g 0 / S 0
    else g p * (1 / (x - p) + 1 / p) / deriv S p with hr
  have hZmem : ∀ p ∈ Z, ∃ n ∈ Finset.Icc (-N : ℤ) N, (l n : ℂ) = p := fun p hp ↦
    Finset.mem_image.1 hp
  have hZne : ∀ n : ℤ, (l n : ℂ) ≠ x ∧ (l n : ℂ) ≠ 0 := fun n ↦
    ⟨by exact_mod_cast (hx n).symm, by exact_mod_cast h.ne_zero n⟩
  have hPre : ∀ p ∈ P, c₁ < p.re ∧ p.re < c₂ := by
    intro p hp
    rw [hP, Finset.mem_insert, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨by simpa using hx1, by simpa using hx2⟩
    · exact ⟨by simpa using h01, by simpa using h02⟩
    · obtain ⟨n, hn, rfl⟩ := hZmem p hp
      rw [Finset.mem_Icc] at hn
      have h3 := h.strictMono.monotone hn.1
      have h4 := h.strictMono.monotone hn.2
      rw [Complex.ofReal_re]
      exact ⟨by linarith, by linarith⟩
  have hGd : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → z ∉ P → DifferentiableAt ℂ G z := by
    intro z h3 h4 hz
    rw [hP, Finset.mem_insert, Finset.mem_insert, not_or, not_or] at hz
    obtain ⟨hzx, hz0, hzZ⟩ := hz
    have hSz : S z ≠ 0 := by
      intro h5
      obtain ⟨n, rfl⟩ := (h.eq_zero_iff _).1 h5
      rw [Complex.ofReal_re] at h3 h4
      have hn1 : -(N : ℤ) - 1 < n := h.strictMono.lt_iff_lt.1 (h1l.trans_le h3)
      have hn2 : n < (N : ℤ) + 1 := h.strictMono.lt_iff_lt.1 (h4.trans_lt h2r)
      exact hzZ (Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩)
    have hxz : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzx)
    rw [hG]
    change DifferentiableAt ℂ (fun w : ℂ ↦ g w * (1 / (x - w) + 1 / w) / S w) z
    refine DifferentiableAt.div ((hg z).mul ?_) (hdiff z) hSz
    fun_prop (disch := assumption)
  have hres : ∀ p ∈ P, Tendsto (fun z ↦ (z - p) * G z) (𝓝[≠] p) (𝓝 (r p)) := by
    intro p hp
    have hcont : ∀ (F : ℂ → ℂ), Differentiable ℂ F → ∀ q : ℂ,
        Tendsto F (𝓝[≠] q) (𝓝 (F q)) := fun F hF q ↦
      (hF q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hid : ∀ q : ℂ, Tendsto (fun z : ℂ ↦ z) (𝓝[≠] q) (𝓝 q) := fun q ↦
      tendsto_id.mono_left nhdsWithin_le_nhds
    rw [hP, Finset.mem_insert, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · have h3 : Tendsto (fun z : ℂ ↦ g z * ((z - x) / z - 1) / S z) (𝓝[≠] (x : ℂ))
          (𝓝 (g x * (((x : ℂ) - x) / x - 1) / S x)) :=
        ((hcont g hg _).mul ((((hid _).sub_const _).div (hid _) hxC).sub_const _)).div
          (hcont S hdiff _) hSx
      have hrp : r x = g x * (((x : ℂ) - x) / x - 1) / S x := by
        simp only [hr, ite_true, sub_self, zero_div, zero_sub]
        ring
      rw [hrp]
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h4 : z - x ≠ 0 := sub_ne_zero.2 hz
      have e : (z - x) * (1 / (x - z)) = -1 := by
        rw [← neg_sub z (x : ℂ), one_div_neg_eq_neg_one_div, mul_neg, mul_one_div_cancel h4]
      have e' : (z - x) * (1 / (x - z) + 1 / z) = (z - x) / z - 1 := by
        rw [mul_add, e, mul_one_div]
        ring
      simp only [hG]
      rw [← e']
      ring
    · have h3 : Tendsto (fun z : ℂ ↦ g z * (z / (x - z) + 1) / S z) (𝓝[≠] (0 : ℂ))
          (𝓝 (g 0 * (0 / (x - 0) + 1) / S 0)) :=
        ((hcont g hg _).mul (((hid _).div (tendsto_const_nhds.sub (hid _))
          (by simpa using hxC)).add_const _)).div (hcont S hdiff _) hS0
      have hrp : r 0 = g 0 * (0 / (x - 0) + 1) / S 0 := by
        simp only [hr, ite_eq_right hxC.symm, ite_true, zero_div, zero_add, mul_one]
      rw [hrp]
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 0 := hz
      have e' : z * (1 / (x - z) + 1 / z) = z / (x - z) + 1 := by
        rw [mul_add, mul_one_div, mul_one_div_cancel hz']
      simp only [hG]
      rw [← e', sub_zero]
      ring
    · obtain ⟨n, -, rfl⟩ := hZmem p hp
      obtain ⟨hnx, hn0⟩ := hZne n
      have hslope := (hasDerivAt_iff_tendsto_slope.1 (hdiff (l n)).hasDerivAt).inv₀
        (h.isSineType.simple _ (h.apply_zero n))
      have h3 : Tendsto (fun z : ℂ ↦ g z * (1 / (x - z) + 1 / z)) (𝓝[≠] (l n : ℂ))
          (𝓝 (g (l n) * (1 / (x - l n) + 1 / (l n : ℂ)))) :=
        (hcont g hg _).mul ((tendsto_const_nhds.div (tendsto_const_nhds.sub (hid _))
          (sub_ne_zero.2 hnx.symm)).add (tendsto_const_nhds.div (hid _) hn0))
      have hrp : r (l n) = (deriv S (l n))⁻¹ *
          (g (l n) * (1 / (x - l n) + 1 / (l n : ℂ))) := by
        simp only [hr, ite_eq_right hnx, ite_eq_right hn0]
        rw [div_eq_inv_mul]
      rw [hrp]
      refine (hslope.mul h3).congr fun z ↦ ?_
      rw [slope_def_field, h.apply_zero, sub_zero, inv_div]
      simp only [hG]
      ring
  have hmain := integral_verticalLine_sub_integral_verticalLine_of_tendsto hcc P hPre r hGd
    hres (T := 1) (C := D) fun z _ _ hz ↦ hdecay z hz
  have hsum : ∑ p ∈ P, r p =
      -(g x / S x) + (g 0 / S 0 + hilbertSum S l (fun n ↦ g (l n)) x N) := by
    have hxZ : (x : ℂ) ∉ insert 0 Z := by
      rw [Finset.mem_insert, not_or]
      refine ⟨hxC, fun hp ↦ ?_⟩
      obtain ⟨n, -, e⟩ := hZmem _ hp
      exact (hZne n).1 e
    have h0Z : (0 : ℂ) ∉ Z := fun hp ↦ by
      obtain ⟨n, -, e⟩ := hZmem _ hp
      exact (hZne n).2 e
    have hrx : r x = -(g x / S x) := by simp [hr]
    have hr0 : r 0 = g 0 / S 0 := by simp only [hr, ite_eq_right hxC.symm, ite_true]
    rw [hP, Finset.sum_insert hxZ, Finset.sum_insert h0Z, hrx, hr0, hZ,
      Finset.sum_image fun a _ b _ e ↦ h.strictMono.injective (Complex.ofReal_injective e)]
    congr 2
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [hr, ite_eq_right (hZne n).1, ite_eq_right (hZne n).2]
    ring
  rw [hmain, hsum]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- The residue theorem and the limit for `g` of growth `(1 + |ζ| e^{-π |Im ζ| / 2}) e^{π |Im ζ|}`;
this covers both pieces of the decomposition of Lemma 2. -/
private lemma IsSineTypeSeq.tendsto_hilbertSum_of_le (h : IsSineTypeSeq S l) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {A : ℝ} (hA : 0 ≤ A)
    (hgb : ∀ z : ℂ, ‖g z‖ ≤
      A * (1 + ‖z‖ * Real.exp (-(Real.pi / 2) * |z.im|)) * Real.exp (Real.pi * |z.im|))
    {x : ℝ} (hx : ∀ n, x ≠ l n) (hx0 : x ≠ 0) :
    Tendsto (hilbertSum S l (fun n ↦ g (l n)) x) atTop (𝓝 (g x / S x - g 0 / S 0)) := by
  obtain ⟨d, hd, hxd⟩ := h.exists_le_abs_sub hx
  obtain ⟨s, hs, hsd, hgap, h0⟩ := h.exists_shift hd
  have hδ : 0 < 2 * s := by positivity
  obtain ⟨k, hk, hlow⟩ := h.exists_le_norm_line hs
  obtain ⟨k₂, hk₂, hb₂⟩ := h.isSineType.exists_le_norm (κ := 1) one_pos
  set G : ℂ → ℂ := fun z ↦ g z * (1 / (x - z) + 1 / z) / S z with hG
  -- the bound of the integrand
  have hGb : ∀ (z : ℂ) (κ : ℝ), 0 < κ → κ * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖ → z ≠ 0 →
      z ≠ x → ‖G z‖ ≤ |x| * A / κ *
        (1 / (‖z‖ * ‖x - z‖) + Real.exp (-(Real.pi / 2) * |z.im|) / ‖x - z‖) := by
    intro z κ hκ hS hz0 hzx
    have hxz : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 hzx.symm
    have : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have : 0 < ‖x - z‖ := norm_pos_iff.2 hxz
    have e : 1 / ((x : ℂ) - z) + 1 / z = x / ((x - z) * z) := by
      rw [div_add_div _ _ hxz hz0, one_mul, mul_one, add_sub_cancel]
    simp only [hG]
    rw [e, norm_div, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hgb z) (by positivity))
      (by positivity) hS).trans_eq ?_
    field_simp
  -- the integrals over the lines tend to zero
  have hint : ∀ c : ℝ, c ≠ 0 → c ≠ x → (∀ n, s ≤ |c - l n|) →
      ‖∫ t : ℝ, G (c + t * Complex.I)‖ ≤ |x| * A / k *
        (Real.pi / |c| / 2 + Real.pi / |c - x| / 2 + 4 / Real.pi / |c - x|) := by
    intro c hc hcx hcl
    refine norm_integral_line_le (by positivity) hc hcx fun t ↦ ?_
    set z : ℂ := c + t * Complex.I with hz
    have hzre : z.re = c := by simp [hz]
    have hzim : z.im = t := by simp [hz]
    have hz0 : z ≠ 0 := fun e ↦ hc (by rw [← hzre, e, Complex.zero_re])
    have hzx : z ≠ x := fun e ↦ hcx (by rw [← hzre, e, Complex.ofReal_re])
    have := hGb z k hk (hlow z (by rwa [hzre])) hz0 hzx
    rwa [hzim] at this
  set c₂ : ℕ → ℝ := fun N ↦ l N + s with hc₂
  set c₁ : ℕ → ℝ := fun N ↦ l (-N) - s with hc₁
  have htop : Tendsto c₂ atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_atTop_of_gap hδ hgap).comp tendsto_natCast_atTop_atTop)
  have hbot : Tendsto c₁ atTop atBot :=
    tendsto_atBot_add_const_right _ _ ((tendsto_atBot_of_gap hδ hgap).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  have hzero : ∀ c : ℕ → ℝ, Tendsto (fun N ↦ |c N|) atTop atTop →
      (∀ᶠ N in atTop, c N ≠ 0 ∧ c N ≠ x ∧ ∀ n, s ≤ |c N - l n|) →
      Tendsto (fun N ↦ ∫ t : ℝ, G (c N + t * Complex.I)) atTop (𝓝 0) := by
    intro c hc hev
    have hc' : Tendsto (fun N ↦ |c N - x|) atTop atTop := by
      refine tendsto_atTop_mono (fun N ↦ ?_) (tendsto_atTop_add_const_right _ (-|x|) hc)
      linarith [abs_sub_abs_le_abs_sub (c N) x]
    have hlim := (((tendsto_const_nhds (x := Real.pi)).div_atTop hc).div_const 2 |>.add
      (((tendsto_const_nhds (x := Real.pi)).div_atTop hc').div_const 2) |>.add
      ((tendsto_const_nhds (x := 4 / Real.pi)).div_atTop hc')).const_mul (|x| * A / k)
    simp only [zero_div, add_zero, mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hev] with N hN
    exact hint _ hN.1 hN.2.1 hN.2.2
  -- the lines avoid the zeros
  have hd2 : ∀ (N : ℕ) (n : ℤ), s ≤ |c₂ N - l n| := fun N n ↦
    le_abs_line_sub h.strictMono (fun m ↦ by linarith [hgap m]) _ _
  have hd1 : ∀ (N : ℕ) (n : ℤ), s ≤ |c₁ N - l n| := by
    intro N n
    have : s ≤ |l (-N - 1) + s - l n| :=
      le_abs_line_sub h.strictMono (fun m ↦ by linarith [hgap m]) _ _
    have hg := hgap (-N - 1)
    rw [sub_add_cancel] at hg
    simp only [hc₁]
    rcases le_or_gt (-(N : ℤ)) n with hn | hn
    · have := h.strictMono.monotone hn
      exact le_trans (by linarith) (neg_le_abs _)
    · have := h.strictMono.monotone (show n ≤ -N - 1 by omega)
      exact le_trans (by linarith) (le_abs_self _)
  have hne0 : ∀ c : ℝ, (∀ n, s ≤ |c - l n|) → ∀ y : ℝ, (∀ n, 2 * s ≤ |y - l n|) →
      (∃ n, |c - l n| = s) → c ≠ y := by
    rintro c - y hy ⟨n, hn⟩ rfl
    linarith [hy n]
  have h00 : ∀ n, 2 * s ≤ |0 - l n| := fun n ↦ by rw [zero_sub, abs_neg]; exact h0 n
  have hxs : ∀ n, 2 * s ≤ |x - l n| := fun n ↦ hsd.trans (hxd n)
  have he2 : ∀ N : ℕ, ∃ n, |c₂ N - l n| = s := fun N ↦
    ⟨N, by simp only [hc₂]; rw [add_sub_cancel_left, abs_of_pos hs]⟩
  have he1 : ∀ N : ℕ, ∃ n, |c₁ N - l n| = s := fun N ↦
    ⟨-N, by simp only [hc₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs]⟩
  have hz2 := hzero c₂ (tendsto_abs_atTop_atTop.comp htop) (.of_forall fun N ↦
    ⟨hne0 _ (hd2 N) 0 h00 (he2 N), hne0 _ (hd2 N) x hxs (he2 N), hd2 N⟩)
  have hz1 := hzero c₁ (tendsto_abs_atBot_atTop.comp hbot) (.of_forall fun N ↦
    ⟨hne0 _ (hd1 N) 0 h00 (he1 N), hne0 _ (hd1 N) x hxs (he1 N), hd1 N⟩)
  have hdecay : ∀ z : ℂ, 1 ≤ |z.im| →
      ‖G z‖ ≤ |x| * A / k₂ * (1 + 2 / Real.pi) / z.im ^ 2 := by
    intro z hz
    have him : z.im ≠ 0 := abs_pos.1 (one_pos.trans_le hz)
    have hz0 : z ≠ 0 := fun e ↦ him (by simp [e])
    have hzx : z ≠ x := fun e ↦ him (by simp [e])
    have hSz : k₂ * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖ := by
      refine hb₂ z fun w hw ↦ ?_
      obtain ⟨m, rfl⟩ := (h.eq_zero_iff _).1 hw
      refine hz.trans (le_trans ?_ (Complex.abs_im_le_norm _))
      simp
    refine (hGb z k₂ hk₂ hSz hz0 hzx).trans ?_
    rw [mul_div_assoc (|x| * A / k₂)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hy : 0 < |z.im| := one_pos.trans_le hz
    have n1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have n2 : |z.im| ≤ ‖(x : ℂ) - z‖ :=
      le_trans (by simp) (Complex.abs_im_le_norm (x - z))
    have e1 : 1 / (‖z‖ * ‖(x : ℂ) - z‖) ≤ 1 / z.im ^ 2 := by
      rw [← sq_abs, sq]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul n1 n2 hy.le (norm_nonneg _))
    have e2 : Real.exp (-(Real.pi / 2) * |z.im|) / ‖(x : ℂ) - z‖ ≤
        2 / Real.pi / z.im ^ 2 := by
      have h3 : Real.exp (-(Real.pi / 2) * |z.im|) ≤ 2 / Real.pi / |z.im| := by
        have h4 : Real.pi / 2 * |z.im| ≤ Real.exp (Real.pi / 2 * |z.im|) := by
          linarith [Real.add_one_le_exp (Real.pi / 2 * |z.im|)]
        rw [neg_mul, Real.exp_neg]
        refine (inv_anti₀ (by positivity) h4).trans_eq ?_
        field_simp
      refine (div_le_div₀ (by positivity) h3 hy n2).trans_eq ?_
      rw [div_div, ← sq, sq_abs]
    refine (add_le_add e1 e2).trans_eq ?_
    rw [← add_div]
  -- the residue theorem between the two lines
  have key : ∀ᶠ N : ℕ in atTop, hilbertSum S l (fun n ↦ g (l n)) x N =
      1 / (2 * Real.pi) * ((∫ t : ℝ, G (c₂ N + t * Complex.I)) -
        ∫ t : ℝ, G (c₁ N + t * Complex.I)) + g x / S x - g 0 / S 0 := by
    filter_upwards [htop.eventually_gt_atTop (max x 0), hbot.eventually_lt_atBot (min x 0)]
      with N h2 h1
    have hg1 := hgap (-N - 1)
    rw [sub_add_cancel] at hg1
    refine h.hilbertSum_eq_integral_sub hg hx hx0 hG hdecay h1 h2 ?_ ?_ ?_ ?_
    all_goals simp only [hc₁, hc₂]
    all_goals linarith [hgap N]
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have := (((hz2.sub hz1).const_mul (1 / (2 * Real.pi) : ℂ)).add_const (g x / S x)).sub_const
    (g 0 / S 0)
  simpa using this

/-- **The Hilbert transform of a trace**: for `f ∈ B¹_π` the limit (16) is
`f(x)/S(x) - f(0)/S(0)`. (The paper has this for `f₁` with a slip in the final formula.) -/
theorem IsSineTypeSeq.tendsto_hilbertSum (h : IsSineTypeSeq S l) {f : ℂ → ℂ}
    (hf : MemLip Real.pi f) {x : ℝ} (hx : ∀ n, x ≠ l n) :
    Tendsto (hilbertSum S l (fun n ↦ f (l n)) x) atTop (𝓝 (f x / S x - f 0 / S 0)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h1 : hilbertSum S l (fun n ↦ f (l n)) 0 = fun _ ↦ 0 := by
      ext N
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [Complex.ofReal_zero, zero_sub, one_div_neg_eq_neg_one_div, neg_add_cancel, mul_zero]
    rw [h1, Complex.ofReal_zero, sub_self]
    exact tendsto_const_nhds
  obtain ⟨f₁, f₂, hf₁, ht₁, hf₂, hsum⟩ :=
    hf.exists_add Real.pi_pos.le (ε := Real.pi / 2) (by positivity)
  obtain ⟨M₂, hM₂⟩ := hf₂.2.2
  obtain ⟨M₁, hM₁⟩ := hf₁.2.2.2
  have h1' : MemLip (Real.pi / 2) f₁ := memLip_of_isExpTypeLE hf₁.1 ht₁ hM₁
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hb₂ : ∀ z : ℂ, ‖f₂ z‖ ≤
      M₂ * (1 + ‖z‖ * Real.exp (-(Real.pi / 2) * |z.im|)) * Real.exp (Real.pi * |z.im|) := by
    intro z
    refine (hf₂.2.1.norm_le_mul_exp_abs_im hf₂.1 hM₂ z).trans ?_
    gcongr
    exact le_mul_of_one_le_right hM₂0 (le_add_of_nonneg_right (by positivity))
  have hb₁ : ∀ z : ℂ, ‖f₁ z‖ ≤ max ‖f₁ 0‖ M₁ *
      (1 + ‖z‖ * Real.exp (-(Real.pi / 2) * |z.im|)) * Real.exp (Real.pi * |z.im|) := by
    intro z
    have hseg : ‖f₁ z - f₁ 0‖ ≤ M₁ * Real.exp (Real.pi / 2 * |z.im|) * ‖z - 0‖ := by
      have hseg' : ∀ w ∈ segment ℝ (0 : ℂ) z, |w.im| ≤ |z.im| := by
        rintro w ⟨u, v, hu, hv, huv, rfl⟩
        rw [smul_zero, zero_add, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hv]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      refine (convex_segment (0 : ℂ) z).norm_image_sub_le_of_norm_deriv_le
        (fun w _ ↦ hf₁.1 w) (fun w hw ↦ (h1'.norm_deriv_le hM₁ w).trans ?_)
        (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
      have := hseg' w hw
      gcongr
    rw [sub_zero] at hseg
    set E := Real.exp (Real.pi * |z.im|) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have e : Real.exp (Real.pi / 2 * |z.im|) = Real.exp (-(Real.pi / 2) * |z.im|) * E := by
      rw [hE, ← Real.exp_add]
      congr 1
      ring
    rw [e] at hseg
    set F := Real.exp (-(Real.pi / 2) * |z.im|)
    have : 0 < F := Real.exp_pos _
    have h2 : ‖f₁ 0‖ ≤ max ‖f₁ 0‖ M₁ * E :=
      (le_max_left _ _).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (le_max_left _ _)) hE1)
    have h3 : M₁ * (F * E) * ‖z‖ ≤ max ‖f₁ 0‖ M₁ * (‖z‖ * F) * E := by
      have := mul_le_mul_of_nonneg_right (le_max_right ‖f₁ 0‖ M₁)
        (show 0 ≤ ‖z‖ * F * E by positivity)
      linarith
    linarith [norm_le_norm_add_norm_sub' (f₁ z) (f₁ 0)]
  have T₁ := h.tendsto_hilbertSum_of_le hf₁.1 ((norm_nonneg _).trans (le_max_left _ _)) hb₁ hx hx0
  have T₂ := h.tendsto_hilbertSum_of_le hf₂.1 hM₂0 hb₂ hx hx0
  have hadd : hilbertSum S l (fun n ↦ f (l n)) x = fun N ↦
      hilbertSum S l (fun n ↦ f₁ (l n)) x N + hilbertSum S l (fun n ↦ f₂ (l n)) x N := by
    ext N
    simp only [hilbertSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hsum]
    ring
  have e : f x / S x - f 0 / S 0 = (f₁ x / S x - f₁ 0 / S 0) + (f₂ x / S x - f₂ 0 / S 0) := by
    rw [hsum x, hsum 0]
    ring
  rw [hadd, e]
  exact T₁.add T₂

/-- **Theorem 4.** -/
theorem IsSineTypeSeq.exists_memLip_iff (h : IsSineTypeSeq S l) {B : Set ℝ}
    (hB : IsSeparated B) (hBl : ∃ d : ℝ, 0 < d ∧ ∀ β ∈ B, ∀ n : ℤ, d ≤ |β - l n|)
    (hD : 1 < lowerDensity B) (ha : seqDivDiffNorm l a ≠ ∞) :
    (∃ f : ℂ → ℂ, MemLip Real.pi f ∧ ∀ n, f (l n) = a n) ↔
      ∃ M : ℝ, ∀ β ∈ B, ‖regHilbert S l a β‖ ≤ M := by
  constructor
  · rintro ⟨f, hf, hfa⟩
    obtain ⟨d, hd, hBd⟩ := hBl
    obtain ⟨Mf, hMf⟩ := hf.2.2.2
    obtain ⟨δ, G, hδ, hg⟩ := h.isSineType.exists_gap_le h.strictMono h.eq_zero_iff
    obtain ⟨k, hk, hSβ⟩ := h.isSineType.exists_le_norm hd
    have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
    refine ⟨Mf * G / k + ‖f 0 / S 0‖, fun β hβ ↦ ?_⟩
    have hβl : ∀ n, β ≠ l n := fun n e ↦ by
      have := hBd β hβ n
      rw [e, sub_self, abs_zero] at this
      exact this.not_gt hd
    set m := lastBefore l β with hm
    have hlim : Tendsto (fun N : ℕ ↦ hilbertSum S l a β N - a m / S β) atTop
        (𝓝 (f β / S β - f 0 / S 0 - a m / S β)) := by
      have ha' : (fun n ↦ f (l n)) = a := funext hfa
      have := h.tendsto_hilbertSum hf hβl
      rw [ha'] at this
      exact this.sub_const _
    have hreg : regHilbert S l a β = f β / S β - f 0 / S 0 - a m / S β := hlim.limUnder_eq
    have e : regHilbert S l a β = (f β - f (l m)) / S β - f 0 / S 0 := by
      rw [hreg, hfa]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_div]
    obtain ⟨h1, h2⟩ := lastBefore_spec hδ (fun n ↦ (hg n).1) β
    rw [← hm] at h1 h2
    have hG0 : 0 ≤ G := by linarith [(hg 0).1, (hg 0).2]
    refine div_le_div₀ (mul_nonneg hMf0 hG0) ((hf.norm_sub_le hMf _ _).trans ?_) hk
      (le_trans ?_ (hSβ β fun w hw ↦ ?_))
    · refine mul_le_mul_of_nonneg_left ?_ hMf0
      rw [abs_le]
      constructor <;> linarith [(hg m).2]
    · exact le_mul_of_one_le_right hk.le (Real.one_le_exp (by positivity))
    · obtain ⟨n, rfl⟩ := (h.eq_zero_iff _).1 hw
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact hBd β hβ n
  · rintro ⟨M, hM⟩
    exact h.exists_memLip_of_bounded hB hBl hD ha hM

/-- p. 310: a function of `B¹_π` is determined by its values on the zeros of a sine-type function
and at one more point. -/
theorem IsSineTypeSeq.eq_of_eqOn (h : IsSineTypeSeq S l) {f g : ℂ → ℂ} (hf : MemLip Real.pi f)
    (hg : MemLip Real.pi g) (hfg : ∀ n, f (l n) = g (l n)) {x : ℝ} (hx : ∀ n, x ≠ l n)
    (hfgx : f x = g x) : f = g := by
  set e : ℂ → ℂ := fun z ↦ f z + -1 * g z with he
  have hL : MemLip Real.pi e := hf.add (hg.const_mul (-1))
  have hz : ∀ n, e (l n) = 0 := fun n ↦ by
    simp only [he, hfg]
    ring
  have hrel : ∀ y : ℝ, (∀ n, y ≠ l n) → e y / S y - e 0 / S 0 = 0 := by
    intro y hy
    have h1 : hilbertSum S l (fun n ↦ e (l n)) y = fun _ ↦ 0 := by
      ext N
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp only [hz, zero_div, zero_mul]
    have h2 := h.tendsto_hilbertSum hL hy
    rw [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  have he0 : e 0 / S 0 = 0 := by
    have h1 := hrel x hx
    have h2 : e x = 0 := by simp only [he, hfgx]; ring
    rwa [h2, zero_div, zero_sub, neg_eq_zero] at h1
  have hreal : ∀ y : ℝ, e y = 0 := by
    intro y
    by_cases hy : ∀ n, y ≠ l n
    · have h1 := hrel y hy
      rw [he0, sub_zero, div_eq_zero_iff] at h1
      exact h1.resolve_right (h.apply_ne_zero hy)
    · push Not at hy
      obtain ⟨n, rfl⟩ := hy
      exact hz n
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), e z = 0 := by
    have h1 : Tendsto (fun y : ℝ ↦ (y : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simpa using hy
    exact h1.frequently (Frequently.of_forall hreal)
  have h0 : e = 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
      (fun z _ ↦ hL.1.analyticAt z) (fun z _ ↦ analyticAt_const) ?_
    exact hfreq
  funext z
  have := congrFun h0 z
  simp only [he, Pi.zero_apply] at this
  linear_combination this

end BandLip
