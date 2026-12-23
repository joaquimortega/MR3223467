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

/-- Data in `ℓ^∞_1(Λ)` are Lipschitz, between consecutive points and between any two. -/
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

/-- Summation by parts on an interval of integers. -/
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

/-- The residues between consecutive lines `Re z = l n + s`: the step of the summation by parts
(30)–(34). -/
private lemma IsSineTypeSeq.lineKernel_sub_succ (h : IsSineTypeSeq S l) {s : ℝ} (hs : 0 < s)
    (hgap : ∀ n, 2 * s ≤ l (n + 1) - l n) (h0 : ∀ n, 2 * s ≤ |l n|) {x : ℝ}
    (hx : ∀ n, 2 * s ≤ |x - l n|) (n : ℤ) :
    lineKernel S (l (n - 1) + s) x - lineKernel S (l n + s) x =
      1 / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ))
        - (if n = lastBefore l x + 1 then 1 / S x else 0)
        + if n = lastBefore l 0 + 1 then 1 / S 0 else 0 := by
  have hxl : ∀ n, x ≠ l n := fun n e ↦ by
    have := hx n
    rw [e, sub_self, abs_zero] at this
    linarith
  have h00 : ∀ n, 2 * s ≤ |0 - l n| := fun n ↦ by rw [zero_sub, abs_neg]; exact h0 n
  have hne : ∀ y : ℝ, (∀ n, 2 * s ≤ |y - l n|) → ∀ k, y ≠ l k + s := fun y hy k e ↦ by
    have := le_abs_add_sub hs.le (hy k)
    rw [← e, sub_self, abs_zero] at this
    exact this.not_gt hs
  have hg1 := hgap (n - 1)
  rw [sub_add_cancel] at hg1
  have key := h.lineKernel_sub_lineKernel (n := n) (c := l (n - 1) + s) (c' := l n + s)
    (by linarith) (by linarith) (by linarith) (by linarith [hgap n]) (x := x) hxl
    (hne x hx _) (hne x hx _) (hne 0 h00 _).symm (hne 0 h00 _).symm
  have hiff : ∀ y : ℝ, (∀ k, 2 * s ≤ |y - l k|) →
      (l (n - 1) + s < y ∧ y < l n + s ↔ n = lastBefore l y + 1) := by
    intro y hy
    have h2 : y < l n + s ↔ ¬ l n + s < y :=
      ⟨fun hh ↦ hh.not_gt, fun hh ↦ lt_of_le_of_ne (not_lt.1 hh) (hne y hy n)⟩
    rw [h2, add_lt_iff_le_lastBefore hs hgap hy, add_lt_iff_le_lastBefore hs hgap hy]
    omega
  simp only [hiff x hx, hiff 0 h00] at key
  exact key

/-- The integrals `K n` of the summation by parts decay like `(1 + |l n|)⁻²`. -/
private lemma IsSineTypeSeq.exists_norm_lineKernel_le (h : IsSineTypeSeq S l) {s : ℝ}
    (hs : 0 < s) (hgap : ∀ n, 2 * s ≤ l (n + 1) - l n) (h0 : ∀ n, 2 * s ≤ |l n|)
    {x : ℝ} (hx : ∀ n, 2 * s ≤ |x - l n|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖lineKernel S (l n + s) x‖ ≤ C / (1 + |l n|) ^ 2 := by
  obtain ⟨k, hk, hline⟩ := h.exists_le_norm_near_line hs le_rfl fun n ↦ by linarith [hgap n]
  obtain ⟨c₀, hc₀, hA⟩ := exists_mul_one_add_abs_le (κ := s) (R := s) hs hs.le
  obtain ⟨c₁, hc₁, hB⟩ := exists_mul_one_add_abs_le (κ := s) (R := |x| + s) hs (by positivity)
  set C : ℝ := |x| / (Real.pi ^ 2 * k) / (c₀ * c₁) with hC
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  have hA' : c₀ * (1 + |l n|) ≤ |l n + s| := by
    refine hA _ _ (le_abs_add_of_two_mul_le hs.le (h0 n)) ?_
    have h1 := abs_sub_abs_le_abs_sub (l n) (-s)
    rwa [sub_neg_eq_add, abs_neg, abs_of_pos hs] at h1
  have hxs := le_abs_add_sub hs.le (hx n)
  have hB' : c₁ * (1 + |l n|) ≤ |l n + s - (x : ℂ).re| := by
    rw [Complex.ofReal_re]
    refine hB _ _ hxs ?_
    have h1 := abs_sub_abs_le_abs_sub (l n) x
    rw [abs_sub_comm (l n)] at h1
    have h2 := abs_sub_le x (l n + s) (l n)
    rw [add_sub_cancel_left, abs_of_pos hs, abs_sub_comm x (l n + s)] at h2
    linarith
  have hlow := hline n (l n + s) (by rw [sub_self, abs_zero]; positivity)
  refine (norm_lineKernel_le hk (by positivity) (by positivity) hlow hA' hB').trans_eq ?_
  rw [Complex.norm_real, Real.norm_eq_abs, hC]
  field_simp

/-- The terms of the discrete Hilbert transform (16) of the constant sequence `1` decay like
`(1 + |l n|)⁻²`. -/
private lemma IsSineTypeSeq.exists_norm_term_le (h : IsSineTypeSeq S l) {s : ℝ} (hs : 0 < s)
    (h0 : ∀ n, 2 * s ≤ |l n|) {x : ℝ} (hx : ∀ n, 2 * s ≤ |x - l n|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ‖1 / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ))‖ ≤ C / (1 + |l n|) ^ 2 := by
  obtain ⟨c, hc, hc'⟩ := h.exists_le_norm_deriv
  obtain ⟨c₀, hc₀, hA⟩ := exists_mul_one_add_abs_le (κ := s) (R := s) hs hs.le
  obtain ⟨c₁, hc₁, hB⟩ := exists_mul_one_add_abs_le (κ := s) (R := |x| + s) hs (by positivity)
  refine ⟨|x| / (c * c₀ * c₁), by positivity, fun n ↦ ?_⟩
  have hln : (l n : ℂ) ≠ 0 := by exact_mod_cast h.ne_zero n
  have hxn : (x : ℂ) - l n ≠ 0 := by
    refine sub_ne_zero.2 fun e ↦ ?_
    have := hx n
    rw [Complex.ofReal_injective e, sub_self, abs_zero] at this
    linarith
  have e : 1 / ((x : ℂ) - l n) + 1 / (l n : ℂ) = x / (((x : ℂ) - l n) * l n) := by
    rw [div_add_div _ _ hxn hln, one_mul, mul_one, add_sub_cancel]
  have h1 : c₁ * (1 + |l n|) ≤ |x - l n| := by
    refine hB _ _ (by linarith [hx n]) ?_
    rw [abs_sub_comm x]
    linarith [abs_sub_abs_le_abs_sub (l n) x]
  have h2 : c₀ * (1 + |l n|) ≤ |l n| := hA _ _ (by linarith [h0 n]) (by linarith)
  rw [e, norm_mul, norm_div, norm_div, norm_one, norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul (one_div_le_one_div_of_le hc (hc' n))
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul h1 h2 (by positivity) (abs_nonneg _))) (by positivity)
    (by positivity)).trans_eq ?_
  field_simp

/-- Summation by parts (31)–(34) over `[-N, N]`, when the differences `K (n - 1) - K n` are the
terms `t n` up to one jump at `m + 1` and one at `m' + 1`. -/
private lemma sum_Icc_sub_mul_of_jumps (u K t : ℤ → ℂ) {m m' : ℤ} {v w : ℂ}
    (hK : ∀ n, K (n - 1) - K n =
      t n - (if n = m + 1 then v else 0) + if n = m' + 1 then w else 0)
    {N : ℕ} (h1 : m.natAbs + 1 ≤ N) (h2 : m'.natAbs + 1 ≤ N) :
    ∑ n ∈ Finset.Icc (-N : ℤ) N, u n * t n =
      (∑ n ∈ Finset.Icc (-N : ℤ) N, (u (n + 1) - u n) * K n) + u (m + 1) * v
        - u (m' + 1) * w - u (N + 1) * K N + u (-N) * K (-N) + u (-N) * t (-N) := by
  have hsplit : ∑ n ∈ Finset.Icc (-N : ℤ) N, u n * t n =
      u (-N) * t (-N) + ∑ n ∈ Finset.Icc (-N + 1 : ℤ) N, u n * t n := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (show (-N : ℤ) ≤ N by omega),
      Finset.sum_insert (by simp)]
  have hind : ∀ (j : ℤ) (z : ℂ), j.natAbs + 1 ≤ N →
      ∑ n ∈ Finset.Icc (-N + 1 : ℤ) N, u n * (if n = j + 1 then z else 0) = u (j + 1) * z := by
    intro j z hj
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' _ (j + 1), ite_eq_left (Finset.mem_Icc.2 (by omega))]
  have habel := sum_Icc_sub_mul u K (show (-N : ℤ) ≤ N by omega)
  have hinner : ∑ n ∈ Finset.Icc (-N + 1 : ℤ) N, u n * (K (n - 1) - K n) =
      (∑ n ∈ Finset.Icc (-N + 1 : ℤ) N, u n * t n) - u (m + 1) * v + u (m' + 1) * w := by
    rw [← hind m v h1, ← hind m' w h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hK]
    ring
  rw [habel, hinner, hsplit]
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
  obtain ⟨_, G, _, hg⟩ := h.isSineType.exists_gap_le h.strictMono h.eq_zero_iff
  set t : ℤ → ℂ := fun n ↦ 1 / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ)) with ht
  set K : ℤ → ℂ := fun n ↦ lineKernel S (l n + s) x
  set m := lastBefore l x
  set m₀ := lastBefore l 0
  obtain ⟨CK, -, hK⟩ := h.exists_norm_lineKernel_le hs hgap h0 hx
  obtain ⟨Ct, -, htb⟩ := h.exists_norm_term_le hs h0 hx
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
  -- the boundary terms
  obtain ⟨A₀, hA₀0, haB⟩ := exists_norm_le_of_lip hM hstep htel fun n ↦ (hg n).2
  have hbd : ∀ (v w : ℤ → ℂ) (C : ℝ), (∀ n, ‖v n‖ ≤ A₀ * (1 + |l n|)) →
      (∀ n, ‖w n‖ ≤ C / (1 + |l n|) ^ 2) → Tendsto (fun n ↦ v n * w n) cofinite (𝓝 0) := by
    intro v w C hv hw
    refine tendsto_zero_of_norm_le_div hδ hgap (C := A₀ * C) fun n ↦ ?_
    rw [norm_mul]
    refine (mul_le_mul (hv n) (hw n) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hnat : Tendsto (fun N : ℕ ↦ (N : ℤ)) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸ Nat.cast_injective.tendsto_cofinite
  have hneg : Tendsto (fun N : ℕ ↦ -(N : ℤ)) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸ (neg_injective.comp Nat.cast_injective).tendsto_cofinite
  have hT1 : Tendsto (fun N : ℕ ↦ a (N + 1) * K N) atTop (𝓝 0) :=
    (hbd (fun n ↦ a (n + 1)) K CK (fun n ↦ (haB n).2) hK).comp hnat
  have hT2 : Tendsto (fun N : ℕ ↦ a (-N) * K (-N)) atTop (𝓝 0) :=
    (hbd a K CK (fun n ↦ (haB n).1) hK).comp hneg
  have hT3 : Tendsto (fun N : ℕ ↦ a (-N) * t (-N)) atTop (𝓝 0) :=
    (hbd a t Ct (fun n ↦ (haB n).1) htb).comp hneg
  -- assembly
  have hpartial : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-N : ℤ) N, (a (n + 1) - a n) * K n)
      atTop (𝓝 (∑' n, (a (n + 1) - a n) * K n)) :=
    hsumn.of_norm.hasSum.comp Finset.tendsto_Icc_neg
  have key : ∀ᶠ N : ℕ in atTop, hilbertSum S l a x N - a m / S x =
      (∑ n ∈ Finset.Icc (-N : ℤ) N, (a (n + 1) - a n) * K n) + (a (m + 1) - a m) / S x
        - a (m₀ + 1) / S 0 - a (N + 1) * K N + a (-N) * K (-N) + a (-N) * t (-N) := by
    filter_upwards [eventually_ge_atTop (m.natAbs + 1), eventually_ge_atTop (m₀.natAbs + 1)]
      with N h1 h2
    have hH : hilbertSum S l a x N = ∑ n ∈ Finset.Icc (-N : ℤ) N, a n * t n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [ht]
      ring
    rw [hH, sum_Icc_sub_mul_of_jumps a K t (h.lineKernel_sub_succ hs hgap h0 hx) h1 h2]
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

/-- `|S|` is bounded below at the real points which stay away from the zeros. -/
private lemma IsSineTypeSeq.exists_le_norm_ofReal (h : IsSineTypeSeq S l) {d : ℝ} (hd : 0 < d) :
    ∃ k : ℝ, 0 < k ∧ ∀ β : ℝ, (∀ n, d ≤ |β - l n|) → k ≤ ‖S β‖ := by
  obtain ⟨k, hk, hb⟩ := h.isSineType.exists_le_norm hd
  refine ⟨k, hk, fun β hβ ↦ le_trans ?_ (hb β fun w hw ↦ ?_)⟩
  · exact le_mul_of_one_le_right hk.le (Real.one_le_exp (by positivity))
  · obtain ⟨n, rfl⟩ := (h.eq_zero_iff _).1 hw
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hβ n

/-- A sine-type function has a bounded derivative on the real line. -/
private lemma IsSineType.exists_norm_deriv_ofReal_le (hS : IsSineType S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖deriv S x‖ ≤ C := by
  obtain ⟨CS, hCS⟩ := hS.exists_norm_le
  have hCS0 : 0 ≤ CS := by
    have := (norm_nonneg _).trans (hCS 0)
    simpa using this
  refine ⟨CS * Real.exp Real.pi, by positivity, fun x ↦ ?_⟩
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (x : ℂ)) (R := 1)
    (C := CS * Real.exp Real.pi) one_pos hS.differentiable.diffContOnCl
    fun w hw ↦ (hCS w).trans ?_).trans_eq (div_one _)
  rw [mem_sphere_iff_norm] at hw
  have h1 := Complex.abs_im_le_norm (w - x)
  rw [hw, Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
  gcongr
  exact mul_le_of_le_one_right Real.pi_pos.le h1

/-- The second series in the formula for `f'(β)` of Claim 13, with the integrals of
`1 / ((ζ - β)² S ζ)` over the lines, is bounded uniformly in `β`. -/
private lemma IsSineTypeSeq.exists_norm_tsum_integral_le (h : IsSineTypeSeq S l) {s : ℝ}
    (hs : 0 < s) (hgap : ∀ n, 2 * s ≤ l (n + 1) - l n) {b : ℤ → ℂ} {M : ℝ}
    (hb : ∀ n, ‖b n‖ ≤ M) :
    ∃ C : ℝ, ∀ β : ℝ, (∀ n, 2 * s ≤ |β - l n|) →
      Summable (fun n ↦ b n * (S β / (2 * Real.pi) * ∫ t : ℝ,
        1 / (((l n + s : ℝ) + t * Complex.I - β) ^ 2 * S ((l n + s : ℝ) + t * Complex.I)))) ∧
      ‖∑' n, b n * (S β / (2 * Real.pi) * ∫ t : ℝ,
        1 / (((l n + s : ℝ) + t * Complex.I - β) ^ 2 * S ((l n + s : ℝ) + t * Complex.I)))‖ ≤
        C := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  obtain ⟨CS, hCS⟩ := h.isSineType.exists_norm_le
  have hCS' : ∀ x : ℝ, ‖S x‖ ≤ CS := fun x ↦ by simpa using hCS x
  have hCS0 : 0 ≤ CS := (norm_nonneg _).trans (hCS' 0)
  obtain ⟨k, hk, hline⟩ := h.exists_le_norm_near_line hs le_rfl fun n ↦ by linarith [hgap n]
  obtain ⟨K₂, hK₂⟩ := exists_tsum_inv_sq_le (l := l) (show 0 < 2 * s by positivity) hgap
  obtain ⟨c₁, hc₁, hB⟩ := exists_mul_one_add_abs_le (κ := s) (R := s) hs hs.le
  set CJ : ℝ := CS * M / (Real.pi ^ 2 * k * c₁ ^ 2) with hCJ
  have hCJ0 : 0 ≤ CJ := by positivity
  refine ⟨CJ * K₂, fun β hβ ↦ ?_⟩
  set J : ℤ → ℂ := fun n ↦ S β / (2 * Real.pi) *
    ∫ t : ℝ, 1 / (((l n + s : ℝ) + t * Complex.I - β) ^ 2 * S ((l n + s : ℝ) + t * Complex.I))
    with hJ
  have hJb : ∀ n, ‖b n * J n‖ ≤ CJ * (1 / (1 + |β - l n|) ^ 2) := by
    intro n
    have hB' : c₁ * (1 + |β - l n|) ≤ |l n + s - β| := by
      refine hB _ _ (le_abs_add_sub hs.le (hβ n)) ?_
      have h1 := abs_sub_le β (l n + s) (l n)
      rw [add_sub_cancel_left, abs_of_pos hs, abs_sub_comm β (l n + s)] at h1
      linarith
    have hpos : 0 < c₁ * (1 + |β - l n|) := by positivity
    have hint : ‖∫ t : ℝ, 1 / (((l n + s : ℝ) + t * Complex.I - β) ^ 2 *
        S ((l n + s : ℝ) + t * Complex.I))‖ ≤
        1 / (c₁ * (1 + |β - l n|)) ^ 2 / k * (2 / Real.pi) := by
      simp only [← div_div]
      refine norm_integral_div_line_le hk (by positivity)
        (hline n (l n + s) (by rw [sub_self, abs_zero]; positivity)) fun t ↦ ?_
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
    refine (mul_le_mul (hb n) (mul_le_mul (div_le_div_of_nonneg_right (hCS' β)
      (by positivity)) hint (norm_nonneg _) (by positivity)) (by positivity) hM).trans_eq ?_
    rw [hCJ]
    field_simp
  refine ⟨.of_norm_bounded ((hK₂ β).1.mul_left CJ) hJb, ?_⟩
  refine (tsum_of_norm_bounded ((hK₂ β).1.mul_left CJ).hasSum hJb).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hK₂ β).2 hCJ0

/-- In Claim 13, `f' = ∑ (a (n + 1) - a n) Ψ_n'` is bounded on `B` if the regularized Hilbert
transform of `a` is. -/
private lemma IsSineTypeSeq.exists_norm_le_of_hasSum_deriv (h : IsSineTypeSeq S l) {s C : ℝ}
    (hs : 0 < s) (hgap : ∀ n, 2 * s ≤ l (n + 1) - l n) (h0 : ∀ n, 2 * s ≤ |l n|)
    {Ψ : ℤ → ℂ → ℂ} (hΨ : IsBlockFamily S l s Ψ C) (ha : seqDivDiffNorm l a ≠ ∞)
    {F : ℂ → ℂ} (hF : ∀ z, HasSum (fun n ↦ (a (n + 1) - a n) * deriv (Ψ n) z) (F z))
    {B : Set ℝ} {d : ℝ} (hd : 0 < d) (hsd : 2 * s ≤ d) (hBd : ∀ β ∈ B, ∀ n : ℤ, d ≤ |β - l n|)
    {M : ℝ} (hM : ∀ β ∈ B, ‖regHilbert S l a β‖ ≤ M) :
    ∃ M' : ℝ, ∀ β ∈ B, ‖F β‖ ≤ M' := by
  obtain ⟨MA, hMA, hstep, -⟩ := norm_sub_le_of_seqDivDiffNorm h.strictMono ha
  obtain ⟨_, G, _, hg⟩ := h.isSineType.exists_gap_le h.strictMono h.eq_zero_iff
  have hbn : ∀ n, ‖a (n + 1) - a n‖ ≤ MA * G := fun n ↦
    (hstep n).trans (mul_le_mul_of_nonneg_left (hg n).2 hMA)
  have hG0 : 0 ≤ MA * G := (norm_nonneg _).trans (hbn 0)
  obtain ⟨CS', hCS'0, hdS⟩ := h.isSineType.exists_norm_deriv_ofReal_le
  obtain ⟨k, hk, hSβ⟩ := h.exists_le_norm_ofReal hd
  obtain ⟨CJ, hJ⟩ := h.exists_norm_tsum_integral_le hs hgap hbn
  refine ⟨CS' * (M + MA * G / k + ‖a (lastBefore l 0 + 1) / S 0‖) + CJ, fun β hβ ↦ ?_⟩
  have hβd : ∀ n, 2 * s ≤ |β - l n| := fun n ↦ hsd.trans (hBd β hβ n)
  obtain ⟨hsumn, hlim⟩ := h.tendsto_of_hasSum_lineKernel hs hgap h0 hβd ha
  obtain ⟨hJs, hJsum⟩ := hJ β hβd
  set L : ℂ := ∑' n, (a (n + 1) - a n) * lineKernel S (l n + s) β with hL
  have hLb : ‖L‖ ≤ M + MA * G / k + ‖a (lastBefore l 0 + 1) / S 0‖ := by
    have hreg : regHilbert S l a β = L
        + (a (lastBefore l β + 1) - a (lastBefore l β)) / S β
        - a (lastBefore l 0 + 1) / S 0 := hlim.limUnder_eq
    have h1 : ‖(a (lastBefore l β + 1) - a (lastBefore l β)) / S β‖ ≤ MA * G / k := by
      rw [norm_div]
      exact div_le_div₀ hG0 (hbn _) hk (hSβ β (hBd β hβ))
    have h2 : L = regHilbert S l a β
        - (a (lastBefore l β + 1) - a (lastBefore l β)) / S β
        + a (lastBefore l 0 + 1) / S 0 := by
      rw [hreg]; ring
    rw [h2]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hM β hβ) h1)) le_rfl)
  have heq : F β = deriv S β * L + ∑' n, (a (n + 1) - a n) * (S β / (2 * Real.pi) * ∫ t : ℝ,
      1 / (((l n + s : ℝ) + t * Complex.I - β) ^ 2 * S ((l n + s : ℝ) + t * Complex.I))) := by
    rw [← (hF β).tsum_eq, hL, ← tsum_mul_left,
      ← (hsumn.of_norm.mul_left _).tsum_add hJs]
    refine tsum_congr fun n ↦ ?_
    have hne : (β : ℂ).re ≠ l n + s := by
      rw [Complex.ofReal_re]
      intro e
      have h1 := le_abs_add_sub hs.le (hβd n)
      rw [e, sub_self, abs_zero] at h1
      exact h1.not_gt hs
    rw [hΨ.deriv_eq n _ hne]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ hJsum)
  rw [norm_mul]
  exact mul_le_mul (hdS β) hLb (norm_nonneg _) hCS'0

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
  obtain ⟨Ψ, C, hΨ⟩ := h.exists_isBlockFamily (s := s) (κ := s) hs le_rfl
    (fun n ↦ by linarith [hgap n]) fun n ↦ le_abs_add_of_two_mul_le hs.le (h0 n)
  obtain ⟨f, hfd, hft, ⟨C₁, hC₁⟩, hfsub, hunif⟩ :=
    hΨ.exists_tendstoLocallyUniformly (b := fun n ↦ a (n + 1) - a n) h.strictMono
      (isSeparated_range_of_gap (by positivity) hgap) hbn
  -- `f'` is bounded on `B`
  obtain ⟨M', hM'⟩ := h.exists_norm_le_of_hasSum_deriv hs hgap h0 hΨ ha
    (hasSum_deriv_of_tendstoLocallyUniformly (fun n ↦ (hΨ.memLip n).1) hunif) hd hsd hBd hM
  have hpi : Real.pi / Real.pi = 1 := div_self Real.pi_ne_zero
  have hB' := memBernstein_of_bounded_on Real.pi_pos hB
    (by rwa [hpi, ENNReal.ofReal_one]) hfd.deriv (hft.deriv hfd) hC₁ hM'
  have hper : Function.Periodic (fun n : ℤ ↦ f (l n) - a n) 1 := fun n ↦ by
    linear_combination hfsub n
  refine ⟨fun z ↦ f z - (f (l 0) - a 0), ⟨hfd.sub_const _, ?_⟩, fun n ↦ ?_⟩
  · have : deriv (fun z ↦ f z - (f (l 0) - a 0)) = deriv f := by
      ext z
      rw [deriv_sub_const]
    rwa [this]
  · have hconst : f (l n) - a n = f (l 0) - a 0 := by simpa using hper.int_mul_eq n
    linear_combination hconst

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
    ((TauCeti.integrable_inv_sq_add_sq hc).congr
      (.of_forall fun t ↦ by rw [add_comm])).div_const 2
  have i2 : Integrable fun t : ℝ ↦ ((c - x) ^ 2 + t ^ 2)⁻¹ / 2 :=
    ((TauCeti.integrable_inv_sq_add_sq hcx').congr
      (.of_forall fun t ↦ by rw [add_comm])).div_const 2
  have i3 : Integrable fun t : ℝ ↦ Real.exp (-(Real.pi / 2) * |t|) / |c - x| :=
    ((TauCeti.integrable_exp_neg_mul_abs hπ).congr
      (.of_forall fun t ↦ by rw [neg_mul])).div_const _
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
      show (∫ t : ℝ, Real.exp (-(Real.pi / 2) * |t|)) = 2 / (Real.pi / 2) by
        simpa only [neg_mul] using TauCeti.integral_exp_neg_mul_abs hπ]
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
  subst hG
  have hx1 : c₁ < x := h1.trans_le (min_le_left _ _)
  have h01 : c₁ < 0 := h1.trans_le (min_le_right _ _)
  have hx2 : x < c₂ := (le_max_left _ _).trans_lt h2
  have h02 : 0 < c₂ := (le_max_right _ _).trans_lt h2
  have hlow := lt_iff_of_mem_gap h.strictMono (m := -N - 1) h1l (by rwa [sub_add_cancel])
  have hup := lt_iff_of_mem_gap h.strictMono h2l h2r
  have hZ : ∀ n, n ∈ Finset.Icc (-N : ℤ) N ↔ c₁ < l n ∧ l n < c₂ := by
    intro n
    rw [Finset.mem_Icc, (hlow n).1, (hup n).2]
    omega
  have hlc : ∀ n, l n ≠ c₁ ∧ l n ≠ c₂ := by
    intro n
    constructor
    · intro e
      have h3 := (hlow n).1
      have h4 := (hlow n).2
      rw [e] at h3 h4
      simp only [lt_irrefl, false_iff] at h3 h4
      omega
    · intro e
      have h3 := (hup n).1
      have h4 := (hup n).2
      rw [e] at h3 h4
      simp only [lt_irrefl, false_iff] at h3 h4
      omega
  have hmain := h.integral_line_sub_eq_sum_residues hg hx hx0 (h01.trans h02) h01.ne h02.ne'
    hx1.ne' hx2.ne (Finset.Icc (-N : ℤ) N) hZ hlc fun z _ _ hz ↦ hdecay z hz
  rw [ite_eq_left ⟨hx1, hx2⟩, ite_eq_left ⟨h01, h02⟩] at hmain
  rw [hmain, hilbertSum]
  ring

/-- The bound of the integrand `g(z) (1/(x - z) + 1/z) / S(z)` where `|S z| ≥ κ e^{π |Im z|}`. -/
private lemma norm_hilbert_integrand_le {g : ℂ → ℂ} {A κ x : ℝ} {z : ℂ} (hA : 0 ≤ A)
    (hgb : ‖g z‖ ≤
      A * (1 + ‖z‖ * Real.exp (-(Real.pi / 2) * |z.im|)) * Real.exp (Real.pi * |z.im|))
    (hκ : 0 < κ) (hS : κ * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖) (hz0 : z ≠ 0) (hzx : z ≠ x) :
    ‖g z * (1 / (x - z) + 1 / z) / S z‖ ≤ |x| * A / κ *
      (1 / (‖z‖ * ‖x - z‖) + Real.exp (-(Real.pi / 2) * |z.im|) / ‖x - z‖) := by
  have hxz : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 hzx.symm
  have : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have : 0 < ‖x - z‖ := norm_pos_iff.2 hxz
  have e : 1 / ((x : ℂ) - z) + 1 / z = x / ((x - z) * z) := by
    rw [div_add_div _ _ hxz hz0, one_mul, mul_one, add_sub_cancel]
  rw [e, norm_div, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hgb (by positivity))
    (by positivity) hS).trans_eq ?_
  field_simp

/-- The integrand of the Hilbert transform is `O(|Im z|⁻²)`, which the residue theorem between two
vertical lines needs. -/
private lemma IsSineTypeSeq.exists_norm_integrand_le (h : IsSineTypeSeq S l) {g : ℂ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hgb : ∀ z : ℂ, ‖g z‖ ≤
      A * (1 + ‖z‖ * Real.exp (-(Real.pi / 2) * |z.im|)) * Real.exp (Real.pi * |z.im|))
    (x : ℝ) : ∃ D : ℝ, ∀ z : ℂ, 1 ≤ |z.im| →
      ‖g z * (1 / (x - z) + 1 / z) / S z‖ ≤ D / z.im ^ 2 := by
  obtain ⟨k, hk, hb⟩ := h.isSineType.exists_le_norm (κ := 1) one_pos
  refine ⟨|x| * A / k * (1 + 2 / Real.pi), fun z hz ↦ ?_⟩
  have him : z.im ≠ 0 := abs_pos.1 (one_pos.trans_le hz)
  have hz0 : z ≠ 0 := fun e ↦ him (by simp [e])
  have hzx : z ≠ x := fun e ↦ him (by simp [e])
  have hSz : k * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖ := by
    refine hb z fun w hw ↦ ?_
    obtain ⟨m, rfl⟩ := (h.eq_zero_iff _).1 hw
    refine hz.trans (le_trans ?_ (Complex.abs_im_le_norm _))
    simp
  refine (norm_hilbert_integrand_le hA (hgb z) hk hSz hz0 hzx).trans ?_
  rw [mul_div_assoc (|x| * A / k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hy : 0 < |z.im| := one_pos.trans_le hz
  have n1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have n2 : |z.im| ≤ ‖(x : ℂ) - z‖ := le_trans (by simp) (Complex.abs_im_le_norm (x - z))
  have e1 : 1 / (‖z‖ * ‖(x : ℂ) - z‖) ≤ 1 / z.im ^ 2 := by
    rw [← sq_abs, sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul n1 n2 hy.le (norm_nonneg _))
  have e2 : Real.exp (-(Real.pi / 2) * |z.im|) / ‖(x : ℂ) - z‖ ≤ 2 / Real.pi / z.im ^ 2 := by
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

/-- The integrals of the integrand over lines that go to infinity, away from the zeros, tend to
zero. -/
private lemma IsSineTypeSeq.tendsto_integral_line (h : IsSineTypeSeq S l) {g : ℂ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hgb : ∀ z : ℂ, ‖g z‖ ≤
      A * (1 + ‖z‖ * Real.exp (-(Real.pi / 2) * |z.im|)) * Real.exp (Real.pi * |z.im|))
    {x s : ℝ} (hs : 0 < s) {c : ℕ → ℝ} (hc : Tendsto (fun N ↦ |c N|) atTop atTop)
    (hfar : ∀ N, c N ≠ 0 ∧ c N ≠ x ∧ ∀ n, s ≤ |c N - l n|) :
    Tendsto (fun N ↦ ∫ t : ℝ, g (c N + t * Complex.I) *
      (1 / (x - (c N + t * Complex.I)) + 1 / (c N + t * Complex.I)) / S (c N + t * Complex.I))
      atTop (𝓝 0) := by
  obtain ⟨k, hk, hlow⟩ := h.exists_le_norm_line hs
  have hc' : Tendsto (fun N ↦ |c N - x|) atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ ?_) (tendsto_atTop_add_const_right _ (-|x|) hc)
    linarith [abs_sub_abs_le_abs_sub (c N) x]
  have hlim := (((tendsto_const_nhds (x := Real.pi)).div_atTop hc).div_const 2 |>.add
    (((tendsto_const_nhds (x := Real.pi)).div_atTop hc').div_const 2) |>.add
    ((tendsto_const_nhds (x := 4 / Real.pi)).div_atTop hc')).const_mul (|x| * A / k)
  simp only [zero_div, add_zero, mul_zero] at hlim
  refine squeeze_zero_norm (fun N ↦ ?_) hlim
  obtain ⟨hc0, hcx, hcl⟩ := hfar N
  refine norm_integral_line_le (F := fun z ↦ g z * (1 / (x - z) + 1 / z) / S z)
    (by positivity) hc0 hcx fun t ↦ ?_
  set z : ℂ := c N + t * Complex.I with hz
  have hzre : z.re = c N := by simp [hz]
  have hzim : z.im = t := by simp [hz]
  have hz0 : z ≠ 0 := fun e ↦ hc0 (by rw [← hzre, e, Complex.zero_re])
  have hzx : z ≠ x := fun e ↦ hcx (by rw [← hzre, e, Complex.ofReal_re])
  have := norm_hilbert_integrand_le hA (hgb z) hk (hlow z (by rwa [hzre])) hz0 hzx
  rwa [hzim] at this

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
  set c₂ : ℕ → ℝ := fun N ↦ l N + s with hc₂
  set c₁ : ℕ → ℝ := fun N ↦ l (-N) - s with hc₁
  have htop : Tendsto c₂ atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_atTop_of_gap hδ hgap).comp tendsto_natCast_atTop_atTop)
  have hbot : Tendsto c₁ atTop atBot :=
    tendsto_atBot_add_const_right _ _ ((tendsto_atBot_of_gap hδ hgap).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  -- the lines avoid the zeros, `x` and `0`
  have hgap' : ∀ n, l n + s + s ≤ l (n + 1) := fun n ↦ by linarith [hgap n]
  have hd2 : ∀ (N : ℕ) (n : ℤ), s ≤ |c₂ N - l n| := fun N n ↦
    le_abs_line_sub h.strictMono le_rfl hgap' _ _
  have hd1 : ∀ (N : ℕ) (n : ℤ), s ≤ |c₁ N - l n| := by
    intro N n
    have : s ≤ |l (-N - 1) + s - l n| := le_abs_line_sub h.strictMono le_rfl hgap' _ _
    have hg := hgap (-N - 1)
    rw [sub_add_cancel] at hg
    simp only [hc₁]
    rcases le_or_gt (-(N : ℤ)) n with hn | hn
    · have := h.strictMono.monotone hn
      exact le_trans (by linarith) (neg_le_abs _)
    · have := h.strictMono.monotone (show n ≤ -N - 1 by omega)
      exact le_trans (by linarith) (le_abs_self _)
  have hne : ∀ c y : ℝ, (∀ n, 2 * s ≤ |y - l n|) → (∃ n, |c - l n| = s) → c ≠ y := by
    rintro c y hy ⟨n, hn⟩ rfl
    linarith [hy n]
  have h00 : ∀ n, 2 * s ≤ |0 - l n| := fun n ↦ by rw [zero_sub, abs_neg]; exact h0 n
  have hxs : ∀ n, 2 * s ≤ |x - l n| := fun n ↦ hsd.trans (hxd n)
  have he2 : ∀ N : ℕ, ∃ n, |c₂ N - l n| = s := fun N ↦
    ⟨N, by simp only [hc₂]; rw [add_sub_cancel_left, abs_of_pos hs]⟩
  have he1 : ∀ N : ℕ, ∃ n, |c₁ N - l n| = s := fun N ↦
    ⟨-N, by simp only [hc₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs]⟩
  have hz2 := h.tendsto_integral_line hA hgb (x := x) hs (tendsto_abs_atTop_atTop.comp htop)
    fun N ↦ ⟨hne _ 0 h00 (he2 N), hne _ x hxs (he2 N), hd2 N⟩
  have hz1 := h.tendsto_integral_line hA hgb (x := x) hs (tendsto_abs_atBot_atTop.comp hbot)
    fun N ↦ ⟨hne _ 0 h00 (he1 N), hne _ x hxs (he1 N), hd1 N⟩
  -- the residue theorem between the two lines
  set G : ℂ → ℂ := fun z ↦ g z * (1 / (x - z) + 1 / z) / S z with hG
  obtain ⟨D, hdecay⟩ := h.exists_norm_integrand_le hA hgb x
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
  simpa [hG] using this

/-- **The Hilbert transform of a trace**: for `f ∈ B¹_π` the limit (16) is
`f(x)/S(x) - f(0)/S(0)`. -/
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
    obtain ⟨k, hk, hSβ⟩ := h.exists_le_norm_ofReal hd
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
      (hSβ β (hBd β hβ))
    refine mul_le_mul_of_nonneg_left ?_ hMf0
    rw [abs_le]
    constructor <;> linarith [(hg m).2]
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
