/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Necessity.Density
public import OrtegaCerdaSeip.Beurling.WeakLimits

/-!
# M19 — Theorem 2, sufficiency

See `blueprint/M19_SamplingSufficiency.md`, §§1–2.

Paper, p. 413: the sufficiency half of Theorem 2 is omitted there ("in essence identical to
Beurling's proof [B]").  The source is Beurling, *Collected Works* vol. 2, Ch. IV: Theorem 5
(p. 346), "first assume `l.u.d.(Λ) > a/π`" (by Jensen's formula, a function of type `a` that
vanishes on a set of lower density `> a/π` vanishes identically), and the converse half of
Theorem 3 (p. 345: if every weak limit of translates is a uniqueness set, `Λ` is sampling).

* **Theorem 1.1** (`eq_zero_of_dense_zeros`).  Let `g ∈ 𝓑_τ` vanish on `Λ₀`, where every rectangle
  `rect t r A` with `r ≥ r₀` contains at least `d r` points of `Λ₀`, `d > τ/π`.  Then `g ≡ 0`.
  If not, there is `x ∈ ℝ` with `g(x) ≠ 0` (identity theorem, `eq_zero_of_forall_real_eq_zero`).
  Normalise `g(x) = 1`.  Jensen's formula on `D̄(x, R)` (M11, `MemBernstein.sum_log_div_le`) bounds
  `Σ_{u ∈ Λ₀ ∩ D̄(x,R)} log(R/|x − u|)` by `log M + 2τR/π`.  Geometric layering
  (`card_filter_mul_neg_log_le`, `mul_sum_card_filter_le_sum_log`) bounds it below by
  `log(1/q) Σ_{k<N} #(Λ₀ ∩ D̄(x, R q^{k+1}))`, and each disc contains a rectangle of width
  `2(R q^{k+1} − A)` (`rect_subset_closedBall`, `le_card_filter_of_count`).  With
  `q = 1 − (d − τ/π)/(4d)` and `q^N < 1 − q`, the lower bound is `(d + τ/π) R − O(1)`, which beats
  `2τR/π + O(1)` as `R → ∞`.
* **Lemma 2.1** (`exists_ofReal_mul_le_encard_of_lt_lowerDensity`).  `D⁻(Λ) > θ` gives `A > 0`,
  `d > θ` and `r₀` with `d r ≤ #(Λ ∩ rect t r A)` for all `t` and all `r ≥ r₀`.
* `exists_ofReal_mul_le_encard_of_sub`: a loss in the width, `d₁ (r − w) ≤ #(…)`, is absorbed by
  any smaller `d < d₁` (the step after M16, Corollary 5.2, in Theorem 2.2).
* **Theorem 2.2** (`theorem2_sufficiency`).  If `Λ' ⊆ Λ` is separated and `D⁻(Λ') > τ/π`, then
  `Λ` is sampling for `𝓑_τ`.  It suffices that `Λ'` is sampling.  If not, M16 gives normalised
  witnesses `f_m` for the constants `m + 1`, translated so that `|f_m(0)| ≥ 1/2`
  (`exists_witness_zero_of_not_isSamplingConst`), and their limit along the ultrafilter
  `hyperfilter ℕ` is some `g ∈ 𝓑_τ` with `|g(0)| ≥ 1/2` vanishing on the limit set `Λ*` of the
  translates `Λ' − x_m` (`exists_memBernstein_eq_zero_on_ulimSet`).  Lemma 2.1 for `Λ'` passes to
  the translates (`encard_translate_inter_rect`) and to `Λ*` (M16, Corollary 5.2,
  `ofReal_mul_le_encard_inter_rect_ulimSet`), so Theorem 1.1 gives `g ≡ 0`: a contradiction.

The counting property is always stated as
`∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Elementary lemmas -/

/-- An entire function vanishing on `ℝ` vanishes identically (identity theorem). -/
theorem eq_zero_of_forall_real_eq_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, g x = 0) (z : ℂ) : g z = 0 := by
  have han : AnalyticOnNhd ℂ g univ := fun w _ ↦ hg.analyticAt w
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Complex.continuous_ofReal.tendsto (0 : ℝ)
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.2 ht
  have hfr : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 :=
    ht.frequently (Frequently.of_forall fun t ↦ h t)
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) hfr
    (mem_univ z)

/-- The zeros of an entire function `f ≢ 0` in a closed disc form a finite set. -/
theorem finite_inter_closedBall_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {Λ₀ : Set ℂ} (h0 : ∀ w ∈ Λ₀, f w = 0) (z : ℂ) (R : ℝ) :
    (Λ₀ ∩ closedBall z R).Finite := by
  have hfa : AnalyticOnNhd ℂ f (closedBall z R) := fun w _ ↦ hf.analyticAt w
  refine ((MeromorphicOn.divisor f (closedBall z R)).finiteSupport
    (isCompact_closedBall z R)).subset fun w hw ↦ ?_
  have h1 := one_le_divisor_of_eq_zero hf hfc (h0 w hw.1) hfa hw.2
  rw [Function.mem_support]
  intro h
  rw [h] at h1
  exact absurd h1 (by norm_num)

/-- The rectangle `{|Re z − x| < ρ − A, |Im z| < A}` lies in the closed disc `D̄(x, ρ)`. -/
theorem rect_subset_closedBall (x ρ A : ℝ) :
    rect (x - (ρ - A)) (2 * (ρ - A)) A ⊆ closedBall (x : ℂ) ρ := by
  rintro z ⟨h1, h2, h3⟩
  rw [mem_closedBall, dist_eq_norm]
  have h4 := Complex.norm_le_abs_re_add_abs_im (z - x)
  rw [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at h4
  have h5 : |z.re - x| < ρ - A := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  linarith

/-- `ofReal a ≤ n` in `ℝ≥0∞` gives `a ≤ n` in `ℝ`. -/
theorem le_natCast_of_ofReal_le {a : ℝ} {n : ℕ} (h : ENNReal.ofReal a ≤ ((n : ℕ∞) : ℝ≥0∞)) :
    a ≤ n := by
  rw [show ((n : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal n by simp] at h
  rcases ENNReal.ofReal_le_ofReal_iff'.1 h with h | h
  · exact h
  · exact h.trans (Nat.cast_nonneg n)

/-! ## Geometric layering of Jensen's sum -/

/-- **Layering of `log(R/ρ)`**: for `0 < q < 1` and `0 < ρ ≤ R`,
`#{k < N : ρ ≤ R q^{k+1}} · log(1/q) ≤ log(R/ρ)`. -/
theorem card_filter_mul_neg_log_le {q R ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hρ : 0 < ρ)
    (hρR : ρ ≤ R) (N : ℕ) :
    (((Finset.range N).filter fun k ↦ ρ ≤ R * q ^ (k + 1)).card : ℝ) * (-Real.log q) ≤
      Real.log (R / ρ) := by
  have hL : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hR : 0 < R := hρ.trans_le hρR
  have hlog : 0 ≤ Real.log (R / ρ) := Real.log_nonneg ((one_le_div hρ).2 hρR)
  set y := Real.log (R / ρ) / (-Real.log q) with hy
  have hsub : ((Finset.range N).filter fun k ↦ ρ ≤ R * q ^ (k + 1)) ⊆ Finset.range ⌊y⌋₊ := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_range, Nat.lt_iff_add_one_le]
    apply Nat.le_floor
    rw [hy, le_div_iff₀ hL]
    have h1 := Real.log_le_log hρ hk.2
    rw [Real.log_mul hR.ne' (pow_ne_zero _ hq0.ne'), Real.log_pow] at h1
    rw [Real.log_div hR.ne' hρ.ne']
    push_cast at h1 ⊢
    linarith
  calc (((Finset.range N).filter fun k ↦ ρ ≤ R * q ^ (k + 1)).card : ℝ) * (-Real.log q)
      ≤ (⌊y⌋₊ : ℝ) * (-Real.log q) := by
        gcongr
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range _).le
    _ ≤ y * (-Real.log q) := by
        gcongr
        exact Nat.floor_le (div_nonneg hlog hL.le)
    _ = Real.log (R / ρ) := div_mul_cancel₀ _ hL.ne'

/-- **Layering of Jensen's sum**: for a finite set `Z` of points with `0 < |c − u| ≤ R`,
`log(1/q) Σ_{k<N} #{u ∈ Z : |c − u| ≤ R q^{k+1}} ≤ Σ_{u ∈ Z} log(R/|c − u|)`. -/
theorem mul_sum_card_filter_le_sum_log {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c : ℂ}
    (Z : Finset ℂ) (hZ : ∀ u ∈ Z, 0 < ‖c - u‖ ∧ ‖c - u‖ ≤ R) (N : ℕ) :
    (-Real.log q) *
        ∑ k ∈ Finset.range N, ((Z.filter fun u ↦ ‖c - u‖ ≤ R * q ^ (k + 1)).card : ℝ) ≤
      ∑ u ∈ Z, Real.log (R / ‖c - u‖) := by
  have hswap : ∑ k ∈ Finset.range N, (Z.filter fun u ↦ ‖c - u‖ ≤ R * q ^ (k + 1)).card =
      ∑ u ∈ Z, ((Finset.range N).filter fun k ↦ ‖c - u‖ ≤ R * q ^ (k + 1)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hswap' : ∑ k ∈ Finset.range N, ((Z.filter fun u ↦ ‖c - u‖ ≤ R * q ^ (k + 1)).card : ℝ) =
      ∑ u ∈ Z, (((Finset.range N).filter fun k ↦ ‖c - u‖ ≤ R * q ^ (k + 1)).card : ℝ) := by
    exact_mod_cast hswap
  rw [hswap', Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  rw [mul_comm]
  exact card_filter_mul_neg_log_le hq0 hq1 (hZ u hu).1 (hZ u hu).2 N

/-- **The counting hypothesis on the disc `D̄(x, ρ)`**: the rectangle of width `2(ρ − A)` and height
`2A` centred at `x` lies in `D̄(x, ρ)`, so `2d(ρ − A) ≤ #(Λ₀ ∩ D̄(x, ρ))`; the count is taken in a
finite set `Z ⊇ Λ₀ ∩ D̄(x, ρ)`. -/
theorem le_card_filter_of_count {Λ₀ : Set ℂ} {A d r₀ : ℝ}
    (hcount : ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ₀ ∩ rect t r A).encard : ℝ≥0∞))
    {x ρ : ℝ} (hρ : r₀ ≤ 2 * (ρ - A)) (Z : Finset ℂ) (hZ : Λ₀ ∩ closedBall (x : ℂ) ρ ⊆ Z) :
    2 * d * (ρ - A) ≤ ((Z.filter fun u ↦ ‖(x : ℂ) - u‖ ≤ ρ).card : ℝ) := by
  have h1 := hcount (x - (ρ - A)) (2 * (ρ - A)) hρ
  have hsub : Λ₀ ∩ rect (x - (ρ - A)) (2 * (ρ - A)) A ⊆
      ↑(Z.filter fun u ↦ ‖(x : ℂ) - u‖ ≤ ρ) := by
    rintro w ⟨hw, hwr⟩
    have hwB := rect_subset_closedBall x ρ A hwr
    rw [Finset.coe_filter]
    refine ⟨hZ ⟨hw, hwB⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hwB
    exact hwB
  have h2 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  have h3 : ENNReal.ofReal (d * (2 * (ρ - A))) ≤
      (((Z.filter fun u ↦ ‖(x : ℂ) - u‖ ≤ ρ).card : ℕ∞) : ℝ≥0∞) :=
    h1.trans (by exact_mod_cast h2)
  have := le_natCast_of_ofReal_le h3
  linarith

/-! ## Theorem 1.1 -/

/-- The key inequality in `eq_zero_of_dense_zeros`: for `R ≥ (A + |r₀|)/q^N`, Jensen's formula
(`sum_log_div_le`) combined with the layer-cake count over the radii `R q^{k+1}` gives
`(d − θ) R ≤ log M + 2 d A N L`, where `θ = τ/π`, `L = −log q` and `S = Σ_{k<N} q^{k+1}`. -/
private theorem dense_zeros_key {τ : ℝ} (hτ : 0 ≤ τ) {f : ℂ → ℂ} (hf : MemBernstein τ f) {x : ℝ}
    (hfx : f x = 1) {Λ₀ : Set ℂ} (hf0 : ∀ w ∈ Λ₀, f w = 0) {M : ℝ} (hM : ∀ y : ℝ, ‖f y‖ ≤ M)
    {A d r₀ θ ε q L S : ℝ} {N : ℕ} (hA : 0 < A)
    (hcount : ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ₀ ∩ rect t r A).encard : ℝ≥0∞))
    (hθdef : θ = τ / Real.pi) (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hL : ε ≤ L)
    (hLdef : L = -Real.log q) (hSdef : S = ∑ k ∈ Finset.range N, q ^ (k + 1))
    (hdLS : (d + θ) / 2 ≤ d * (L * S))
    {R : ℝ} (hR : (A + |r₀|) / q ^ N ≤ R) :
    (d - θ) * R ≤ Real.log M + 2 * d * A * N * L := by
  have hqN : 0 < q ^ N := pow_pos hq0 N
  have hRq : A + |r₀| ≤ R * q ^ N := (div_le_iff₀ hqN).1 hR
  have hR0 : 0 < R := by
    have : 0 < R * q ^ N := by linarith [abs_nonneg r₀]
    exact (pos_iff_pos_of_mul_pos this).2 hqN
  have hfin := finite_inter_closedBall_of_eq_zero hf.1 (c := (x : ℂ))
    (by rw [hfx]; exact one_ne_zero) hf0 (x : ℂ) R
  set Z := hfin.toFinset with hZdef
  have hmemZ : ∀ u ∈ Z, u ∈ Λ₀ ∧ ‖(x : ℂ) - u‖ ≤ R := by
    intro u hu
    rw [hZdef, Set.Finite.mem_toFinset] at hu
    refine ⟨hu.1, ?_⟩
    have := hu.2
    rwa [mem_closedBall, dist_eq_norm, norm_sub_rev] at this
  have hZ : ∀ u ∈ Z, f u = 0 ∧ ‖(x : ℂ) - u‖ ≤ R :=
    fun u hu ↦ ⟨hf0 u (hmemZ u hu).1, (hmemZ u hu).2⟩
  have hZpos : ∀ u ∈ Z, 0 < ‖(x : ℂ) - u‖ ∧ ‖(x : ℂ) - u‖ ≤ R := by
    intro u hu
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_), (hmemZ u hu).2⟩
    have := (hZ u hu).1
    rw [← h, hfx] at this
    exact one_ne_zero this
  have hJ := hf.sum_log_div_le hτ hM hfx hR0 Z hZ
  have hlay := mul_sum_card_filter_le_sum_log hq0 hq1 Z hZpos N
  have hcnt : ∀ k ∈ Finset.range N, 2 * d * (R * q ^ (k + 1) - A) ≤
      ((Z.filter fun u ↦ ‖(x : ℂ) - u‖ ≤ R * q ^ (k + 1)).card : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hpow1 : q ^ (k + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hpowN : q ^ N ≤ q ^ (k + 1) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hρR : R * q ^ (k + 1) ≤ R := by nlinarith
    have hρN : R * q ^ N ≤ R * q ^ (k + 1) := mul_le_mul_of_nonneg_left hpowN hR0.le
    refine le_card_filter_of_count hcount ?_ Z fun w hw ↦ ?_
    · linarith [le_abs_self r₀, abs_nonneg r₀]
    · rw [hZdef, Set.Finite.coe_toFinset]
      exact ⟨hw.1, closedBall_subset_closedBall hρR hw.2⟩
  have hsum : 2 * d * (R * S) - 2 * d * A * N ≤
      ∑ k ∈ Finset.range N, ((Z.filter fun u ↦ ‖(x : ℂ) - u‖ ≤ R * q ^ (k + 1)).card : ℝ) := by
    calc 2 * d * (R * S) - 2 * d * A * N
        = ∑ k ∈ Finset.range N, 2 * d * (R * q ^ (k + 1) - A) := by
          rw [hSdef, Finset.mul_sum, Finset.mul_sum]
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum hcnt
  have hmain : L * (2 * d * (R * S) - 2 * d * A * N) ≤ Real.log M + 2 * τ * R / Real.pi := by
    have h := mul_le_mul_of_nonneg_left hsum (hε0.le.trans hL)
    rw [hLdef] at h ⊢
    exact h.trans (hlay.trans hJ)
  have hτR : 2 * τ * R / Real.pi = 2 * θ * R := by rw [hθdef]; ring
  rw [hτR] at hmain
  have hRdLS : R * ((d + θ) / 2) ≤ R * (d * (L * S)) := mul_le_mul_of_nonneg_left hdLS hR0.le
  nlinarith

/-- **Uniqueness sets of large lower density** (Beurling, Ch. IV, Thm 5, p. 346; M19, Theorem 1.1).
If `g ∈ 𝓑_τ` vanishes on `Λ₀`, and every rectangle `rect t r A` with `r ≥ r₀` contains at least
`d r` points of `Λ₀`, with `d > τ/π`, then `g ≡ 0`. -/
theorem eq_zero_of_dense_zeros {τ : ℝ} (hτ : 0 ≤ τ) {g : ℂ → ℂ} (hg : MemBernstein τ g)
    {Λ₀ : Set ℂ} (h0 : ∀ w ∈ Λ₀, g w = 0) {A d r₀ : ℝ} (hA : 0 < A) (hd : τ / Real.pi < d)
    (hcount : ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ₀ ∩ rect t r A).encard : ℝ≥0∞)) :
    ∀ z, g z = 0 := by
  by_contra hne
  push Not at hne
  -- a real point where `g ≠ 0`; normalise `f(x) = 1`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, g x ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := hne
    exact hz (eq_zero_of_forall_real_eq_zero hg.1 h z)
  set f : ℂ → ℂ := fun z ↦ (g x)⁻¹ * g z
  have hf : MemBernstein τ f := hg.const_mul _
  have hfx : f x = 1 := inv_mul_cancel₀ hx
  have hf0 : ∀ w ∈ Λ₀, f w = 0 := fun w hw ↦ by simp [f, h0 w hw]
  obtain ⟨M, hM⟩ := hf.2.2
  -- parameters: `θ = τ/π`, `ε = (d − θ)/(4d)`, `q = 1 − ε`, `q^N < ε`, `L = log(1/q) ≥ ε`
  set θ := τ / Real.pi with hθdef
  have hθ : 0 ≤ θ := div_nonneg hτ Real.pi_pos.le
  have hd0 : 0 < d := hθ.trans_lt hd
  set ε := (d - θ) / (4 * d) with hεdef
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hε4 : 4 * d * ε = d - θ := by rw [hεdef]; field_simp
  have hε1 : ε < 1 := by nlinarith
  set q := 1 - ε with hqdef
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε0 hq1
  set L := -Real.log q
  have hL : ε ≤ L := by have := Real.log_le_sub_one_of_pos hq0; linarith
  set S := ∑ k ∈ Finset.range N, q ^ (k + 1) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by positivity
  have hgeom : ε * S = q * (1 - q ^ N) := by
    have h := geom_sum_mul_neg q N
    have : S = q * ∑ k ∈ Finset.range N, q ^ k := by
      rw [hSdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ pow_succ' q k
    rw [this, ← h, hqdef]
    ring
  -- `d L S ≥ d q (1 − q^N) ≥ d (1 − 2ε) = (d + θ)/2`
  have hdLS : (d + θ) / 2 ≤ d * (L * S) := by
    have h1 : ε * S ≤ L * S := mul_le_mul_of_nonneg_right hL hS0
    have h2 : (1 - ε) * (1 - ε) ≤ q * (1 - q ^ N) := by
      rw [hqdef]
      exact mul_le_mul_of_nonneg_left (by linarith) hq0.le
    have h3 : (d + θ) / 2 ≤ d * ((1 - ε) * (1 - ε)) := by nlinarith
    calc (d + θ) / 2 ≤ d * ((1 - ε) * (1 - ε)) := h3
      _ ≤ d * (L * S) := by
        apply mul_le_mul_of_nonneg_left _ hd0.le
        rw [← hgeom] at h2
        linarith
  -- the key inequality `(d − θ) R ≤ log M + 2 d A N L` for large `R`
  have key : ∀ R : ℝ, (A + |r₀|) / q ^ N ≤ R →
      (d - θ) * R ≤ Real.log M + 2 * d * A * N * L := fun R hR ↦
    dense_zeros_key hτ hf hfx hf0 hM hA hcount hθdef hq0 hq1 hε0 hL rfl hSdef hdLS hR
  -- contradiction for `R` large
  set B := Real.log M + 2 * d * A * N * L
  have hdθ : 0 < d - θ := by linarith
  have h1 := key (max ((A + |r₀|) / q ^ N) (B / (d - θ) + 1)) (le_max_left _ _)
  have h2 : (d - θ) * (B / (d - θ) + 1) ≤ (d - θ) * max ((A + |r₀|) / q ^ N) (B / (d - θ) + 1) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hdθ.le
  rw [mul_add, mul_div_cancel₀ _ hdθ.ne', mul_one] at h2
  linarith

/-! ## Lemma 2.1: from `D⁻(Λ) > θ` to the counting property -/

/-- **Lemma 2.1.** If `D⁻(Λ) > θ`, then there are `A > 0`, `d > θ` and `r₀` such that every
rectangle `rect t r A` with `r ≥ r₀` contains at least `d r` points of `Λ`. -/
theorem exists_ofReal_mul_le_encard_of_lt_lowerDensity {θ : ℝ} {Λ : Set ℂ}
    (h : ENNReal.ofReal θ < lowerDensity Λ) :
    ∃ A d r₀ : ℝ, 0 < A ∧ θ < d ∧
      ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞) := by
  obtain ⟨A, hA⟩ := lt_iSup_iff.1 h
  have hA0 : 0 < A := by
    by_contra hA0
    push Not at hA0
    have hempty : ∀ t r : ℝ, rect t r A = ∅ := fun t r ↦
      eq_empty_of_forall_notMem fun z hz ↦ by linarith [hz.2.2, abs_nonneg z.im]
    have h0 : (fun r : ℝ ↦ nMinus Λ A r / ENNReal.ofReal r) = fun _ ↦ 0 := by
      funext r
      simp [nMinus, hempty]
    rw [h0, liminf_const] at hA
    exact not_lt_zero hA
  obtain ⟨d, -, hθd, hdlt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hA
  have hd0 : 0 < d := ENNReal.ofReal_pos.1 (zero_le.trans_lt hθd)
  have hθd' : θ < d := ((ENNReal.ofReal_lt_ofReal_iff hd0).1 hθd)
  obtain ⟨r₁, hr₁⟩ :=
    eventually_atTop.1 ((eventually_lt_of_lt_liminf hdlt).and (eventually_gt_atTop 0))
  refine ⟨A, d, r₁, hA0, hθd', fun t r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hr₁ r hr
  have h3 : nMinus Λ A r ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞) :=
    iInf_le (fun t ↦ ((Λ ∩ rect t r A).encard : ℝ≥0∞)) t
  rw [ENNReal.ofReal_mul hd0.le]
  have h4 := (ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using h2))
    (Or.inl ENNReal.ofReal_ne_top)).1 h1
  exact h4.le.trans h3

/-- **Weakening of the counting property**: a loss `w` in the width is absorbed by any smaller
density `d < d₁` (as after M16, Corollary 5.2). -/
theorem exists_ofReal_mul_le_encard_of_sub {Λ : Set ℂ} {A d₁ r₁ w : ℝ}
    (h : ∀ t : ℝ, ∀ r ≥ r₁, ENNReal.ofReal (d₁ * (r - w)) ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞))
    {d : ℝ} (hd : d < d₁) :
    ∃ r₀ : ℝ, ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞) := by
  refine ⟨max r₁ (d₁ * w / (d₁ - d)), fun t r hr ↦ (ENNReal.ofReal_le_ofReal ?_).trans
    (h t r (le_of_max_le_left hr))⟩
  have h1 : d₁ * w / (d₁ - d) ≤ r := le_of_max_le_right hr
  rw [div_le_iff₀ (by linarith)] at h1
  linarith

/-! ## Theorem 2.2: Theorem 2, sufficiency -/

/-- **Theorem 2, sufficiency** (p. 413, omitted in the paper; Beurling, Ch. IV, Theorems 3 and 5;
M19, Theorem 2.2).  If `Λ` contains a separated subsequence `Λ'` with `D⁻(Λ') > τ/π`, then `Λ` is a
sampling sequence for `𝓑_τ`.

If `Λ'` is not sampling, for every `m` there is a normalised witness `f_m` for the constant `m + 1`,
translated so that `|f_m(0)| ≥ 1/2` (M16, `exists_witness_zero_of_not_isSamplingConst`).  Along a
free ultrafilter on `ℕ` the `f_m` converge to `g ∈ 𝓑_τ` with `|g(0)| ≥ 1/2` that vanishes on the
weak limit `Λ*` of the translates `Λ' − x_m` (M16, `exists_memBernstein_eq_zero_on_ulimSet`).  The
counting property of `Λ'` (Lemma 2.1) passes to the translates and then to `Λ*` (M16,
Corollary 5.2), so `g ≡ 0` by Theorem 1.1: a contradiction. -/
theorem theorem2_sufficiency {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) {Λ' : Set ℂ} (hsub : Λ' ⊆ Λ)
    (hsep : IsSeparated Λ') (hd : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ') :
    IsSampling τ Λ := by
  -- it suffices to show that `Λ'` is sampling
  suffices h : IsSampling τ Λ' by
    obtain ⟨C, hC⟩ := h
    refine ⟨C, fun f hf ↦ (hC f hf).trans ?_⟩
    gcongr
    exact iSup_const_mono (@hsub _)
  by_contra hns
  have hns' : ∀ C, ¬ IsSamplingConst τ Λ' C := fun C hC ↦ hns ⟨C, hC⟩
  -- normalised witnesses for the constants `m + 1`, translated to `0`
  choose F x hF hF1 hF0 hFs using fun m : ℕ ↦
    exists_witness_zero_of_not_isSamplingConst hτ.le (C := (m : ℝ≥0) + 1) (by positivity)
      (hns' _)
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hsmall : ∀ η > 0, ∀ᶠ m in (𝒰 : Filter ℕ), ∀ w ∈ (· - (x m : ℂ)) '' Λ',
      ‖F m w‖ * Real.exp (-τ * |w.im|) ≤ η := by
    intro η hη
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / η)
    have hev : ∀ᶠ m : ℕ in atTop, (2 : ℝ) / ((m : ℝ) + 1) ≤ η := by
      refine eventually_atTop.2 ⟨m₀, fun m hm ↦ ?_⟩
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at hm₀
      have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    filter_upwards [hev.filter_mono Nat.hyperfilter_le_atTop] with m hm w hw
    have h1 := hFs m w hw
    push_cast at h1
    exact h1.trans hm
  -- the limit function
  obtain ⟨g, hg, -, hg0, h0⟩ := exists_memBernstein_eq_zero_on_ulimSet (𝒰 := 𝒰)
    (Λ := fun m ↦ (· - (x m : ℂ)) '' Λ') hτ.le (τi := fun _ ↦ τ) (T := τ)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) tendsto_const_nhds hF hF1 hF0 hsmall
  -- the counting property of `Λ'`, of its translates, and of the limit set
  obtain ⟨s, hs, hE⟩ := hsep.exists_isESep
  obtain ⟨A₁, d₁, r₁, hA₁, hd₁, hc⟩ := exists_ofReal_mul_le_encard_of_lt_lowerDensity hd
  have hθ : 0 ≤ τ / Real.pi := (div_pos hτ Real.pi_pos).le
  have hcount : ∀ m : ℕ, ∀ t : ℝ, ∀ r ≥ r₁, ENNReal.ofReal (d₁ * r) ≤
      (((· - (x m : ℂ)) '' Λ' ∩ rect t r A₁).encard : ℝ≥0∞) := by
    intro m t r hr
    rw [encard_translate_inter_rect]
    exact hc (t + x m) r hr
  have hlim := ofReal_mul_le_encard_inter_rect_ulimSet (𝒰 := 𝒰)
    (Λ := fun m ↦ (· - (x m : ℂ)) '' Λ') hs (fun m ↦ hE.translate (x m)) (by linarith) hcount
  obtain ⟨r₀, hr₀⟩ := exists_ofReal_mul_le_encard_of_sub (w := 1) hlim
    (d := (τ / Real.pi + d₁) / 2) (by linarith)
  have hz := eq_zero_of_dense_zeros hτ.le hg h0 (by linarith) (by linarith) hr₀ 0
  rw [hz, norm_zero] at hg0
  norm_num at hg0

end OCS
