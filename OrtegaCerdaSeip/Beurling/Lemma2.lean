/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Beurling.Stability
public import OrtegaCerdaSeip.Necessity.Density

/-!
# M18 — Beurling's Lemma 2 for complex sequences

A. Beurling, *Collected Works* vol. 2, Ch. V §1 (pp. 351–354), Lemmas 1, 3, 4, 5; paper, p. 403.
The paper applies Beurling's Lemma 2 (his Lemma 5) to complex sequences without proof.

* `IsInterpolatingWithConst.isSamplingConst_of_unique`: an interpolating uniqueness set is
  sampling.
* `IsInterpolatingWithConst.exists_ne_zero`: an interpolating set is **not** a uniqueness set.
  Beurling derives "sampling survives the removal of a point" from his density theorem
  (Ch. IV, Thm 5); here it is `IsSampling.diff_singleton` (M17), from the stability theorem.
* `IsInterpolatingWithConst.exists_rho_pos`: `ρ(y, Λ) > 0` for `y ∉ Λ` (Beurling's Lemma 3).
* `beurling_lemma2 : BeurlingLemma2` (Beurling's Lemma 5), by contradiction along an ultrafilter
  weak limit of translates (M16); Beurling's Lemma 4 is `beurling_lemma1` (M09).
* `theorem1_necessity_density`: the necessity of `D⁺(Λ) < τ/π`, unconditionally.

The proofs follow the draft written by referee rv5 (`reviews/rv5_M18_M19.md`) to check the blueprint
`blueprint/M18_Lemma2.md` by writing them out.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

variable {τ : ℝ}

/-- Dividing out a zero: `dslope φ y = (φ − φ(y))/(z − y)` stays in `𝓑_τ`. -/
theorem MemBernstein.dslope_mem (hτ : 0 ≤ τ) {φ : ℂ → ℂ} (hφ : MemBernstein τ φ) (y : ℂ) :
    MemBernstein τ (dslope φ y) := by
  have hd : Differentiable ℂ (dslope φ y) :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2
      hφ.1.differentiableOn)
  obtain ⟨M, hM0, hM⟩ := hφ.exists_bound
  obtain ⟨C, hC⟩ := (isCompact_closedBall y 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hexp : ∀ z : ℂ, 1 ≤ Real.exp (τ * |z.im|) := fun z ↦ Real.one_le_exp (by positivity)
  refine memBernstein_of_norm_le hd hτ (M := max (M + ‖φ y‖) C) fun z ↦ ?_
  by_cases hz : ‖z - y‖ ≤ 1
  · calc ‖dslope φ y z‖ ≤ C := hC z (by simpa [dist_eq_norm] using hz)
      _ ≤ max (M + ‖φ y‖) C := le_max_right _ _
      _ ≤ max (M + ‖φ y‖) C * Real.exp (τ * |z.im|) :=
          le_mul_of_one_le_right ((add_nonneg hM0 (norm_nonneg _)).trans (le_max_left _ _))
            (hexp z)
  · push Not at hz
    have hne : z ≠ y := by rintro rfl; simp at hz; linarith
    rw [dslope_of_ne _ hne, slope_def_field, norm_div]
    have h1 : ‖φ z - φ y‖ ≤ (M + ‖φ y‖) * Real.exp (τ * |z.im|) := by
      calc ‖φ z - φ y‖ ≤ ‖φ z‖ + ‖φ y‖ := norm_sub_le _ _
        _ ≤ M * Real.exp (τ * |z.im|) + ‖φ y‖ * Real.exp (τ * |z.im|) := by
            gcongr
            · exact hφ.norm_le hτ hM z
            · exact le_mul_of_one_le_right (norm_nonneg _) (hexp z)
        _ = _ := by ring
    calc ‖φ z - φ y‖ / ‖z - y‖ ≤ ‖φ z - φ y‖ := div_le_self (norm_nonneg _) hz.le
      _ ≤ (M + ‖φ y‖) * Real.exp (τ * |z.im|) := h1
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-! ### §1. Interpolating sets are not uniqueness sets -/

variable {K : ℝ} {Λ : Set ℂ}

/-- An interpolating uniqueness set is sampling (M18 Lemma 1.1): `f` is the interpolant of its
own values. -/
theorem IsInterpolatingWithConst.isSamplingConst_of_unique (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K)
    (hu : ∀ g, MemBernstein τ g → (∀ w ∈ Λ, g w = 0) → ∀ z, g z = 0) :
    IsSamplingConst τ Λ K.toNNReal := by
  intro f hf
  set B := ⨆ w ∈ Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))
  have hBtop : B ≠ ⊤ := ne_top_of_le_ne_top (hf.iSup_ne_top hτ)
    (iSup₂_le fun w _ ↦ le_iSup (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) w)
  have hle : ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B.toReal := fun w hw ↦
    (ENNReal.ofReal_le_iff_le_toReal hBtop).1
      (le_iSup₂ (f := fun w (_ : w ∈ Λ) ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))) w hw)
  obtain ⟨g, hg, hgf, hgb⟩ := h f B.toReal hle
  have hfg : ∀ z, f z = g z := fun z ↦
    sub_eq_zero.1 (hu (f - g) (hf.sub hg) (fun w hw ↦ by simp [hgf w hw]) z)
  rw [hf.iSup_eq hτ]
  calc ⨆ x : ℝ, ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal (K * B.toReal) :=
        iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (by rw [hfg]; exact hgb x)
    _ = K.toNNReal * B := by
        rw [ENNReal.ofReal_mul h.nonneg, ENNReal.ofReal_toReal hBtop]; rfl

theorem IsInterpolatingWithConst.exists_ne_zero (hτ : 0 < τ) (h : IsInterpolatingWithConst τ Λ K) :
    ∃ φ, MemBernstein τ φ ∧ (∀ w ∈ Λ, φ w = 0) ∧ ∃ z, φ z ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  rcases Λ.eq_empty_or_nonempty with he | ⟨w₁, hw₁⟩
  · exact one_ne_zero (hcon (fun _ ↦ 1) (memBernstein_const 1 hτ.le) (by simp [he]) 0)
  have hS : IsSampling τ Λ := ⟨_, h.isSamplingConst_of_unique hτ.le hcon⟩
  obtain ⟨C, hC⟩ := IsSampling.diff_singleton hτ (h.isSeparated hτ.le) hS w₁
  obtain ⟨φ₁, hφ₁, hφ₁a, -⟩ := h (fun z ↦ if z = w₁ then (Real.exp (τ * |w₁.im|) : ℂ) else 0) 1
    (by
      intro w _
      split_ifs with hw'
      · subst hw'
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        simp
      · simp)
  have h0 := IsSamplingConst.eq_zero_of_eq_zero_on hC hφ₁
    (fun w hw ↦ by
      rw [hφ₁a w hw.1]
      simp [show w ≠ w₁ from hw.2]) w₁
  rw [hφ₁a w₁ hw₁] at h0
  simp at h0

/-- **`ρ(y, Λ) > 0` for `y ∉ Λ`** (Beurling Ch. V, Lemma 3; M18 Lemma 1.3): a function of `𝓑_τ`
vanishing on `Λ`, bounded by `1` on `ℝ`, and nonzero at `y`. -/
theorem IsInterpolatingWithConst.exists_rho_pos (hτ : 0 < τ) (h : IsInterpolatingWithConst τ Λ K)
    {y : ℂ} (hy : y ∉ Λ) :
    ∃ ψ, MemBernstein τ ψ ∧ (∀ w ∈ Λ, ψ w = 0) ∧ (∀ x : ℝ, ‖ψ x‖ ≤ 1) ∧ ψ y ≠ 0 := by
  obtain ⟨φ, hφ, hφ0, z₀, hz₀⟩ := h.exists_ne_zero hτ
  obtain ⟨p, hp⟩ := hφ.1.analyticAt y
  have hp0 : p ≠ 0 := by
    rintro rfl
    have hev : ∀ᶠ z in 𝓝 y, φ z = 0 := hp.locally_zero_iff.2 rfl
    have han : AnalyticOnNhd ℂ φ univ := fun z _ ↦ hφ.1.analyticAt z
    have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ y) (hev.filter_mono nhdsWithin_le_nhds).frequently
    exact hz₀ (this (mem_univ z₀))
  set ψ₀ := (Function.swap dslope y)^[p.order] φ with hψ₀def
  have hψ₀B : MemBernstein τ ψ₀ := by
    rw [hψ₀def]
    induction p.order with
    | zero => simpa using hφ
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.dslope_mem hτ.le y
  have hψ₀y : ψ₀ y ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp0
  have hψ₀0 : ∀ w ∈ Λ, ψ₀ w = 0 := by
    intro w hw
    have hfac := hp.eq_pow_order_mul_iterate_dslope w
    rw [hφ0 w hw] at hfac
    have hwy : w - y ≠ 0 := sub_ne_zero.2 (fun e ↦ hy (e ▸ hw))
    exact (smul_eq_zero.1 hfac.symm).resolve_left (pow_ne_zero _ hwy)
  obtain ⟨M, hM0, hM⟩ := hψ₀B.exists_bound
  refine ⟨fun z ↦ ((1 / (M + 1) : ℝ) : ℂ) * ψ₀ z, hψ₀B.const_mul _,
    fun w hw ↦ by simp [hψ₀0 w hw], fun x ↦ ?_, mul_ne_zero (by norm_cast; positivity) hψ₀y⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div,
    div_le_one (by positivity)]
  linarith [hM x]

/-! ### §2. Beurling's Lemma 2 (his Lemma 5) -/

/-- First stage of `beurling_lemma2`: if the conclusion fails, there are sequences `Λ' n`
(translated so that the test point is `0`) which are interpolating with the fixed constant
`k ≥ 1`, at distance `≥ δ` from `0`, and for which every `φ` of norm `≤ 1` on `ℝ` vanishing on
`Λ' n` satisfies `‖φ 0‖ < 1/(n+1)`. -/
private theorem lemma2_failure_seq {τ : ℝ} (hτ : 0 < τ) {δ k : ℝ}
    (hcon : ∀ C : ℝ, 0 < C → ∃ (Λ : Set ℂ) (x : ℝ), IsInterpolatingWithConst τ Λ k ∧
      (∀ w ∈ Λ, δ ≤ ‖(x : ℂ) - w‖) ∧ ∀ φ : ℂ → ℂ, MemBernstein τ φ → (∀ w ∈ Λ, φ w = 0) →
        (∀ y : ℝ, ‖φ y‖ ≤ 1) → ‖φ x‖ < C) :
    1 ≤ k ∧ ∃ Λ' : ℕ → Set ℂ, (∀ n, IsInterpolatingWithConst τ (Λ' n) k) ∧
      (∀ n, ∀ w ∈ Λ' n, δ ≤ ‖w - 0‖) ∧
      ∀ n, ∀ φ : ℂ → ℂ, MemBernstein τ φ → (∀ w ∈ Λ' n, φ w = 0) →
        (∀ y : ℝ, ‖φ y‖ ≤ 1) → ‖φ 0‖ < 1 / ((n : ℝ) + 1) := by
  have hn : ∀ n : ℕ, ∃ (Λ : Set ℂ) (x : ℝ), IsInterpolatingWithConst τ Λ k ∧
      (∀ w ∈ Λ, δ ≤ ‖(x : ℂ) - w‖) ∧ ∀ φ : ℂ → ℂ, MemBernstein τ φ → (∀ w ∈ Λ, φ w = 0) →
        (∀ y : ℝ, ‖φ y‖ ≤ 1) → ‖φ x‖ < 1 / ((n : ℝ) + 1) := fun n ↦ hcon _ (by positivity)
  choose Λ x hΛ hx hφ using hn
  -- every `Λ n` is non-empty (`φ = 1`), hence `k ≥ 1`
  have hne : ∀ n, (Λ n).Nonempty := by
    intro n
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have h1 := hφ n (fun _ ↦ 1) (memBernstein_const 1 hτ.le) (by simp [he]) (by simp)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp at h1; rw [one_div] at h2; linarith
  have hk : 1 ≤ k := (hΛ 0).one_le hτ.le (hne 0)
  -- Step 0: translate `x n` to `0`
  set Λ' : ℕ → Set ℂ := fun n ↦ (· - (x n : ℂ)) '' Λ n
  have hΛ' : ∀ n, IsInterpolatingWithConst τ (Λ' n) k := fun n ↦ (hΛ n).translate (x n)
  have hx' : ∀ n, ∀ w ∈ Λ' n, δ ≤ ‖w - 0‖ := by
    rintro n _ ⟨w, hw, rfl⟩
    simpa [norm_sub_rev] using hx n w hw
  have hφ' : ∀ n, ∀ φ : ℂ → ℂ, MemBernstein τ φ → (∀ w ∈ Λ' n, φ w = 0) →
      (∀ y : ℝ, ‖φ y‖ ≤ 1) → ‖φ 0‖ < 1 / ((n : ℝ) + 1) := by
    intro n φ hB h0 h1
    have := hφ n (fun z ↦ φ (z - x n)) (hB.comp_sub_ofReal (x n))
      (fun w hw ↦ h0 _ ⟨w, hw, rfl⟩) (fun y ↦ by simpa using h1 (y - x n))
    simpa using this
  exact ⟨hk, Λ', hΛ', hx', hφ'⟩

/-- Last stage of `beurling_lemma2` (Steps 5–6): a function `ψ ∈ 𝓑_τ`, bounded by `Lb` on `ℝ`
with `ψ 0 ≠ 0`, that is eventually small on the sequences `Λ' n` along an ultrafilter, can be
corrected by an interpolating function of `Λ' n` to contradict `hφ'`. -/
private theorem lemma2_contradiction {τ k : ℝ} (hk : 1 ≤ k) {Λ' : ℕ → Set ℂ}
    (hΛ' : ∀ n, IsInterpolatingWithConst τ (Λ' n) k)
    (hφ' : ∀ n, ∀ φ : ℂ → ℂ, MemBernstein τ φ → (∀ w ∈ Λ' n, φ w = 0) →
      (∀ y : ℝ, ‖φ y‖ ≤ 1) → ‖φ 0‖ < 1 / ((n : ℝ) + 1))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {ψ : ℂ → ℂ} (hψB : MemBernstein τ ψ)
    (hψne : ψ 0 ≠ 0) {Lb : ℝ} (hLb : ∀ x : ℝ, ‖ψ x‖ ≤ Lb) (hLbpos : 0 < Lb)
    (hsmall : ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ Λ' n,
      ‖ψ w‖ * Real.exp (-τ * |w.im|) ≤ η) : False := by
  -- Steps 5–6
  set c₀ := ‖ψ 0‖ / (2 * Lb) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set η := ‖ψ 0‖ / (3 * k) with hηdef
  have hη : 0 < η := by have := norm_pos_iff.2 hψne; positivity
  have hev : ∀ᶠ n : ℕ in (𝒰 : Filter ℕ), 1 / ((n : ℝ) + 1) ≤ c₀ :=
    h𝒰 (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hc₀pos))
  obtain ⟨n, hn1, hn2⟩ := ((hsmall η hη).and hev).exists
  obtain ⟨φn, hφnB, hφn, hφnb⟩ := hΛ' n ψ η hn1
  set χ : ℂ → ℂ := fun z ↦ ((1 / (Lb + k * η) : ℝ) : ℂ) * (ψ z - φn z) with hχ
  have hD : 0 < Lb + k * η := by positivity
  have hχB : MemBernstein τ χ := (hψB.sub hφnB).const_mul _
  have hχ0 : ∀ w ∈ Λ' n, χ w = 0 := fun w hw ↦ by simp [hχ, hφn w hw]
  have hχ1 : ∀ y : ℝ, ‖χ y‖ ≤ 1 := by
    intro t
    have := norm_sub_le (ψ t) (φn t)
    have h1 := hLb t
    have h2 := hφnb t
    simp only [hχ, norm_mul]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, div_le_one hD]
    linarith
  have hlow : c₀ ≤ ‖χ 0‖ := by
    have h2 := hφnb 0
    simp only [ofReal_zero] at h2
    have h3 := norm_sub_norm_le (ψ 0) (φn 0)
    simp only [hχ, norm_mul]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div,
      le_div_iff₀ hD, hc₀, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hψL : ‖ψ 0‖ ≤ Lb := by simpa using hLb 0
    have hkη : k * η = ‖ψ 0‖ / 3 := by rw [hηdef]; field_simp
    rw [hkη] at h2 ⊢
    nlinarith [norm_nonneg (ψ 0)]
  have := hφ' n χ hχB hχ0 hχ1
  linarith

/-- **Beurling's Lemma 2** for complex sequences ([B, p. 353], Beurling's Lemma 5; paper, p. 403):
given `τ, δ, k`, there is `C > 0` with `ρ(x, Λ) ≥ C` whenever `Λ` is interpolating for `𝓑_τ`
with constant `k` and `x ∈ ℝ` is at distance `≥ δ` from `Λ`.  By contradiction along a weak limit
of translates (M16), using `exists_rho_pos` for the limit set with one more point, and
`beurling_lemma1`. -/
theorem beurling_lemma2 : BeurlingLemma2 := by
  intro τ hτ δ hδ k
  by_contra hcon
  push Not at hcon
  obtain ⟨hk, Λ', hΛ', hx', hφ'⟩ := lemma2_failure_seq hτ hcon
  set s := 1 / (4 * k * Real.exp (2 * τ))
  have hs : 0 < s := by positivity
  have hsep : ∀ n, IsESep (Λ' n) s := fun n ↦ (hΛ' n).isESep hτ.le
  -- Step 1: the weak limit
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  set L := ulimSet 𝒰 Λ'
  have h0L : (0 : ℂ) ∉ L := fun h ↦ by
    have := le_norm_sub_of_mem_ulimSet hx' 0 h
    simp at this; linarith
  -- a uniform constant: `k` if `L ≠ ∅`, the junk value `0` otherwise (no case split later)
  obtain ⟨kL, hkL0, hLK⟩ : ∃ kL : ℝ, 0 ≤ kL ∧ IsInterpolatingWithConst τ L kL := by
    rcases L.eq_empty_or_nonempty with he | hne'
    · exact ⟨0, le_rfl, he ▸ isInterpolatingWithConst_empty τ⟩
    · exact ⟨k, by linarith, isInterpolatingWithConst_ulimSet hτ.le hs hΛ' hsep hne'⟩
  -- Step 2: one more real point `y`
  obtain ⟨y, hy0, hyL⟩ : ∃ y : ℝ, y ≠ 0 ∧ (y : ℂ) ∉ L := by
    have hc : ({0} ∪ (fun t : ℝ ↦ (t : ℂ)) ⁻¹' L).Countable :=
      (countable_singleton 0).union
        (((isESep_ulimSet hsep).countable hs).preimage ofReal_injective)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y ∉ ({0} ∪ (fun t : ℝ ↦ (t : ℂ)) ⁻¹' L) := by
      by_contra hc'
      push Not at hc'
      exact not_countable_univ (hc.mono fun t _ ↦ hc' t)
    simp only [mem_union, mem_singleton_iff, mem_preimage, not_or] at hy
    exact ⟨y, hy⟩
  obtain ⟨ψ₁, hψ₁, hψ₁0, hψ₁1, hψ₁y⟩ := hLK.exists_rho_pos hτ hyL
  have hins := beurling_lemma1 (norm_pos_iff.2 hψ₁y) hkL0 hLK hψ₁ hψ₁0 hψ₁1 le_rfl
  have h0ins : (0 : ℂ) ∉ insert (y : ℂ) L := by
    rintro (h | h)
    · exact hy0 (by exact_mod_cast h.symm)
    · exact h0L h
  obtain ⟨φ, hφB, hφ0, hφ1, hφne⟩ := hins.exists_rho_pos hτ h0ins
  -- Step 3: `ψ = φ / (z - y)`
  set ψ := dslope φ (y : ℂ) with hψdef
  have hψB : MemBernstein τ ψ := hφB.dslope_mem hτ.le _
  have hφy : φ y = 0 := hφ0 _ (mem_insert _ _)
  have hψ0 : ∀ z ∈ L, ψ z = 0 := by
    intro z hz
    have hzy : z ≠ y := fun h ↦ hyL (h ▸ hz)
    rw [hψdef, dslope_of_ne _ hzy, slope_def_field, hφ0 z (mem_insert_of_mem _ hz), hφy]
    simp
  have hψne : ψ 0 ≠ 0 := by
    have hy0' : (0 : ℂ) ≠ y := fun h ↦ hy0 (by exact_mod_cast h.symm)
    rw [hψdef, dslope_of_ne _ hy0', slope_def_field, hφy, sub_zero]
    exact div_ne_zero hφne (sub_ne_zero.2 hy0')
  have hdecay : ∀ z : ℂ, 1 ≤ ‖z - y‖ → ‖ψ z‖ * Real.exp (-τ * |z.im|) ≤ 1 / ‖z - y‖ := by
    intro z hz
    have hzy : z ≠ y := by rintro rfl; simp at hz; linarith
    have hpos : 0 < ‖z - y‖ := by linarith
    rw [hψdef, dslope_of_ne _ hzy, slope_def_field, hφy, sub_zero, norm_div,
      div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    exact hφB.norm_mul_exp_le hτ.le hφ1 z
  obtain ⟨Lb, -, hLb⟩ := hψB.exists_bound
  have hLbpos : 0 < Lb := (norm_pos_iff.2 hψne).trans_le (by simpa using hLb 0)
  -- Step 4: `ψ` is small on `Λ' n` along `𝒰`
  have hsmall : ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ Λ' n,
      ‖ψ w‖ * Real.exp (-τ * |w.im|) ≤ η := by
    intro η hη
    filter_upwards [eventually_norm_mul_exp_le_of_eq_zero_on_ulimSet hτ.le hψB hLb hψ0
      (‖(y : ℂ)‖ + 1 + 1 / η) hη] with n hn w hw
    by_cases hwR : ‖w‖ ≤ ‖(y : ℂ)‖ + 1 + 1 / η
    · exact hn w hw hwR
    · push Not at hwR
      have h1 : 1 + 1 / η < ‖w - y‖ := by
        have := norm_sub_norm_le w (y : ℂ); linarith
      refine (hdecay w (by linarith [one_div_pos.2 hη])).trans ?_
      rw [div_le_iff₀ (by linarith [one_div_pos.2 hη])]
      have : 1 / η * η = 1 := by field_simp
      nlinarith [one_div_pos.2 hη]
  exact lemma2_contradiction hk hΛ' hφ' h𝒰 hψB hψne hLb hLbpos hsmall

/-! ### §3. Theorem 1, necessity of the density condition, unconditionally -/

/-- **Theorem 1, necessity of the density condition** (§2, pp. 403–405). -/
theorem theorem1_necessity_density {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsInterpolating τ Λ) : upperDensity Λ < ENNReal.ofReal (τ / Real.pi) :=
  theorem1_necessity_density_of_beurlingLemma2 beurling_lemma2 hτ Λ h

end OCS
