/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.InterpolationSufficiency

/-!
# Zeros of the functions of `B¹_π` (end of Section 5)

See `blueprint/M14_Zeros.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

/-! ### The data: tents of height `j` at the points `4 ^ j` -/

/-- The tent of height `j` at `4 ^ j`. -/
private def tent (j : ℕ) (x : ℝ) : ℝ :=
  max 0 (j - |x - 4 ^ j|)

/-- The sum of all the tents. -/
private def tents (x : ℝ) : ℝ :=
  ∑' j, tent j x

/-- The tent of height `j` is supported within distance `j` of `4 ^ j`. -/
private lemma abs_lt_of_tent_ne_zero {j : ℕ} {x : ℝ} (h : tent j x ≠ 0) : |x - 4 ^ j| < j := by
  by_contra h'
  exact h (max_eq_left (by linarith))

/-- The supports of the tents are disjoint. -/
private lemma tent_eq_zero_of_ne {i j : ℕ} {x : ℝ} (hij : i ≠ j) (hi : tent i x ≠ 0) :
    tent j x = 0 := by
  by_contra hj
  wlog h : i < j generalizing i j
  · exact this hij.symm hj hi (lt_of_le_of_ne (not_lt.1 h) hij.symm)
  have h1 := abs_lt.1 (abs_lt_of_tent_ne_zero hi)
  have h2 := abs_lt.1 (abs_lt_of_tent_ne_zero hj)
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h3 : (4 : ℝ) ^ i ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : ((m + 1 : ℕ) : ℝ) ≤ 4 ^ m := by
    exact_mod_cast Nat.lt_pow_self (n := m) (by norm_num : 1 < 4)
  have h5 : (i : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast h.le
  rw [pow_succ] at h2
  linarith [pow_pos (by norm_num : (0 : ℝ) < 4) m, h1.2, h2.1]

/-- At each point at most one tent is not zero. -/
private lemma exists_tent (x : ℝ) : ∃ i, ∀ j, j ≠ i → tent j x = 0 := by
  by_cases h : ∃ i, tent i x ≠ 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hj ↦ tent_eq_zero_of_ne hj.symm hi⟩
  · push Not at h
    exact ⟨0, fun j _ ↦ h j⟩

/-- Each tent is below the sum of the tents. -/
private lemma tent_le_tents (j : ℕ) (x : ℝ) : tent j x ≤ tents x := by
  obtain ⟨i, hi⟩ := exists_tent x
  exact (summable_of_ne_finset_zero (s := {i}) fun k hk ↦ hi k (by simpa using hk)).le_tsum j
    fun k _ ↦ le_max_left _ _

/-- The sum of the tents is `1`-Lipschitz. -/
private lemma abs_tents_sub_le (x y : ℝ) : |tents x - tents y| ≤ |x - y| := by
  have key : ∀ x y : ℝ, tents x - tents y ≤ |x - y| := by
    intro x y
    obtain ⟨i, hi⟩ := exists_tent x
    have hx : tents x = tent i x := tsum_eq_single i hi
    have h1 : tent i x - tent i y ≤ |x - y| := by
      simp only [tent, max_comm (0 : ℝ)]
      refine (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
      rw [sub_sub_sub_cancel_left]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_right, abs_sub_comm]
    linarith [tent_le_tents i y]
  exact abs_sub_le_iff.2 ⟨key x y, abs_sub_comm x y ▸ key y x⟩

/-! ### Counting the points of `r ℤ` -/

/-- The integers `n` with `r n` in `(a, b)`. -/
private lemma mem_Ioo_floor_ceil {r a b : ℝ} (hr : 0 < r) (n : ℤ) :
    n ∈ Finset.Ioo ⌊a / r⌋ ⌈b / r⌉ ↔ r * n ∈ Ioo a b := by
  rw [Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil, div_lt_iff₀' hr, lt_div_iff₀' hr, mem_Ioo]

/-- An interval `(a, b)` contains `(b - a) / r` points of `r ℤ`, up to an error of `1`. -/
private lemma card_Ioo_floor_ceil {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    (b - a) / r - 1 ≤ (Finset.Ioo ⌊a / r⌋ ⌈b / r⌉).card ∧
      ((Finset.Ioo ⌊a / r⌋ ⌈b / r⌉).card : ℝ) ≤ (b - a) / r + 1 := by
  have h : a / r < b / r := by gcongr
  have h1 : ⌊a / r⌋ < ⌈b / r⌉ := Int.floor_lt.2 (h.trans_le (Int.le_ceil _))
  have h2 : (((Finset.Ioo ⌊a / r⌋ ⌈b / r⌉).card : ℤ) : ℝ) = ⌈b / r⌉ - ⌊a / r⌋ - 1 := by
    rw [Int.card_Ioo, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [Int.cast_natCast] at h2
  rw [h2, sub_div]
  constructor
  · linarith [Int.le_ceil (b / r), Int.floor_le (a / r)]
  · linarith [Int.ceil_lt_add_one (b / r), Int.sub_one_lt_floor (a / r)]

/-! ### The sequence `r ℤ` and the zeros of the tents -/

/-- A point of `r ℤ`, with `0 < r ≤ 2`, is close to the top of each high tent, so the sum of the
tents is not bounded on `r ℤ`. -/
private lemma exists_lt_tents_mul {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) (B : ℝ) :
    ∃ n : ℤ, B < tents (r * n) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (B + 2)
  refine ⟨⌊(4 : ℝ) ^ j / r⌋, ?_⟩
  set n : ℤ := ⌊(4 : ℝ) ^ j / r⌋
  have h1 : r * n ≤ 4 ^ j := (le_div_iff₀' hr0).1 (Int.floor_le _)
  have h3 : (4 : ℝ) ^ j < r * (n + 1) := (div_lt_iff₀' hr0).1 (Int.lt_floor_add_one _)
  have h4 : |r * n - 4 ^ j| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have h5 : (j : ℝ) - 2 ≤ tents (r * n) :=
    (le_trans (by linarith) (le_max_right _ _)).trans (tent_le_tents j _)
  linarith

/-- The points of `r ℤ` are `r`-separated. -/
private lemma isSeparated_range_mul_int {r : ℝ} (hr : 0 < r) :
    IsSeparated (range fun n : ℤ ↦ r * n) := by
  refine ⟨r, hr, ?_⟩
  rintro x ⟨m, rfl⟩ y ⟨n, rfl⟩ hxy
  have hmn : m ≠ n := fun h ↦ hxy (by rw [h])
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn)
  rw [← mul_sub, abs_mul, abs_of_pos hr]
  exact le_mul_of_one_le_right hr.le h1

/-- For `1 ≤ r`, an interval of length `1` contains at most two points of `r ℤ`. -/
private lemma encard_range_mul_int_inter_Ioo_le {r : ℝ} (hr : 1 ≤ r) (x : ℝ) :
    ((range fun n : ℤ ↦ r * n) ∩ Ioo x (x + 1)).encard ≤ 2 := by
  have hss : ((range fun n : ℤ ↦ r * n) ∩ Ioo x (x + 1)).Subsingleton := by
    rintro u ⟨⟨m, rfl⟩, hu⟩ v ⟨⟨n, rfl⟩, hv⟩
    by_contra h
    have hmn : m ≠ n := fun e ↦ h (by rw [e])
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn)
    have h2 : |r * m - r * n| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    rw [← mul_sub, abs_mul, abs_of_pos (zero_lt_one.trans_le hr)] at h2
    exact h2.not_ge (one_le_mul_of_one_le_of_one_le hr h1)
  exact (encard_le_one_iff_subsingleton.2 hss).trans one_le_two

/-- The upper density of `r ℤ` is at most `1 / r`. -/
private lemma upperDensity_range_mul_int_lt {r d : ℝ} (hr : 0 < r) (hd : 1 / r < d) :
    upperDensity (range fun n : ℤ ↦ r * n) < ENNReal.ofReal d := by
  have hr' : 0 < 1 / r := by positivity
  have hgap : 0 < (d - 1 / r) / 2 := by linarith
  rw [upperDensity_lt_iff (hr'.trans hd)]
  refine ⟨(1 / r + d) / 2, by linarith, by linarith, 1 / ((d - 1 / r) / 2), by positivity,
    fun R hR x ↦ ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hsub : (range fun n : ℤ ↦ r * n) ∩ Ioo x (x + R) ⊆
      (Finset.Ioo ⌊x / r⌋ ⌈(x + R) / r⌉).image (fun n : ℤ ↦ r * n) := by
    rintro u ⟨⟨n, rfl⟩, hu⟩
    rw [Finset.coe_image]
    exact mem_image_of_mem _ (Finset.mem_coe.2 ((mem_Ioo_floor_ceil hr n).2 hu))
  have hcard := (card_Ioo_floor_ceil hr (a := x) (b := x + R) (by linarith)).2
  rw [add_sub_cancel_left, show R / r = R * (1 / r) from div_eq_mul_one_div _ _] at hcard
  have h4 : 1 ≤ R * ((d - 1 / r) / 2) := (div_le_iff₀ hgap).1 hR
  have h5 : (((Finset.Ioo ⌊x / r⌋ ⌈(x + R) / r⌉).card : ℕ) : ℝ) ≤ (1 / r + d) / 2 * R := by
    linarith
  have h6 : ((range fun n : ℤ ↦ r * n) ∩ Ioo x (x + R)).encard ≤
      (Finset.Ioo ⌊x / r⌋ ⌈(x + R) / r⌉).card := by
    refine (encard_le_encard hsub).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le
  refine (ENat.toENNReal_le.2 h6).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h5

/-- The indices `n` with `r n` in the support of one of the tents of height at most `J`. -/
private def tentIndices (r : ℝ) (J : ℕ) : Finset ℤ :=
  (Finset.range (J + 1)).biUnion fun j ↦
    Finset.Ioo ⌊((4 : ℝ) ^ j - j) / r⌋ ⌈((4 : ℝ) ^ j + j) / r⌉

/-- For `1 ≤ r`, only `O(J²)` points of `r ℤ` lie in the supports of the first `J` tents. -/
private lemma card_tentIndices_le {r : ℝ} (hr : 1 ≤ r) (J : ℕ) :
    (tentIndices r J).card ≤ (J + 1) ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 : ∀ j ∈ Finset.range (J + 1),
      (Finset.Ioo ⌊((4 : ℝ) ^ j - j) / r⌋ ⌈((4 : ℝ) ^ j + j) / r⌉).card ≤ 2 * j + 1 := by
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have : Finset.Ioo ⌊((4 : ℝ) ^ 0 - (0 : ℕ)) / r⌋ ⌈((4 : ℝ) ^ 0 + (0 : ℕ)) / r⌉ = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun n hn ↦ ?_
        have h := (mem_Ioo_floor_ceil hr0 n).1 hn
        rw [Nat.cast_zero, sub_zero, add_zero] at h
        exact lt_irrefl _ (h.1.trans h.2)
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
    have hj1 : (0 : ℝ) < j := by exact_mod_cast hj0
    have h := (card_Ioo_floor_ceil hr0 (a := (4 : ℝ) ^ j - j) (b := 4 ^ j + j)
      (by linarith)).2
    have h2 : ((4 : ℝ) ^ j + j - (4 ^ j - j)) / r ≤ 2 * j := by
      rw [div_le_iff₀ hr0]
      have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 2 * j)
      linarith
    exact (Nat.cast_le (α := ℝ)).1
      (h.trans ((add_le_add h2 le_rfl).trans_eq (by push_cast; ring)))
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum h1).trans ?_)
  have h2 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 * j + 1) = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  exact (h2 _).le

/-- The sum of the tents vanishes before the tent number `J + 1`, outside the first tents. -/
private lemma tents_mul_eq_zero {r : ℝ} (hr : 0 < r) {J : ℕ} {n : ℤ}
    (hn : n ∉ tentIndices r J) (hnR : r * n < 4 ^ (J + 1) - (J + 1)) : tents (r * n) = 0 := by
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  by_contra hj
  have h1 := abs_lt.1 (abs_lt_of_tent_ne_zero hj)
  rcases lt_or_ge j (J + 1) with h | h
  · refine hn (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 h, ?_⟩)
    exact (mem_Ioo_floor_ceil hr n).2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have h3 : ∀ m, J + 1 ≤ m → (4 : ℝ) ^ (J + 1) - (J + 1) ≤ 4 ^ m - m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
        rw [pow_succ (4 : ℝ) m, Nat.cast_add_one]
        linarith
    linarith [h1.1, h3 j h]

/-- The radii `4 ^ (J + 1) - (J + 1)`, which end before the tent number `J + 1`, are large. -/
private lemma four_pow_div_two_le (J : ℕ) :
    (4 : ℝ) ^ (J + 1) / 2 ≤ 4 ^ (J + 1) - (J + 1) := by
  have h1 : 2 * (J + 1) ≤ 4 ^ (J + 1) := by
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [pow_succ]
      omega
  have h2 : 2 * ((J : ℝ) + 1) ≤ 4 ^ (J + 1) := by exact_mod_cast h1
  linarith

/-- The number of lost points is small compared with the radius. -/
private lemma eventually_one_add_sq_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, 1 + ((J : ℝ) + 1) ^ 2 ≤ η * (4 ^ (J + 1) - (J + 1)) / 2 := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / 4 ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  have h2 := (h1.comp (tendsto_add_atTop_nat 1)).eventually_le_const
    (show (0 : ℝ) < η / 8 by positivity)
  filter_upwards [h2] with J hJ
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hJ
  rw [div_le_iff₀ (by positivity)] at hJ
  have h3 : 1 ≤ ((J : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [J.cast_nonneg (α := ℝ)])
  have h4 := mul_le_mul_of_nonneg_left (four_pow_div_two_le J) hη.le
  linarith

/-- The density of the zeros in `(-R, R)`, `R = 4 ^ (J + 1) - (J + 1)`, of a function which
vanishes where the tents vanish on `r ℤ`, `r = 1 / (1 - η / 2)`. -/
private lemma ofReal_le_encard_zeros_div {r η : ℝ} (hr : 1 ≤ r) (hrinv : 1 / r = 1 - η / 2)
    (hη : η ≤ 1 / 2) {F : ℂ → ℂ} (hF : ∀ n : ℤ, tents (r * n) = 0 → F ((r * n : ℝ) : ℂ) = 0)
    {J : ℕ} {R : ℝ} (hR : R = 4 ^ (J + 1) - (J + 1))
    (hJ : 1 + ((J : ℝ) + 1) ^ 2 ≤ η * R / 2) :
    ENNReal.ofReal (1 - 3 * η / 4) ≤
      (({x : ℝ | F x = 0} ∩ Ioo (-R) R).encard : ℝ≥0∞) / ENNReal.ofReal (2 * R) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hR0 : 0 < R := by
    rw [hR]
    exact lt_of_lt_of_le (by positivity) (four_pow_div_two_le J)
  set I : Finset ℤ := Finset.Ioo ⌊-R / r⌋ ⌈R / r⌉ with hI
  set bad : Finset ℤ := tentIndices r J
  have hsub : ((I \ bad).image (fun n : ℤ ↦ r * n) : Set ℝ) ⊆
      {x : ℝ | F x = 0} ∩ Ioo (-R) R := by
    intro u hu
    rw [Finset.coe_image] at hu
    obtain ⟨n, hn, rfl⟩ := hu
    rw [Finset.mem_coe, Finset.mem_sdiff] at hn
    have hnR := (mem_Ioo_floor_ceil hr0 n).1 hn.1
    exact ⟨hF n (tents_mul_eq_zero hr0 hn.2 (hR ▸ hnR.2)), hnR⟩
  have hcount : (1 - 3 * η / 4) * (2 * R) ≤ ((I \ bad).card : ℝ) := by
    have h1 := (card_Ioo_floor_ceil hr0 (a := -R) (b := R) (by linarith)).1
    have hdiv : 2 * R / r = 2 * R * (1 - η / 2) := by rw [div_eq_mul_one_div, hrinv]
    rw [sub_neg_eq_add, ← two_mul, hdiv, ← hI] at h1
    have h2 : (I.card : ℝ) ≤ (I \ bad).card + (J + 1) ^ 2 := by
      have h3 := Finset.card_le_card_sdiff_add_card (s := I) (t := bad)
      exact_mod_cast h3.trans (Nat.add_le_add_left (card_tentIndices_le hr J) _)
    linarith
  have hc0 : (0 : ℝ) ≤ 1 - 3 * η / 4 := by linarith
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hc0]
  refine (ENNReal.ofReal_le_ofReal hcount).trans ?_
  rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe]
  refine ENat.toENNReal_le.2 (le_trans ?_ (encard_le_encard hsub))
  rw [encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ fun a b h ↦ Int.cast_injective (mul_left_cancel₀ hr0.ne' h)]

/-! ### The results -/

/-- **Claim 14.** The zeros in a strip of an unbounded function of `B¹_τ` have lower density `0`. -/
theorem MemLip.lowerStripDensity_zeros_eq_zero {τ : ℝ} (hτ : 0 ≤ τ) {f : ℂ → ℂ}
    (hf : MemLip τ f) (hf' : ¬ MemBernstein τ f) {A : ℝ} (hA : 0 < A) :
    lowerStripDensity {z | f z = 0 ∧ |z.im| < A} = 0 := by
  obtain ⟨M, hM⟩ := hf.2.2.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hunb : ∀ B : ℝ, ∃ x : ℝ, B < ‖f x‖ := by
    intro B
    by_contra h
    push Not at h
    exact hf' ⟨hf.1, hf.isExpTypeLE hτ, B, h⟩
  have h0 : ∀ R : ℝ, 0 < R → (⨅ x : ℝ, (({z | f z = 0 ∧ |z.im| < A} ∩
      {z | z.re ∈ Ioo x (x + R)}).encard : ℝ≥0∞)) = 0 := by
    intro R hR
    obtain ⟨x, hx⟩ := hunb (M * Real.exp (τ * A) * (R + A))
    have hempty : {z : ℂ | f z = 0 ∧ |z.im| < A} ∩
        {z | z.re ∈ Ioo (x - R / 2) (x - R / 2 + R)} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      obtain ⟨⟨hz0, hzA⟩, hz1, hz2⟩ := hz
      have h1 := hf.norm_sub_le_strip hτ hM (z := z) (w := (x : ℂ)) hzA.le
        (by simpa using hA.le)
      rw [hz0, zero_sub, norm_neg] at h1
      have h2 : ‖z - x‖ ≤ R + A := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
        · rw [Complex.sub_re, Complex.ofReal_re, abs_le]
          constructor <;> linarith
        · simpa using hzA.le
      exact absurd (hx.trans_le (h1.trans (by gcongr))) (lt_irrefl _)
    refine nonpos_iff_eq_zero.1 ((iInf_le _ (x - R / 2)).trans ?_)
    rw [hempty]
    simp
  have h : (fun R : ℝ ↦ (⨅ x : ℝ, (({z | f z = 0 ∧ |z.im| < A} ∩
      {z | z.re ∈ Ioo x (x + R)}).encard : ℝ≥0∞)) / ENNReal.ofReal R) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [h0 R hR, ENNReal.zero_div]
  rw [lowerStripDensity, liminf_congr h, liminf_const]

/-- The last remark of the paper: there are unbounded functions of `B¹_π` with real zeros of upper
density as close to `1` as we want, for the intervals `(-R, R)`. -/
theorem exists_not_memBernstein_lt_limsup {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, MemLip Real.pi f ∧ ¬ MemBernstein Real.pi f ∧ ENNReal.ofReal (1 - ε) <
      limsup (fun R : ℝ ↦ (({x : ℝ | f x = 0} ∩ Ioo (-R) R).encard : ℝ≥0∞) /
        ENNReal.ofReal (2 * R)) atTop := by
  set η : ℝ := min ε (1 / 2)
  have hη0 : 0 < η := lt_min hε (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  set r : ℝ := 1 / (1 - η / 2) with hr
  have h1η : 0 < 1 - η / 2 := by linarith
  have hr0 : 0 < r := by positivity
  have hrinv : 1 / r = 1 - η / 2 := by rw [hr, one_div_one_div]
  have hr1 : 1 ≤ r := by
    rw [hr, one_le_div h1η]
    linarith
  have hr2 : r ≤ 2 := by
    rw [hr, div_le_iff₀ h1η]
    linarith
  set Λ : Set ℝ := range fun n : ℤ ↦ r * n
  have hD : upperDensity Λ < ENNReal.ofReal (Real.pi / Real.pi) := by
    rw [div_self Real.pi_ne_zero]
    exact upperDensity_range_mul_int_lt hr0 (by linarith)
  have hi := isInterpolating_of_upperDensity_lt Real.pi_pos
    ⟨1, one_pos, encard_range_mul_int_inter_Ioo_le hr1⟩ hD
  have ha : divDiffNorm Λ (fun x ↦ (tents x : ℂ)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((divDiffNorm_le_ofReal_iff zero_le_one).2 fun x _ y _ ↦ ?_)
    rw [one_mul, ← Complex.ofReal_sub, Complex.norm_real]
    exact abs_tents_sub_le x y
  obtain ⟨F, hF, hFa⟩ := hi _ ha
  refine ⟨F, hF, fun hB ↦ ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hB.2.2
    obtain ⟨n, hn⟩ := exists_lt_tents_mul hr0 hr2 B
    have h := hB (r * n)
    rw [hFa _ (mem_range_self n), Complex.norm_real, Real.norm_eq_abs] at h
    linarith [le_abs_self (tents (r * n))]
  -- the zeros
  have hc0 : 0 < 1 - 3 * η / 4 := by linarith
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hc0).2 ?_)
    (le_limsup_of_frequently_le (f := atTop) ?_)
  · have : η ≤ ε := min_le_left _ _
    linarith
  set R : ℕ → ℝ := fun J ↦ 4 ^ (J + 1) - (J + 1)
  have hRtop : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono four_pow_div_two_le (Tendsto.atTop_div_const two_pos ?_)
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
  refine hRtop.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_one_add_sq_le hη0] with J hJ
  refine ofReal_le_encard_zeros_div hr1 hrinv hη1 (fun n h0 ↦ ?_) rfl hJ
  rw [hFa _ (mem_range_self n), h0, Complex.ofReal_zero]

end BandLip
