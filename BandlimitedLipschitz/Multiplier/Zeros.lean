/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Sequences

/-!
# The cells and their zeros

Step 1 of `blueprint/M08_Multiplier.md`: the line is cut into intervals of length `L = Nπ/τ`, and
each interval is given `N` zeros with first moment `N` times its centre: the points of `Λ` in it,
and additional zeros at distance between one and two from the real line.
-/

open Set Complex
open scoped ENNReal

@[expose] public noncomputable section

namespace BandLip.Multiplier

/-- The centre of the cell `[jL, (j+1)L)`. -/
def cellCentre (L : ℝ) (j : ℤ) : ℝ := (j + 1 / 2) * L

/-- `N` zeros in each cell, with first moment `N` times the centre of the cell. -/
structure IsCellZeros (τ L ρ : ℝ) {N : ℕ} (w : ℤ → Fin N → ℂ) : Prop where
  pos : 0 < L
  one_le : 1 ≤ ρ
  length_le : L ≤ ρ
  mass : τ / Real.pi * L = N
  moment : ∀ j, ∑ k, w j k = N * (cellCentre L j : ℂ)
  near : ∀ j k, ‖w j k - cellCentre L j‖ ≤ ρ

/-- There are `M ≥ 2` numbers of modulus between one and two and with sum zero. -/
private theorem exists_imag_parts : ∀ M : ℕ, 2 ≤ M →
    ∃ e : Fin M → ℝ, ∑ k, e k = 0 ∧ ∀ k, 1 ≤ |e k| ∧ |e k| ≤ 2
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => ⟨![1, -1], by simp [Fin.sum_univ_two], fun k ↦ by fin_cases k <;> norm_num⟩
  | 3, _ => ⟨![1, 1, -2], by norm_num [Fin.sum_univ_three], fun k ↦ by
      fin_cases k <;> norm_num⟩
  | M + 4, _ => by
    obtain ⟨e, he, hb⟩ := exists_imag_parts (M + 2) (by omega)
    refine ⟨Fin.cons 1 (Fin.cons (-1) e), ?_, fun k ↦ ?_⟩
    · simp [Fin.sum_cons, he]
    · refine Fin.cases ?_ (fun i ↦ ?_) k
      · norm_num
      · refine Fin.cases ?_ (fun i' ↦ ?_) i
        · norm_num
        · simpa using hb i'

/-- The zeros of one cell. -/
private theorem exists_cell {N : ℕ} {L : ℝ} (hL : 0 < L) (j : ℤ) (F : Finset ℝ)
    (hF : ∀ x ∈ F, x ∈ Ico (j * L) ((j + 1) * L)) (hcard : F.card + 2 ≤ N) :
    ∃ (w : Fin N → ℂ) (a : ℝ), ∑ k, w k = N * (cellCentre L j : ℂ) ∧
      |a - cellCentre L j| ≤ N * L ∧
      (∀ k, ((w k).im = 0 ∧ (w k).re ∈ F) ∨
        (1 ≤ |(w k).im| ∧ |(w k).im| ≤ 2 ∧ (w k).re = a)) ∧
      (∀ x ∈ F, ∃ k, w k = x) ∧ (∀ k k', (w k).im = 0 → w k = w k' → k = k') ∧
      ∃ k, 1 ≤ |(w k).im| := by
  obtain ⟨M, rfl⟩ : ∃ M, N = F.card + M := ⟨N - F.card, by omega⟩
  have hM : 2 ≤ M := by omega
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨e, he, hb⟩ := exists_imag_parts M hM
  set c := cellCentre L j with hc
  set n := F.card with hn
  set a : ℝ := ((n + M : ℕ) * c - ∑ x ∈ F, x) / M with ha
  set f : Fin n → ℝ := ⇑(F.orderEmbOfFin rfl) with hf
  set w : Fin (n + M) → ℂ := Fin.append (fun i ↦ (f i : ℂ)) (fun k ↦ a + e k * I)
  have hwl (i : Fin n) : w (Fin.castAdd M i) = f i := Fin.append_left ..
  have hwr (k : Fin M) : w (Fin.natAdd n k) = a + e k * I := Fin.append_right ..
  have hsumf : ∑ i, f i = ∑ x ∈ F, x := by
    conv_rhs => rw [← F.map_orderEmbOfFin_univ rfl]
    rw [Finset.sum_map]
    rfl
  have hfmem (i : Fin n) : f i ∈ F := F.orderEmbOfFin_mem rfl i
  have hre (k : Fin M) : (w (Fin.natAdd n k)).re = a := by simp [hwr]
  have him (k : Fin M) : (w (Fin.natAdd n k)).im = e k := by simp [hwr]
  refine ⟨w, a, ?_, ?_, fun k ↦ ?_, fun x hx ↦ ?_, fun k k' hk h ↦ ?_,
    ⟨Fin.natAdd n ⟨0, by omega⟩, by rw [him]; exact (hb _).1⟩⟩
  · rw [Fin.sum_univ_add]
    simp only [hwl, hwr]
    have h1 : (M : ℝ) * a = (n + M : ℕ) * c - ∑ x ∈ F, x := by
      rw [ha]; field_simp
    have h2 : ∑ k : Fin M, ((a : ℂ) + e k * I) = ((M * a : ℝ) : ℂ) := by
      have h3 : ∑ k, (e k : ℂ) = 0 := by rw [← ofReal_sum, he, ofReal_zero]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, h3]
      simp
    rw [h2, ← ofReal_sum, hsumf, h1]
    push_cast
    ring
  · have h1 : a - c = (∑ x ∈ F, (c - x)) / M := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hn, ha]
      push_cast
      field_simp
      ring
    have h2 : |∑ x ∈ F, (c - x)| ≤ n * L := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hn, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ ?_
      have := hF x hx
      rw [hc, cellCentre, abs_le]
      constructor <;> nlinarith [this.1, this.2]
    rw [h1, abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast (by omega : 1 ≤ M))).trans
      (h2.trans ?_)
    gcongr
    exact_mod_cast Nat.le_add_right n M
  · refine Fin.addCases (fun i ↦ Or.inl ?_) (fun k ↦ Or.inr ?_) k
    · simp [hwl, hfmem]
    · rw [him, hre]
      exact ⟨(hb k).1, (hb k).2, rfl⟩
  · have : x ∈ Set.range f := by
      rw [hf, Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    exact ⟨_, hwl i⟩
  · have key (k : Fin (n + M)) (h : (w k).im = 0) : ∃ i, k = Fin.castAdd M i := by
      revert h
      refine Fin.addCases (fun i _ ↦ ⟨i, rfl⟩) (fun k h ↦ ?_) k
      rw [him] at h
      have := (hb k).1
      rw [h, abs_zero] at this
      linarith
    obtain ⟨i, rfl⟩ := key k hk
    obtain ⟨i', rfl⟩ := key k' (h ▸ hk)
    rw [hwl, hwl, ofReal_inj] at h
    rw [(F.orderEmbOfFin rfl).injective h]

/-- A separated sequence of upper density less than `τ / π` has at most `N - 2` points in each cell
of length `Nπ/τ`, if `N` is large. -/
private theorem exists_length {τ : ℝ} {Λ : Set ℝ} (hτ : 0 < τ) (hΛ : IsSeparated Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ j : ℤ, ∃ F : Finset ℝ,
      (F : Set ℝ) = Λ ∩ Ico (j * (N * Real.pi / τ)) ((j + 1) * (N * Real.pi / τ)) ∧
        F.card + 2 ≤ N := by
  have hd : 0 < τ / Real.pi := div_pos hτ Real.pi_pos
  obtain ⟨d', hd'0, hd', R₀, -, h⟩ := (upperDensity_lt_iff hd).1 hD
  have hq : d' * (Real.pi / τ) < 1 := by
    have h1 := mul_lt_mul_of_pos_right hd' (div_pos Real.pi_pos hτ)
    have h2 : τ / Real.pi * (Real.pi / τ) = 1 := by field_simp
    rwa [h2] at h1
  obtain ⟨N, hN⟩ := exists_nat_ge
    (max 2 (max (R₀ * τ / Real.pi) ((d' + 2) / (1 - d' * (Real.pi / τ)))))
  have hN2 : (2 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNR : R₀ * τ / Real.pi ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNd : (d' + 2) / (1 - d' * (Real.pi / τ)) ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  refine ⟨N, by exact_mod_cast hN2, fun j ↦ ?_⟩
  set L : ℝ := N * Real.pi / τ with hL
  have hR : R₀ ≤ L + 1 := by
    have h1 := mul_le_mul_of_nonneg_right hNR (div_pos Real.pi_pos hτ).le
    have h2 : R₀ * τ / Real.pi * (Real.pi / τ) = R₀ := by field_simp
    have h3 : (N : ℝ) * (Real.pi / τ) = L := by rw [hL]; ring
    linarith
  have hfin : (Λ ∩ Ico (j * L) ((j + 1) * L)).Finite :=
    (hΛ.finite_inter_Icc _ _).subset (inter_subset_inter_right _ Ico_subset_Icc_self)
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  have hsub : Λ ∩ Ico (j * L) ((j + 1) * L) ⊆
      Λ ∩ Ioo (j * L - 1 / 2) (j * L - 1 / 2 + (L + 1)) := by
    refine inter_subset_inter_right _ fun x hx ↦ ⟨by linarith [hx.1], ?_⟩
    have := hx.2
    linarith
  have h1 := (ENat.toENNReal_le.2 (encard_le_encard hsub)).trans (h (L + 1) hR (j * L - 1 / 2))
  rw [hfin.encard_eq_coe_toFinset_card] at h1
  have h2 : (hfin.toFinset.card : ℝ) ≤ d' * (L + 1) := by
    have hL0 : 0 ≤ L := by rw [hL]; positivity
    have h3 : 0 ≤ d' * (L + 1) := mul_nonneg hd'0 (by linarith)
    rw [← ENNReal.ofReal_le_ofReal_iff h3, ENNReal.ofReal_natCast]
    exact_mod_cast h1
  have h4 : d' * (L + 1) + 2 ≤ N := by
    have h5 := (div_le_iff₀ (by linarith : 0 < 1 - d' * (Real.pi / τ))).1 hNd
    have h6 : d' * L = N * (d' * (Real.pi / τ)) := by rw [hL]; ring
    nlinarith
  exact_mod_cast (by linarith : (hfin.toFinset.card : ℝ) + 2 ≤ N)

/-- **Step 1**: the zeros. -/
theorem exists_zeros {τ : ℝ} {Λ : Set ℝ} (hτ : 0 < τ) (hΛ : IsSeparated Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    ∃ (N : ℕ) (L ρ : ℝ) (w : ℤ → Fin N → ℂ) (a : ℤ → ℝ), IsCellZeros τ L ρ w ∧
      (∀ j, |a j - cellCentre L j| ≤ ρ) ∧
      (∀ j k, ((w j k).im = 0 ∧ (w j k).re ∈ Λ) ∨
        (1 ≤ |(w j k).im| ∧ |(w j k).im| ≤ 2 ∧ (w j k).re = a j)) ∧
      (∀ x ∈ Λ, ∃ j k, w j k = x) ∧
      (∀ j k j' k', (w j k).im = 0 → w j k = w j' k' → j = j' ∧ k = k') ∧
      ∀ j, ∃ k, 1 ≤ |(w j k).im| := by
  obtain ⟨N, hN, h⟩ := exists_length hτ hΛ hD
  set L : ℝ := N * Real.pi / τ with hL
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < L := by
    have := Real.pi_pos
    rw [hL]
    exact div_pos (mul_pos (by linarith) this) hτ
  choose F hF hcard using h
  have hFI (j : ℤ) (x : ℝ) (hx : x ∈ F j) : x ∈ Λ ∩ Ico (j * L) ((j + 1) * L) := by
    rw [← hF j]; exact hx
  choose w a hsum ha hcases hmem hinj hex using
    fun j ↦ exists_cell hL0 j (F j) (fun x hx ↦ (hFI j x hx).2) (hcard j)
  have hρ : (N : ℝ) * L ≤ N * L + L + 2 := by linarith
  have hNL : 0 ≤ (N : ℝ) * L := mul_nonneg (by linarith) hL0.le
  have hcell (j : ℤ) (k : Fin N) (h0 : (w j k).im = 0) :
      (w j k).re ∈ Λ ∩ Ico (j * L) ((j + 1) * L) := by
    rcases hcases j k with h | h
    · exact hFI j _ h.2
    · rw [h0, abs_zero] at h
      linarith [h.1]
  refine ⟨N, L, N * L + L + 2, w, a, ⟨hL0, by linarith, by linarith, ?_, hsum, fun j k ↦ ?_⟩,
    fun j ↦ (ha j).trans hρ, fun j k ↦ ?_, fun x hx ↦ ?_, fun j k j' k' h0 h ↦ ?_, hex⟩
  · have := Real.pi_pos
    rw [hL]; field_simp
  · rcases hcases j k with h | h
    · have h1 := (hFI j _ h.2).2
      have h2 : w j k = ((w j k).re : ℂ) := Complex.ext (by simp) (by simp [h.1])
      rw [h2, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le, cellCentre]
      constructor <;> nlinarith [h1.1, h1.2]
    · refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, h.2.2]
      linarith [ha j, h.2.1]
  · rcases hcases j k with h | h
    · exact Or.inl ⟨h.1, (hFI j _ h.2).1⟩
    · exact Or.inr h
  · set j := ⌊x / L⌋
    have h1 : x ∈ Ico (j * L) ((j + 1) * L) :=
      ⟨(le_div_iff₀ hL0).1 (Int.floor_le _), (div_lt_iff₀ hL0).1 (Int.lt_floor_add_one _)⟩
    have h2 : x ∈ (F j : Set ℝ) := by rw [hF j]; exact ⟨hx, h1⟩
    exact ⟨j, hmem j x h2⟩
  · have h1 := hcell j k h0
    have h2 := hcell j' k' (h ▸ h0)
    rw [← h] at h2
    have hjj : j = j' := by
      have e1 : (j : ℝ) * L < (j' + 1) * L := h1.2.1.trans_lt h2.2.2
      have e2 : (j' : ℝ) * L < (j + 1) * L := h2.2.1.trans_lt h1.2.2
      have f1 : (j : ℝ) < j' + 1 := lt_of_mul_lt_mul_right e1 hL0.le
      have f2 : (j' : ℝ) < j + 1 := lt_of_mul_lt_mul_right e2 hL0.le
      have g1 : j < j' + 1 := by exact_mod_cast f1
      have g2 : j' < j + 1 := by exact_mod_cast f2
      omega
    subst hjj
    exact ⟨rfl, hinj j k k' h0 h⟩

end BandLip.Multiplier
