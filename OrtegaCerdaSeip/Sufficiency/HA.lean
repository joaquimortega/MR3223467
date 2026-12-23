/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Sufficiency.HADensity
public import OrtegaCerdaSeip.Sufficiency.HAPerturb

/-!
# M13 (Sufficiency) — the function `H_Λ`

See `blueprint/M13_HA.md`.  Paper, pp. 407–408.

For `Λ` separated, two-sided Carleson, with `D⁺(Λ) < τ/π` and `Λ ∩ ℝ = ∅` (after a vertical
shift, M14), we construct an entire `H` vanishing on `Λ` with
`|H(z)| ≤ C e^{(τ−ε)|Im z|}` and `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` (`exists_HA`).

1. **Parameters** (`exists_suffParams`): `ε = (τ − πD⁺)/4`, so `D⁺ = (τ − 4ε)/π`; `A` with
   `δ_A = Σ_{|η| ≥ A} P_{|η|}(· − ξ) ≤ ε/π` (Carleson, `exists_tsum_poissonKer_high_le`); `R` with
   `Σ_{|η| < A} P_{|η|+R}(· − ξ) ≤ D⁺ + ε/(2π) = (τ − 3.5ε)/π` (density,
   `exists_tsum_poissonKer_low_le`).  Then `m = suffWeight τ ε A R Λ` satisfies
   `ε/π ≤ m ≤ (τ − ε)/π` (`isMultWeight_suffWeight`).  Both Poisson bounds are proved in `ℝ≥0∞`
   (`HADensity.lean`), which also gives the summability needed to split the sum.
2. **Lemma 3** for `U = U_m` (M07: `multF m 0`, zero set `Γ = multGamma m`).
3. **Perturbation of `Γ`** (p. 408): `γ ↦ γ + iδ_γ`, `|δ_γ| ≤ 1/2`, at distance `≥ d` from `Λ`
   (`exists_perturbation`); `F̃ = e^{−κz+β} ∏ (1 − z/(γ + iδ_γ)) e^{z/γ}` (`perturbedF`), which is
   `F ∏ (1 − z/(γ + iδ_γ))/(1 − z/γ)` off `Γ` (`perturbedF_eq_mul_tprod`; the product converges
   absolutely, NOTEBOOK N-05).  `log|F̃| − U = log min(1, dist(z, Γ̃)) + O(1)`
   (`exists_abs_log_norm_perturbedF_sub_le`).
4. **`F_A` with corrected factors** (`suffE`, M12) and `H = F̃ F_A` (`suffH`).
   Upper bound: `log|H| ≤ log|F̃| − U + Φ + U = O(1) + Ψ + (τ − ε)|Im z|` with `Ψ ≤ C` (M12).
   Lower bound at `λ₀`: `H'(λ₀) = F̃(λ₀) F_A'(λ₀)`, `log|F_A'(λ₀)| = Φ(λ₀) − log 2|η₀| +
   log|B_{Λ∖λ₀}(λ₀)|`
   (M12), uniform separation of `Λ ∩ ℂ^±` (M06, `exists_neg_le_tsum_log_pseudoHyp`) and
   `Ψ(λ₀) ≥ log min(1, 2|η₀|) − C` (M12).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Step 1: the parameters `ε, A, R` -/

/-- **`‖δ_A‖_∞ → 0`** (p. 407; by the Carleson condition, NOTEBOOK N-21):
`Σ_{|η| ≥ A} P_{|η|}(t − ξ) ≤ 6K/(πA)`. -/
theorem exists_tsum_poissonKer_high_le {Λ : Set ℂ} (hC : IsTwoSidedCarlesonSeq Λ) {η : ℝ}
    (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | A ≤ |v.im|}), poissonKer |(w : ℂ).im| (w : ℂ).re t ≤ η := by
  obtain ⟨A, hA, h⟩ := ennreal_tsum_poissonKer_high_le hC hη
  exact ⟨A, hA, fun t ↦ (summable_and_tsum_le_of_ennreal
    (fun w ↦ poissonKer_nonneg (abs_nonneg _) _ _) hη.le (h t)).2⟩

/-- **The density estimate** (p. 408, "by the definition of `D⁺(Λ)`"): if `D⁺(Λ) < d < d'`, then
for `R` large `Σ_{|η| < A} P_{|η|+R}(t − ξ) ≤ d'` for all `t`.  (Layer cake for `P_R`, and
`n⁺_A(r) ≤ d(r + r₀)`.) -/
theorem exists_tsum_poissonKer_low_le {Λ : Set ℂ} {A d d' : ℝ} (hA : 0 < A)
    (hd : upperDensity Λ < ENNReal.ofReal d) (hdd' : d < d') :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | |v.im| < A}), poissonKer (|(w : ℂ).im| + R) (w : ℂ).re t ≤ d' := by
  have hd0 : 0 < d := ENNReal.ofReal_pos.mp (pos_of_gt hd)
  obtain ⟨R₀, hR₀, h⟩ := ennreal_tsum_poissonKer_low_le hA hd hdd'
  refine ⟨R₀, hR₀, fun R hR t ↦ (summable_and_tsum_le_of_ennreal
    (fun w ↦ poissonKer_nonneg (add_nonneg (abs_nonneg _) (hR₀.le.trans hR)) _ _) (by linarith)
    (h R hR t)).2⟩

/-- **Choice of `ε, A, R`** (pp. 407–408): `ε/π ≤ m = suffWeight τ ε A R Λ` on `ℝ`. -/
theorem exists_suffParams {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ} (hC : IsTwoSidedCarlesonSeq Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    ∃ ε A R : ℝ, 0 < ε ∧ ε < τ ∧ 0 < A ∧ 0 < R ∧
      ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t := by
  have hπ := Real.pi_pos
  have hDfin : upperDensity Λ ≠ ⊤ := ne_top_of_lt hD
  set D := (upperDensity Λ).toReal
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDlt : D < τ / Real.pi := ENNReal.toReal_lt_of_lt_ofReal hD
  have hπD : Real.pi * D < τ := by rwa [lt_div_iff₀ hπ, mul_comm] at hDlt
  set ε := (τ - Real.pi * D) / 4 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨A, hA, hhigh⟩ := ennreal_tsum_poissonKer_high_le hC (η := ε / Real.pi) (by positivity)
  have hd : upperDensity Λ < ENNReal.ofReal (D + ε / (4 * Real.pi)) := by
    rw [← ENNReal.ofReal_toReal hDfin, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : 0 < ε / (4 * Real.pi) := by positivity
    linarith
  obtain ⟨R, hR, hlow⟩ := ennreal_tsum_poissonKer_low_le hA hd
    (d' := D + ε / (2 * Real.pi)) (by
      have : ε / (4 * Real.pi) < ε / (2 * Real.pi) :=
        div_lt_div_of_pos_left hε (by positivity) (by linarith)
      linarith)
  refine ⟨ε, A, R, hε, by rw [hεdef]; nlinarith, hA, hR, fun t ↦ ?_⟩
  -- the sum over `Λ` splits into the low and the high part
  set f : ℂ → ℝ := fun w ↦ poissonKer (liftHeight A R w) w.re t with hf
  have hf0 : ∀ w, 0 ≤ f w := fun w ↦
    poissonKer_nonneg ((abs_nonneg _).trans (abs_im_le_liftHeight A hR.le w).1) _ _
  have hΛ : Λ = (Λ ∩ {v : ℂ | |v.im| < A}) ∪ (Λ ∩ {v : ℂ | A ≤ |v.im|}) := by
    ext v
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hv; rcases lt_or_ge |v.im| A with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
    · rintro (⟨hv, -⟩ | ⟨hv, -⟩) <;> exact hv
  have hsplit : ∑' w : Λ, ENNReal.ofReal (f w) ≤
      ENNReal.ofReal (D + ε / (2 * Real.pi) + ε / Real.pi) := by
    have h1 : ∑' w : Λ, ENNReal.ofReal (f w) ≤
        (∑' w : ↥(Λ ∩ {v : ℂ | |v.im| < A}), ENNReal.ofReal (f w)) +
          ∑' w : ↥(Λ ∩ {v : ℂ | A ≤ |v.im|}), ENNReal.ofReal (f w) := by
      conv_lhs => rw [hΛ]
      exact tsum_union_le (fun w ↦ ENNReal.ofReal (f w)) _ _
    have h2 : ∑' w : ↥(Λ ∩ {v : ℂ | |v.im| < A}), ENNReal.ofReal (f w) =
        ∑' w : ↥(Λ ∩ {v : ℂ | |v.im| < A}),
          ENNReal.ofReal (poissonKer (|(w : ℂ).im| + R) (w : ℂ).re t) := by
      refine tsum_congr fun w ↦ ?_
      have hw : |(w : ℂ).im| < A := w.property.2
      simp only [hf, liftHeight, hw, ↓reduceIte]
    have h3 : ∑' w : ↥(Λ ∩ {v : ℂ | A ≤ |v.im|}), ENNReal.ofReal (f w) =
        ∑' w : ↥(Λ ∩ {v : ℂ | A ≤ |v.im|}),
          ENNReal.ofReal (poissonKer |(w : ℂ).im| (w : ℂ).re t) := by
      refine tsum_congr fun w ↦ ?_
      have hw : ¬ |(w : ℂ).im| < A := not_lt.mpr w.property.2
      simp only [hf, liftHeight, hw, ↓reduceIte, add_zero]
    rw [h2, h3] at h1
    refine h1.trans ((add_le_add (hlow R le_rfl t) (hhigh t)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum := (summable_and_tsum_le_of_ennreal (f := fun w : Λ ↦ f w) (fun w ↦ hf0 w)
    (by positivity) hsplit).2
  have hm : suffWeight τ ε A R Λ t = (τ - ε) / Real.pi - ∑' w : Λ, f w := rfl
  rw [hm]
  have hτ' : τ = Real.pi * D + 4 * ε := by rw [hεdef]; ring
  have e1 : (τ - ε) / Real.pi = D + 3 * ε / Real.pi := by
    rw [hτ']; field_simp; ring
  have e2 : ε / (2 * Real.pi) = (ε / Real.pi) / 2 := by field_simp
  have e3 : 3 * ε / Real.pi = 3 * (ε / Real.pi) := by ring
  rw [e1, e3]
  rw [e2] at hsum
  have : 0 < ε / Real.pi := by positivity
  linarith

/-- `m` is an admissible weight for Lemma 3: `ε/π ≤ m ≤ (τ − ε)/π`, measurable. -/
theorem isMultWeight_suffWeight {τ ε A R : ℝ} {Λ : Set ℂ} (hΛ : Λ.Countable) (hε : 0 < ε)
    (hR : 0 ≤ R) (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) :
    IsMultWeight (suffWeight τ ε A R Λ) (ε / Real.pi) ((τ - ε) / Real.pi) := by
  have := Real.pi_pos
  refine ⟨?_, by positivity, hm, suffWeight_le τ ε A hR Λ⟩
  have hcount : Countable Λ := hΛ.to_subtype
  have hnn : ∀ (w : Λ) (t : ℝ), 0 ≤ poissonKer (liftHeight A R w) (w : ℂ).re t := fun w t ↦
    poissonKer_nonneg ((abs_nonneg _).trans (abs_im_le_liftHeight A hR w).1) _ _
  have heq : suffWeight τ ε A R Λ = fun t ↦ (τ - ε) / Real.pi -
      (∑' w : Λ, ENNReal.ofReal (poissonKer (liftHeight A R w) (w : ℂ).re t)).toReal := by
    funext t
    simp only [suffWeight]
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    congr 1
    exact tsum_congr fun w ↦ (ENNReal.toReal_ofReal (hnn w t)).symm
  rw [heq]
  refine measurable_const.sub (Measurable.ennreal_toReal (Measurable.tsum fun w ↦ ?_))
  refine ENNReal.measurable_ofReal.comp ?_
  unfold poissonKer
  fun_prop

/-! ## Step 3: perturbation of the zeros of `F` -/

/-- The perturbed zeros `Γ̃ = {γ + iδ_γ : γ ∈ Γ}`. -/
def perturbedGammaC (m : ℝ → ℝ) (δ : ℝ → ℝ) : Set ℂ :=
  (fun t : ℝ ↦ (t : ℂ) + (δ t : ℂ) * I) '' multGamma m

/-- `F̃(z) = e^{−κz+β} ∏_{γ ∈ Γ} (1 − z/(γ + iδ_γ)) e^{z/γ}` (the convergence factors of `F` are
kept, so that `F̃/F = ∏ (1 − z/(γ + iδ_γ))/(1 − z/γ)`). -/
def perturbedF (m : ℝ → ℝ) (C : ℝ) (δ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(multKappa m : ℂ) * z + multBeta m C) *
    canonicalProd (perturbedGammaC m δ) (fun w ↦ ((w.re⁻¹ : ℝ) : ℂ)) z

/-- **Choice of the perturbation** (p. 408): `|δ_γ| ≤ 1/2` and `dist(γ + iδ_γ, Λ) ≥ d > 0`.
Only Euclidean separation of `Λ` is used (each vertical segment of length 1 meets at most `N`
discs `D(λ, d)` with `2dN < 1`). -/
theorem exists_perturbation (Γ : Set ℝ) {Λ : Set ℂ} (hsep : IsSeparated Λ) :
    ∃ (δ : ℝ → ℝ) (d : ℝ), 0 < d ∧ (∀ t, |δ t| ≤ 1 / 2) ∧
      ∀ γ ∈ Γ, ∀ w ∈ Λ, d ≤ ‖(γ : ℂ) + (δ γ : ℂ) * I - w‖ := by
  obtain ⟨δE, hδE, hΛ⟩ := hsep.exists_pos_le_norm_sub
  set N : ℕ := ⌊(2 * 1 / δE + 1) ^ 2⌋₊
  have hfin : ∀ x : ℂ, ∃ hF : (Λ ∩ ball x 1).Finite, hF.toFinset.card ≤ N := by
    intro x
    have h := encard_inter_ball_le hδE hΛ x 1
    have hne : (Λ ∩ ball x 1).encard ≠ ⊤ := by
      intro htop
      rw [htop] at h
      simp at h
    have hF := encard_ne_top_iff.mp hne
    refine ⟨hF, ?_⟩
    rw [hF.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact Nat.le_floor h
  set d : ℝ := 1 / (4 * ((N : ℝ) + 1)) with hddef
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hd : 0 < d := by positivity
  have hd4 : d ≤ 1 / 4 := by
    rw [hddef]
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have key : ∀ γ : ℝ, ∃ s : ℝ, |s| ≤ 1 / 2 ∧ ∀ w ∈ Λ, d ≤ ‖(γ : ℂ) + (s : ℂ) * I - w‖ := by
    intro γ
    obtain ⟨hF, hcard⟩ := hfin γ
    set φ : ℂ → ℤ := fun w ↦ round ((w.im + 1 / 2) * ((N : ℝ) + 1)) with hφ
    have himg : (hF.toFinset.image φ).card < (Finset.Icc (0 : ℤ) N).card := by
      rw [Int.card_Icc]
      calc (hF.toFinset.image φ).card ≤ hF.toFinset.card := Finset.card_image_le
        _ ≤ N := hcard
        _ < ((N : ℤ) + 1 - 0).toNat := by omega
    obtain ⟨j, hjT, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
    rw [Finset.mem_Icc] at hjT
    set s : ℝ := -1 / 2 + (j : ℝ) / ((N : ℝ) + 1) with hs
    have hj0 : (0 : ℝ) ≤ j := by exact_mod_cast hjT.1
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast hjT.2
    refine ⟨s, ?_, fun w hw ↦ ?_⟩
    · rw [abs_le]
      constructor
      · have : 0 ≤ (j : ℝ) / ((N : ℝ) + 1) := by positivity
        linarith
      · have : (j : ℝ) / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one hN1]; linarith
        linarith
    · by_cases hb : w ∈ ball (γ : ℂ) 1
      · have hwF : w ∈ hF.toFinset := hF.mem_toFinset.mpr ⟨hw, hb⟩
        have hne : φ w ≠ j := fun h ↦ hjnot (Finset.mem_image.mpr ⟨w, hwF, h⟩)
        have h1 : (1 : ℝ) ≤ |((φ w : ℤ) : ℝ) - j| := by
          have := Int.one_le_abs (sub_ne_zero.mpr hne)
          exact_mod_cast this
        have h2 := abs_sub_round ((w.im + 1 / 2) * ((N : ℝ) + 1))
        have h3 : 1 / 2 ≤ |(w.im + 1 / 2) * ((N : ℝ) + 1) - j| := by
          have : ((φ w : ℤ) : ℝ) = round ((w.im + 1 / 2) * ((N : ℝ) + 1)) := by
            simp [hφ]
          rw [this] at h1
          have t := abs_sub_le ((round ((w.im + 1 / 2) * ((N : ℝ) + 1)) : ℤ) : ℝ)
            ((w.im + 1 / 2) * ((N : ℝ) + 1)) (j : ℝ)
          have e := abs_sub_comm (((round ((w.im + 1 / 2) * ((N : ℝ) + 1)) : ℤ) : ℝ))
            ((w.im + 1 / 2) * ((N : ℝ) + 1))
          linarith
        have h4 : (w.im + 1 / 2) * ((N : ℝ) + 1) - j = (w.im - s) * ((N : ℝ) + 1) := by
          rw [hs]; field_simp; ring
        rw [h4, abs_mul, abs_of_pos hN1] at h3
        have h5 : 1 / (2 * ((N : ℝ) + 1)) ≤ |w.im - s| := by
          rw [div_le_iff₀ (by positivity)]; linarith
        calc d ≤ 1 / (2 * ((N : ℝ) + 1)) := by
              rw [hddef]; apply one_div_le_one_div_of_le (by positivity); linarith
          _ ≤ |w.im - s| := h5
          _ = |((γ : ℂ) + (s : ℂ) * I - w).im| := by simp [abs_sub_comm]
          _ ≤ _ := Complex.abs_im_le_norm _
      · rw [mem_ball, dist_eq_norm, not_lt] at hb
        have h1 : ‖w - (γ : ℂ)‖ ≤ ‖(γ : ℂ) + (s : ℂ) * I - w‖ + ‖(s : ℂ) * I‖ := by
          have := norm_sub_le ((s : ℂ) * I) ((γ : ℂ) + (s : ℂ) * I - w)
          rw [norm_sub_rev ((s : ℂ) * I)] at this
          calc ‖w - (γ : ℂ)‖ = ‖(s : ℂ) * I - ((γ : ℂ) + (s : ℂ) * I - w)‖ := by ring_nf
            _ ≤ _ := by linarith [norm_sub_le ((s : ℂ) * I) ((γ : ℂ) + (s : ℂ) * I - w)]
        have hsI : ‖(s : ℂ) * I‖ = |s| := by simp
        have hs2 : |s| ≤ 1 / 2 := by
          rw [abs_le]
          constructor
          · have : 0 ≤ (j : ℝ) / ((N : ℝ) + 1) := by positivity
            linarith
          · have : (j : ℝ) / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one hN1]; linarith
            linarith
        linarith
  choose δ hδ using key
  exact ⟨δ, d, hd, fun t ↦ (hδ t).1, fun γ _ w hw ↦ (hδ γ).2 w hw⟩

/-! ### Indexing `Γ` and `Γ̃` by `ℤ` -/

-- `pertPt m δ j = γ_j + iδ(γ_j)` (`γ_j = multBary m j`) is defined in `HAPerturb.lean`.

private theorem pertPt_re (m δ : ℝ → ℝ) (j : ℤ) : (pertPt m δ j).re = multBary m j := by
  simp [pertPt]

private theorem perturbedGammaC_eq_range (m δ : ℝ → ℝ) :
    perturbedGammaC m δ = range (pertPt m δ) := by
  simp only [perturbedGammaC, multGamma, ← range_comp]
  rfl


private theorem injective_pertPt {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (δ : ℝ → ℝ) :
    Function.Injective (pertPt m δ) := fun j k h ↦ by
  have := congrArg Complex.re h
  rw [pertPt_re, pertPt_re] at this
  exact (strictMono_multBary hw).injective this

private theorem injective_ofReal_multBary {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Function.Injective fun j : ℤ ↦ (multBary m j : ℂ) := fun _ _ h ↦
  (strictMono_multBary hw).injective (Complex.ofReal_injective h)

private theorem multBary_ne_zero {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    multBary m j ≠ 0 := fun h ↦ zero_notMem_multGamma hw ⟨j, h⟩

private theorem pertPt_ne_zero {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (δ : ℝ → ℝ) (j : ℤ) :
    pertPt m δ j ≠ 0 := fun h ↦ multBary_ne_zero hw j (by rw [← pertPt_re m δ, h, zero_re])

private theorem abs_multBary_le_norm_pertPt (m δ : ℝ → ℝ) (j : ℤ) :
    |multBary m j| ≤ ‖pertPt m δ j‖ := by
  rw [← pertPt_re m δ j]
  exact Complex.abs_re_le_norm _

/-- `log|γ̃_j| − log|γ_j| ≤ δ²/(2γ_j²) ≤ γ_j⁻²/8`, and it is `≥ 0`. -/
private theorem log_norm_pertPt_sub_bounds {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (j : ℤ) :
    0 ≤ Real.log ‖pertPt m δ j‖ - Real.log ‖(multBary m j : ℂ)‖ ∧
      Real.log ‖pertPt m δ j‖ - Real.log ‖(multBary m j : ℂ)‖ ≤ 1 / 8 * (multBary m j)⁻¹ ^ 2 := by
  have hγ := multBary_ne_zero hw j
  have hγpos : 0 < |multBary m j| := abs_pos.mpr hγ
  have hle := abs_multBary_le_norm_pertPt m δ j
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨sub_nonneg.mpr (Real.log_le_log hγpos hle), ?_⟩
  have hp : 0 < ‖pertPt m δ j‖ := hγpos.trans_le hle
  have hsq : ‖pertPt m δ j‖ ^ 2 = multBary m j ^ 2 + δ (multBary m j) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pertPt]
    ring
  rw [← Real.log_div hp.ne' hγpos.ne']
  have h1 : Real.log (‖pertPt m δ j‖ / |multBary m j|) =
      Real.log ((‖pertPt m δ j‖ / |multBary m j|) ^ 2) / 2 := by
    rw [Real.log_pow]; push_cast; ring
  rw [h1]
  have h2 : (‖pertPt m δ j‖ / |multBary m j|) ^ 2
      = 1 + δ (multBary m j) ^ 2 / multBary m j ^ 2 := by
    rw [div_pow, hsq, sq_abs]
    field_simp
  rw [h2]
  have h3 := Real.log_le_sub_one_of_pos (x := 1 + δ (multBary m j) ^ 2 / multBary m j ^ 2)
    (by positivity)
  have h4 : δ (multBary m j) ^ 2 ≤ 1 / 4 := by
    have := hδ (multBary m j)
    have h0 := abs_nonneg (δ (multBary m j))
    rw [← sq_abs]; nlinarith
  have h5 : δ (multBary m j) ^ 2 / multBary m j ^ 2 ≤ 1 / 4 * (multBary m j)⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv]
    gcongr
  linarith

theorem isGenusOneData_perturbedGammaC {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    IsGenusOneData (perturbedGammaC m δ) (fun w ↦ ((w.re⁻¹ : ℝ) : ℂ)) := by
  have hinj := injective_pertPt hw δ
  have hsum := summable_multBary_inv_sq hw
  rw [perturbedGammaC_eq_range]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact pertPt_ne_zero hw δ j hj
  · rw [← (Equiv.ofInjective _ hinj).summable_iff]
    refine hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.ofInjective_apply]
    have hγpos : 0 < |multBary m j| := abs_pos.mpr (multBary_ne_zero hw j)
    rw [inv_pow, inv_pow, ← sq_abs (multBary m j)]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hγpos.le (abs_multBary_le_norm_pertPt m δ j) 2)
  · rw [← (Equiv.ofInjective _ hinj).summable_iff]
    refine (hsum.mul_left (1 / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.ofInjective_apply, pertPt_re]
    have hγ := multBary_ne_zero hw j
    have : 0 < |multBary m j| := abs_pos.mpr hγ
    have hp := pertPt_ne_zero hw δ j
    have hle := abs_multBary_le_norm_pertPt m δ j
    have heq : ((multBary m j)⁻¹ : ℝ) - (pertPt m δ j)⁻¹ =
        (δ (multBary m j) : ℂ) * I / ((multBary m j : ℂ) * pertPt m δ j) := by
      have hγ' : (multBary m j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
      push_cast
      field_simp
      simp [pertPt]
    rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (multBary m j)⁻¹ ^ 2 * (|multBary m j| * ‖pertPt m δ j‖) ≥ 1 := by
      rw [inv_pow, ← sq_abs (multBary m j), ge_iff_le, ← div_eq_inv_mul,
        le_div_iff₀ (by positivity), one_mul, sq]
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have h2 := hδ (multBary m j)
    nlinarith

theorem differentiable_perturbedF {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) : Differentiable ℂ (perturbedF m C δ) := by
  have h := differentiable_canonicalProd (isGenusOneData_perturbedGammaC hw hδ)
  unfold perturbedF
  fun_prop

/-- Reindexing a canonical product over `range f` by `ℤ`. -/
private theorem hasProd_canonicalProd_range {f : ℤ → ℂ} (hf : Function.Injective f) {c : ℂ → ℂ}
    (h : IsGenusOneData (range f) c) (z : ℂ) :
    HasProd (fun j ↦ genusOneFactor (f j) (c (f j)) z) (canonicalProd (range f) c z) := by
  have := (multipliable_genusOneFactor h z).hasProd
  rw [← (Equiv.ofInjective f hf).hasProd_iff] at this
  exact this

/-- Reindexing `log|P(z)|` over `range f` by `ℤ`. -/
private theorem hasSum_log_norm_canonicalProd_range {f : ℤ → ℂ} (hf : Function.Injective f)
    {c : ℂ → ℂ} (h : IsGenusOneData (range f) c) {z : ℂ} (hz : z ∉ range f) :
    HasSum (fun j ↦ Real.log ‖1 - z / f j‖ + (z * c (f j)).re)
      (Real.log ‖canonicalProd (range f) c z‖) := by
  have := hasSum_log_norm_canonicalProd h hz
  rw [← (Equiv.ofInjective f hf).hasSum_iff] at this
  exact this

/-- `(1 − z/γ̃)/(1 − z/γ) − 1 = z(γ̃ − γ)/(γ̃(γ − z))`, of modulus `≤ |z| γ⁻²` once
`|γ| > 2|z| + 1`. -/
private theorem norm_pert_ratio_sub_one_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) {z : ℂ} {j : ℤ}
    (hj : 2 * ‖z‖ + 1 < |multBary m j|) :
    ‖(1 - z / pertPt m δ j) / (1 - z / (multBary m j : ℂ)) - 1‖ ≤
      ‖z‖ * (multBary m j)⁻¹ ^ 2 := by
  have hγ := multBary_ne_zero hw j
  have hγ' : (multBary m j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hp := pertPt_ne_zero hw δ j
  have hle := abs_multBary_le_norm_pertPt m δ j
  have hγz : ‖(multBary m j : ℂ) - z‖ ≥ |multBary m j| / 2 := by
    have := norm_sub_norm_le (multBary m j : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hγz0 : (multBary m j : ℂ) - z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hγz; linarith [abs_pos.mpr hγ]
  have : 1 - z / (multBary m j : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hγ']
    exact fun h ↦ hγz0 (by rw [h, sub_self])
  have heq : (1 - z / pertPt m δ j) / (1 - z / (multBary m j : ℂ)) - 1 =
      z * ((δ (multBary m j) : ℂ) * I) / (pertPt m δ j * ((multBary m j : ℂ) - z)) := by
    have hpγ : pertPt m δ j - (multBary m j : ℂ) = (δ (multBary m j) : ℂ) * I := by
      simp [pertPt]
    rw [← hpγ]
    field_simp
    ring
  rw [heq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs]
  have : 0 < |multBary m j| := abs_pos.mpr hγ
  have hden : |multBary m j| ^ 2 / 2 ≤ ‖pertPt m δ j‖ * ‖(multBary m j : ℂ) - z‖ := by
    calc |multBary m j| ^ 2 / 2 = |multBary m j| * (|multBary m j| / 2) := by ring
      _ ≤ _ := mul_le_mul hle hγz (by positivity) (norm_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have hu : (multBary m j)⁻¹ ^ 2 * |multBary m j| ^ 2 = 1 := by
    rw [sq_abs, ← mul_pow, inv_mul_cancel₀ hγ, one_pow]
  have h1 := hδ (multBary m j)
  have : 0 ≤ (multBary m j)⁻¹ ^ 2 := sq_nonneg _
  have h3 := norm_nonneg z
  have h4 : ‖z‖ * (multBary m j)⁻¹ ^ 2 * (|multBary m j| ^ 2 / 2) ≤
      ‖z‖ * (multBary m j)⁻¹ ^ 2 * (‖pertPt m δ j‖ * ‖(multBary m j : ℂ) - z‖) :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  have h5 : ‖z‖ * (multBary m j)⁻¹ ^ 2 * (|multBary m j| ^ 2 / 2) = ‖z‖ / 2 := by
    rw [mul_assoc, ← mul_div_assoc, hu]
    ring
  nlinarith [abs_nonneg (δ (multBary m j))]

/-- The ratios `(1 − z/γ̃_j)/(1 − z/γ_j)` form an absolutely convergent product. -/
private theorem multipliable_pert_ratio {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (z : ℂ) :
    Multipliable fun j : ℤ ↦ (1 - z / pertPt m δ j) / (1 - z / (multBary m j : ℂ)) := by
  have hsum := summable_multBary_inv_sq hw
  have hev : ∀ᶠ j in cofinite, 2 * ‖z‖ + 1 < |multBary m j| := by
    have h0 : (0 : ℝ) < (2 * ‖z‖ + 1) ^ 2 := by positivity
    filter_upwards [hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (inv_pos.mpr h0))]
      with j hj
    have hγ := multBary_ne_zero hw j
    rw [inv_pow, inv_lt_inv₀ (by positivity) h0, ← sq_abs (multBary m j)] at hj
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hj
  have hs : Summable fun j : ℤ ↦
      ‖(1 - z / pertPt m δ j) / (1 - z / (multBary m j : ℂ)) - 1‖ := by
    refine Summable.of_norm_bounded_eventually (hsum.mul_left ‖z‖) ?_
    filter_upwards [hev] with j hj
    rw [norm_norm]
    exact norm_pert_ratio_sub_one_le hw hδ hj
  simpa using multipliable_one_add_of_summable hs

/-- The paper's formula `F̃ = F ∏_{γ ∈ Γ} (1 − z/(γ + iδ_γ))/(1 − z/γ)` off `Γ`; the product
converges absolutely (each factor is `1 + O(|z|/γ²)`, NOTEBOOK N-05). -/
theorem perturbedF_eq_mul_tprod {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) {z : ℂ} (hz : z ∉ multGammaC m) :
    perturbedF m C δ z = multF m C z *
      ∏' γ : multGamma m, (1 - z / (((γ : ℝ) : ℂ) + (δ γ : ℂ) * I)) / (1 - z / ((γ : ℝ) : ℂ)) := by
  have hg := isGenusOneData_perturbedGammaC hw hδ
  have hg0 := isGenusOneData_multGammaC hw
  rw [perturbedGammaC_eq_range] at hg
  rw [multGammaC_eq_range] at hg0 hz
  have hzγ : ∀ j : ℤ, z ≠ (multBary m j : ℂ) := fun j h ↦ hz ⟨j, h.symm⟩
  -- the product of the ratios, indexed by `ℤ`
  have hprod : ∏' γ : multGamma m,
      (1 - z / (((γ : ℝ) : ℂ) + (δ γ : ℂ) * I)) / (1 - z / ((γ : ℝ) : ℂ)) =
      ∏' j : ℤ, (1 - z / pertPt m δ j) / (1 - z / (multBary m j : ℂ)) :=
    ((Equiv.ofInjective _ (strictMono_multBary hw).injective).tprod_eq
      (fun γ : multGamma m ↦
        (1 - z / (((γ : ℝ) : ℂ) + (δ γ : ℂ) * I)) / (1 - z / ((γ : ℝ) : ℂ)))).symm
  rw [hprod]
  have h1 := hasProd_canonicalProd_range (injective_pertPt hw δ) hg z
  have h2 := hasProd_canonicalProd_range (injective_ofReal_multBary hw) hg0 z
  have h3 := (multipliable_pert_ratio hw hδ z).hasProd
  have h4 := h2.mul h3
  have hfun : (fun j : ℤ ↦ genusOneFactor (multBary m j : ℂ) (multBary m j : ℂ)⁻¹ z *
      ((1 - z / pertPt m δ j) / (1 - z / (multBary m j : ℂ)))) =
      fun j ↦ genusOneFactor (pertPt m δ j) ((((pertPt m δ j).re)⁻¹ : ℝ) : ℂ) z := by
    funext j
    have hγ' : (multBary m j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multBary_ne_zero hw j)
    have : 1 - z / (multBary m j : ℂ) ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hγ']
      exact hzγ j
    simp only [genusOneFactor, pertPt_re]
    push_cast
    field_simp
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hzγ j).symm)
  rw [hfun] at h4
  unfold perturbedF multF
  rw [perturbedGammaC_eq_range, multGammaC_eq_range, h1.unique h4, mul_assoc]

/-- **Lemma 3's estimates (2) and (3) in one formula** (blueprint Lemma 1.5):
`log|F(z)| − U(z) = log min(1, dist(z, Γ)) + O(1)` off `Γ`. -/
private theorem exists_abs_log_norm_multF_sub_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (C : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, z ∉ multGammaC m →
      |Real.log ‖multF m C z‖ - multU m C z - Real.log (min 1 (infDist z (multGammaC m)))| ≤
        K := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h2⟩ := multF_estimate_two hw C
  have ha := hw.pos
  have hb : 0 < b := ha.trans_le hw.le_b
  refine ⟨max |Real.log c₁| |Real.log c₂| + Real.log (1 / a + 1) + Real.pi / (2 * a),
    fun z hz ↦ ?_⟩
  have hF : multF m C z ≠ 0 := by
    rw [Ne, multF_eq_zero_iff hw]
    rintro ⟨γ, hγ, rfl⟩
    exact hz ⟨γ, hγ, rfl⟩
  have hFpos : 0 < ‖multF m C z‖ := norm_pos_iff.mpr hF
  have hne : (multGammaC m).Nonempty := ⟨_, ⟨multBary m 0, ⟨0, rfl⟩, rfl⟩⟩
  have hK1 : 0 ≤ Real.log (1 / a + 1) :=
    Real.log_nonneg (by have : 0 < 1 / a := by positivity
                        linarith)
  have hK2 : 0 ≤ Real.pi / (2 * a) := by positivity
  have hK0 : 0 ≤ max |Real.log c₁| |Real.log c₂| := le_max_of_le_left (abs_nonneg _)
  rcases le_or_gt |z.im| 1 with hy | hy
  · obtain ⟨hl, hu⟩ := h2 z hy
    set D := infDist z (multGammaC m) with hDdef
    set X := ‖multF m C z‖ * Real.exp (-multU m C z) with hXdef
    have hX : 0 < X := by positivity
    have hD : 0 < D := by
      rcases (infDist_nonneg (x := z) (s := multGammaC m)).lt_or_eq with h | h
      · exact h
      · have h' : D = 0 := by rw [hDdef]; exact h.symm
        rw [h', mul_zero] at hu
        linarith
    have hlogX : Real.log X = Real.log ‖multF m C z‖ - multU m C z := by
      rw [hXdef, Real.log_mul hFpos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hl' : Real.log c₁ + Real.log D ≤ Real.log X := by
      rw [← Real.log_mul hc₁.ne' hD.ne']
      exact Real.log_le_log (by positivity) hl
    have hu' : Real.log X ≤ Real.log c₂ + Real.log D := by
      rw [← Real.log_mul hc₂.ne' hD.ne']
      exact Real.log_le_log hX hu
    have hDle : D ≤ 1 / a + 1 := by
      set k := multIdx m z.re
      have hk := multIdx_mem hw z.re
      have hγk := multBary_mem hw k
      have hI := multPt_succ_sub_bounds hw k
      have hg : 0 ≤ a / (2 * b ^ 2) := by positivity
      have hx : |z.re - multBary m k| ≤ 1 / a := by
        rw [abs_le]
        constructor <;> linarith
      calc D ≤ dist z (multBary m k : ℂ) :=
            infDist_le_dist_of_mem ⟨multBary m k, ⟨k, rfl⟩, rfl⟩
        _ = ‖z - (multBary m k : ℂ)‖ := dist_eq_norm _ _
        _ ≤ |(z - (multBary m k : ℂ)).re| + |(z - (multBary m k : ℂ)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 1 / a + 1 := by
            simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
            linarith
    have hmin : Real.log (min 1 D) ≤ Real.log D ∧
        Real.log D ≤ Real.log (min 1 D) + Real.log (1 / a + 1) := by
      rcases le_total D 1 with h | h
      · rw [min_eq_right h]
        exact ⟨le_rfl, by linarith⟩
      · rw [min_eq_left h, Real.log_one, zero_add]
        exact ⟨Real.log_nonneg h, Real.log_le_log hD hDle⟩
    rw [← hlogX, abs_le]
    have e1 := neg_abs_le (Real.log c₁)
    have e2 := le_abs_self (Real.log c₂)
    have e3 := le_max_left |Real.log c₁| |Real.log c₂|
    have e4 := le_max_right |Real.log c₁| |Real.log c₂|
    constructor <;> linarith [hmin.1, hmin.2]
  · have hy0 : z.im ≠ 0 := by
      intro h
      rw [h, abs_zero] at hy
      linarith
    have hG := log_norm_multF_sub_multU_eq_multG hw C hy0
    have hGle := norm_multG_le hw hy0
    have hD : 1 ≤ infDist z (multGammaC m) := by
      rw [le_infDist hne]
      rintro _ ⟨γ, -, rfl⟩
      rw [dist_eq_norm]
      calc (1 : ℝ) ≤ |z.im| := hy.le
        _ = |(z - (γ : ℂ)).im| := by simp
        _ ≤ _ := Complex.abs_im_le_norm _
    rw [min_eq_left hD, Real.log_one, sub_zero, hG, abs_neg]
    have : |(multG m z).re| ≤ Real.pi / (2 * a) :=
      (Complex.abs_re_le_norm _).trans (hGle.trans (div_le_self (by positivity) hy.le))
    linarith

/-- **Estimate (2)–(3) for `F̃`**: `log|F̃(z)| − U(z) = log min(1, dist(z, Γ̃)) + O(1)` off
`Γ ∪ Γ̃` (from `multF_estimate_two`, `log_norm_multF_sub_multU_eq_multG`, `norm_multG_le` and a
first-order estimate of `log|F̃/F|`, `HAPerturb.lean`).  The constant does not depend on `δ`. -/
theorem exists_abs_log_norm_perturbedF_sub_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (C : ℝ) :
    ∃ K : ℝ, ∀ δ : ℝ → ℝ, (∀ t, |δ t| ≤ 1 / 2) →
      ∀ z : ℂ, z ∉ multGammaC m → z ∉ perturbedGammaC m δ →
      |Real.log ‖perturbedF m C δ z‖ - multU m C z -
          Real.log (min 1 (infDist z (perturbedGammaC m δ)))| ≤ K := by
  obtain ⟨KF, hKF⟩ := exists_abs_log_norm_multF_sub_le hw C
  obtain ⟨Ke, hKe⟩ := exists_abs_tsum_log_norm_sub_le hw
  have hsum := summable_multBary_inv_sq hw
  refine ⟨KF + Ke + 1 / 8 * ∑' j : ℤ, (multBary m j)⁻¹ ^ 2, fun δ hδ z hz hz' ↦ ?_⟩
  have hg := isGenusOneData_perturbedGammaC hw hδ
  have hg0 := isGenusOneData_multGammaC hw
  have hKFz := hKF z hz
  -- `log|F̃|` and `log|F|` through the products
  have hP' : canonicalProd (perturbedGammaC m δ) (fun w ↦ ((w.re⁻¹ : ℝ) : ℂ)) z ≠ 0 := by
    rw [Ne, canonicalProd_eq_zero_iff hg]; exact hz'
  have hP : canonicalProd (multGammaC m) (fun w ↦ w⁻¹) z ≠ 0 := by
    rw [Ne, canonicalProd_eq_zero_iff hg0]; exact hz
  have hF' : Real.log ‖perturbedF m C δ z‖ = (-(multKappa m : ℂ) * z + multBeta m C).re +
      Real.log ‖canonicalProd (perturbedGammaC m δ) (fun w ↦ ((w.re⁻¹ : ℝ) : ℂ)) z‖ :=
    log_norm_exp_mul _ _ _ _ hP'
  have hF : Real.log ‖multF m C z‖ = (-(multKappa m : ℂ) * z + multBeta m C).re +
      Real.log ‖canonicalProd (multGammaC m) (fun w ↦ w⁻¹) z‖ :=
    log_norm_exp_mul _ _ _ _ hP
  rw [hF'] at ⊢
  rw [hF] at hKFz
  rw [perturbedGammaC_eq_range] at hg hz' hP' ⊢
  rw [multGammaC_eq_range] at hg0 hz hP hKFz
  have hzγ : ∀ j : ℤ, z ≠ (multBary m j : ℂ) := fun j h ↦ hz ⟨j, h.symm⟩
  have hzp : ∀ j : ℤ, z ≠ pertPt m δ j := fun j h ↦ hz' ⟨j, h.symm⟩
  obtain ⟨hes, heK⟩ := hKe δ hδ z hzγ hzp
  have heK' : |(∑' j : ℤ, (Real.log ‖z - pertPt m δ j‖ - Real.log ‖z - (multBary m j : ℂ)‖)) -
      Real.log (min 1 (infDist z (range (pertPt m δ)))) +
      Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))| ≤ Ke := heK
  have hes' : Summable fun j : ℤ ↦
      Real.log ‖z - pertPt m δ j‖ - Real.log ‖z - (multBary m j : ℂ)‖ := hes
  -- the termwise identity
  have h12 := (hasSum_log_norm_canonicalProd_range (injective_pertPt hw δ) hg hz').sub
    (hasSum_log_norm_canonicalProd_range (injective_ofReal_multBary hw) hg0 hz)
  have hterm : ∀ j : ℤ, (Real.log ‖1 - z / pertPt m δ j‖ +
        (z * ((((pertPt m δ j).re)⁻¹ : ℝ) : ℂ)).re) -
      (Real.log ‖1 - z / (multBary m j : ℂ)‖ + (z * (multBary m j : ℂ)⁻¹).re) =
      (Real.log ‖z - pertPt m δ j‖ - Real.log ‖z - (multBary m j : ℂ)‖) -
        (Real.log ‖pertPt m δ j‖ - Real.log ‖(multBary m j : ℂ)‖) := by
    intro j
    have hp := pertPt_ne_zero hw δ j
    have hγ' : (multBary m j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multBary_ne_zero hw j)
    have e1 : ‖1 - z / pertPt m δ j‖ = ‖z - pertPt m δ j‖ / ‖pertPt m δ j‖ := by
      rw [one_sub_div hp, norm_div, norm_sub_rev]
    have e2 : ‖1 - z / (multBary m j : ℂ)‖ = ‖z - (multBary m j : ℂ)‖ / ‖(multBary m j : ℂ)‖ := by
      rw [one_sub_div hγ', norm_div, norm_sub_rev]
    rw [e1, e2, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hzp j)))
      (norm_ne_zero_iff.mpr hp), Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hzγ j)))
      (norm_ne_zero_iff.mpr hγ'), pertPt_re]
    push_cast
    ring
  simp only [hterm] at h12
  have hc := fun j ↦ log_norm_pertPt_sub_bounds hw hδ j
  have hcs : Summable fun j : ℤ ↦ Real.log ‖pertPt m δ j‖ - Real.log ‖(multBary m j : ℂ)‖ :=
    (hsum.mul_left (1 / 8)).of_nonneg_of_le (fun j ↦ (hc j).1) (fun j ↦ (hc j).2)
  have hcle : ∑' j : ℤ, (Real.log ‖pertPt m δ j‖ - Real.log ‖(multBary m j : ℂ)‖) ≤
      1 / 8 * ∑' j : ℤ, (multBary m j)⁻¹ ^ 2 := by
    rw [← tsum_mul_left]
    exact hcs.tsum_le_tsum (fun j ↦ (hc j).2) (hsum.mul_left _)
  have hc0 : 0 ≤ ∑' j : ℤ, (Real.log ‖pertPt m δ j‖ - Real.log ‖(multBary m j : ℂ)‖) :=
    tsum_nonneg fun j ↦ (hc j).1
  have hsumeq := h12.unique (hes'.hasSum.sub hcs.hasSum)
  rw [abs_le] at hKFz heK' ⊢
  constructor <;> linarith

/-- Upper bound `|F̃| ≤ K e^U` off `Γ`. -/
theorem exists_norm_perturbedF_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, z ∉ multGammaC m → ‖perturbedF m C δ z‖ ≤ K * Real.exp (multU m C z) := by
  obtain ⟨K, hK⟩ := exists_abs_log_norm_perturbedF_sub_le hw C
  replace hK := hK δ hδ
  refine ⟨Real.exp K, fun z hz ↦ ?_⟩
  have hg := isGenusOneData_perturbedGammaC hw hδ
  by_cases hz' : z ∈ perturbedGammaC m δ
  · have h0 : perturbedF m C δ z = 0 := by
      rw [perturbedF, (canonicalProd_eq_zero_iff hg).mpr hz', mul_zero]
    rw [h0, norm_zero]
    positivity
  · have hF : perturbedF m C δ z ≠ 0 := by
      rw [perturbedF]
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (by rw [Ne, canonicalProd_eq_zero_iff hg]; exact hz')
    have h := (abs_le.mp (hK z hz hz')).2
    have hmin : Real.log (min 1 (infDist z (perturbedGammaC m δ))) ≤ 0 :=
      Real.log_nonpos (le_min zero_le_one infDist_nonneg) (min_le_left _ _)
    rw [← Real.exp_log (norm_pos_iff.mpr hF), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Lower bound `|F̃| ≥ c e^U` at distance `≥ d` from `Γ̃` (off `Γ`). -/
theorem exists_norm_perturbedF_ge {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z ∉ multGammaC m → (∀ γ ∈ perturbedGammaC m δ, d ≤ ‖z - γ‖) →
      c * Real.exp (multU m C z) ≤ ‖perturbedF m C δ z‖ := by
  obtain ⟨K, hK⟩ := exists_abs_log_norm_perturbedF_sub_le hw C
  replace hK := hK δ hδ
  refine ⟨min 1 d * Real.exp (-K), by positivity, fun z hz hzd ↦ ?_⟩
  have hg := isGenusOneData_perturbedGammaC hw hδ
  have hz' : z ∉ perturbedGammaC m δ := fun h ↦ by
    have := hzd z h
    rw [sub_self, norm_zero] at this
    linarith
  have hF : perturbedF m C δ z ≠ 0 := by
    rw [perturbedF]
    exact mul_ne_zero (Complex.exp_ne_zero _) (by rw [Ne, canonicalProd_eq_zero_iff hg]; exact hz')
  have hne : (perturbedGammaC m δ).Nonempty :=
    ⟨_, ⟨multBary m 0, ⟨0, rfl⟩, rfl⟩⟩
  have hD : d ≤ infDist z (perturbedGammaC m δ) := by
    rw [le_infDist hne]
    intro γ hγ
    rw [dist_eq_norm]
    exact hzd γ hγ
  have hmin : Real.log (min 1 d) ≤ Real.log (min 1 (infDist z (perturbedGammaC m δ))) :=
    Real.log_le_log (by positivity) (min_le_min le_rfl hD)
  have h := (abs_le.mp (hK z hz hz')).1
  rw [← Real.exp_log (norm_pos_iff.mpr hF), ← Real.exp_log (lt_min zero_lt_one hd : 0 < min 1 d),
    ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-! ## Uniform separation of `Λ ∩ ℂ^±` -/

/-- **`B^±` are interpolating Blaschke products** (p. 408), in the form used:
`Σ_{λ ≠ λ₀, same side} log ρ(λ₀, λ) ≥ −C` for all `λ₀ ∈ Λ`.  From M06 `exists_uniformSep` for
`Λ ∩ ℂ⁺` and for the reflection of `Λ ∩ ℂ⁻`; pseudo-hyperbolic separation comes from
`IsSeparated.isHypSeparated`. -/
theorem exists_neg_le_tsum_log_pseudoHyp {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    ∃ C : ℝ, ∀ w₀ ∈ Λ,
      -C ≤ ∑' w : sameSide Λ w₀, Real.log (pseudoHyp w₀ w) := by
  have hB := isBlaschkeSeq_of_carleson hsep hC hreal
  have hH := hsep.isHypSeparated
  set Λp := Λ ∩ {v : ℂ | 0 < v.im} with hΛp
  set Λm := Λ ∩ {v : ℂ | v.im < 0} with hΛm
  have hBp : IsBlaschkeSeq Λp := hB.mono inter_subset_left
  obtain ⟨δp, hδp, hup⟩ := exists_uniformSep (Λ := Λp) (fun w hw ↦ hw.2) hBp
    (isTwoSidedCarlesonSeq_mono hC inter_subset_left) (hH.mono inter_subset_left)
  have hcup : ∀ w ∈ conj '' Λm, 0 < w.im := by
    rintro _ ⟨v, hv, rfl⟩
    rw [Complex.conj_im]
    exact neg_pos.mpr hv.2
  have hBc : IsBlaschkeSeq (conj '' Λm) := (hB.mono inter_subset_left).image_conj
  obtain ⟨δm, hδm, hum⟩ := exists_uniformSep hcup hBc
    (isTwoSidedCarlesonSeq_image_conj (isTwoSidedCarlesonSeq_mono hC inter_subset_left))
    (isHypSeparated_image_conj (hH.mono inter_subset_left))
  have hmin : 0 < min δp δm := lt_min hδp hδm
  refine ⟨-Real.log (min δp δm), fun w₀ hw₀ ↦ ?_⟩
  rw [neg_neg]
  rcases lt_or_gt_of_ne (hreal w₀ hw₀) with hneg | hpos
  · -- `w₀` in the lower half-plane: reflect
    have hS : sameSide Λ w₀ = Λm \ {w₀} := by
      ext v
      simp only [sameSide, hΛm, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv, hv'⟩, hne⟩
        exact ⟨⟨hv, by nlinarith⟩, hne⟩
      · rintro ⟨⟨hv, hv'⟩, hne⟩
        exact ⟨⟨hv, mul_pos_of_neg_of_neg hv' hneg⟩, hne⟩
    have hinj : Function.Injective (starRingEnd ℂ) := RingHom.injective _
    have himg : conj '' (Λm \ {w₀}) = conj '' Λm \ {conj w₀} := by
      rw [image_sdiff hinj, image_singleton]
    have hpc : ∀ v : ℂ, pseudoHyp (conj w₀) (conj v) = pseudoHyp w₀ v := fun v ↦ by
      simp only [pseudoHyp, Complex.conj_conj, ← map_sub, Complex.norm_conj]
      rw [← Complex.norm_conj ((starRingEnd ℂ) w₀ - v), map_sub, Complex.conj_conj]
    have hw₀c : 0 < (conj w₀).im := by rw [Complex.conj_im]; exact neg_pos.mpr hneg
    have hsum := hasSum_log_pseudoHyp (Λ := conj '' Λm \ {conj w₀})
      (fun w hw ↦ hcup w hw.1) (hBc.mono sdiff_subset) hw₀c (by simp)
    have heq : ∑' w : sameSide Λ w₀, Real.log (pseudoHyp w₀ w) =
        ∑' w : ↥(conj '' Λm \ {conj w₀}), Real.log (pseudoHyp (conj w₀) w) := by
      rw [hS, ← himg, tsum_image (fun w ↦ Real.log (pseudoHyp (conj w₀) w)) hinj.injOn]
      exact tsum_congr fun v ↦ by rw [hpc]
    rw [heq, hsum.tsum_eq]
    have hmem : conj w₀ ∈ conj '' Λm := ⟨w₀, ⟨hw₀, hneg⟩, rfl⟩
    calc Real.log (min δp δm) ≤ Real.log δm := Real.log_le_log hmin (min_le_right _ _)
      _ ≤ _ := Real.log_le_log hδm (hum _ hmem)
  · have hS : sameSide Λ w₀ = Λp \ {w₀} := by
      ext v
      simp only [sameSide, hΛp, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv, hv'⟩, hne⟩
        exact ⟨⟨hv, (mul_pos_iff_of_pos_right hpos).mp hv'⟩, hne⟩
      · rintro ⟨⟨hv, hv'⟩, hne⟩
        exact ⟨⟨hv, mul_pos hv' hpos⟩, hne⟩
    rw [hS]
    have hsum := hasSum_log_pseudoHyp (Λ := Λp \ {w₀}) (fun w hw ↦ hw.1.2)
      (hBp.mono sdiff_subset) hpos (by simp)
    rw [hsum.tsum_eq]
    calc Real.log (min δp δm) ≤ Real.log δp := Real.log_le_log hmin (min_le_left _ _)
      _ ≤ _ := Real.log_le_log hδp (hup w₀ ⟨hw₀, hpos⟩)

/-! ## Step 4: `H_Λ = F̃ F_A` -/

/-- The paper's `F_A` with the corrected convergence factors `c(h_λ, Re λ)` (NOTEBOOK N-04). -/
def suffE (A R : ℝ) (Λ : Set ℂ) : ℂ → ℂ :=
  canonicalProd Λ fun w ↦ (suffConv A R w : ℂ)

/-- `H_Λ = F̃ F_A` (p. 408), for the density `m = suffWeight τ ε A R Λ` and the perturbation `δ`. -/
def suffH (τ ε A R : ℝ) (Λ : Set ℂ) (δ : ℝ → ℝ) (z : ℂ) : ℂ :=
  perturbedF (suffWeight τ ε A R Λ) 0 δ z * suffE A R Λ z

section suffH

variable {τ ε A R d : ℝ} {Λ : Set ℂ} {δ : ℝ → ℝ}

theorem differentiable_suffH (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    Differentiable ℂ (suffH τ ε A R Λ δ) := by
  have hw := isMultWeight_suffWeight hsep.countable hε hR.le hm
  exact (differentiable_perturbedF hw hδ 0).mul
    (differentiable_canonicalProd (isGenusOneData_suffConv hsep hC hreal A hR))

theorem suffH_eq_zero (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hR : 0 < R) {w : ℂ} (hw : w ∈ Λ) :
    suffH τ ε A R Λ δ w = 0 := by
  rw [suffH, suffE, (canonicalProd_eq_zero_iff (isGenusOneData_suffConv hsep hC hreal A hR)).mpr
    hw, mul_zero]

/-- **Upper bound** `|H(z)| ≤ C e^{(τ−ε)|Im z|}` on `ℂ` (off the countable set `Λ ∪ Γ ∪ Γ̃` from
`log|F̃| − U ≤ K`, `log|F_A| ≤ Φ` and `Ψ ≤ C`; everywhere by continuity and density). -/
theorem exists_norm_suffH_le (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hA : 0 < A) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    ∃ C : ℝ, ∀ z : ℂ, ‖suffH τ ε A R Λ δ z‖ ≤ C * Real.exp ((τ - ε) * |z.im|) := by
  have hw := isMultWeight_suffWeight hsep.countable hε hR.le hm
  obtain ⟨K, hK⟩ := exists_norm_perturbedF_le hw hδ 0
  obtain ⟨C₀, hC₀⟩ := suffPsi_le hsep hC hreal hA hR τ ε
  have hgA := isGenusOneData_suffConv hsep hC hreal A hR
  refine ⟨max K 0 * Real.exp C₀, ?_⟩
  -- off the countable set `Λ ∪ Γ`
  have hoff : ∀ z : ℂ, z ∉ Λ → z ∉ multGammaC (suffWeight τ ε A R Λ) →
      ‖suffH τ ε A R Λ δ z‖ ≤ max K 0 * Real.exp C₀ * Real.exp ((τ - ε) * |z.im|) := by
    intro z hzΛ hzΓ
    have h1 : ‖perturbedF (suffWeight τ ε A R Λ) 0 δ z‖ ≤
        max K 0 * Real.exp (multU (suffWeight τ ε A R Λ) 0 z) :=
      (hK z hzΓ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hFA : suffE A R Λ z ≠ 0 := by
      rw [suffE, Ne, canonicalProd_eq_zero_iff hgA]; exact hzΛ
    have h2 : ‖suffE A R Λ z‖ ≤ Real.exp (suffPhi Λ (suffConv A R) z) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hFA)]
      exact Real.exp_le_exp.mpr (log_norm_canonicalProd_le_suffPhi hgA hzΛ)
    have h3 := hC₀ z
    simp only [suffPsi] at h3
    rw [suffH, norm_mul]
    calc ‖perturbedF (suffWeight τ ε A R Λ) 0 δ z‖ * ‖suffE A R Λ z‖
        ≤ max K 0 * Real.exp (multU (suffWeight τ ε A R Λ) 0 z) *
            Real.exp (suffPhi Λ (suffConv A R) z) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = max K 0 * Real.exp (multU (suffWeight τ ε A R Λ) 0 z +
            suffPhi Λ (suffConv A R) z) := by rw [Real.exp_add]; ring
      _ ≤ max K 0 * Real.exp (C₀ + (τ - ε) * |z.im|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_max_right _ _)
      _ = max K 0 * Real.exp C₀ * Real.exp ((τ - ε) * |z.im|) := by rw [Real.exp_add]; ring
  -- everywhere, by density and continuity
  have hcount : (Λ ∪ multGammaC (suffWeight τ ε A R Λ)).Countable :=
    hsep.countable.union ((countable_range _).image _)
  have hdense : Dense (Λ ∪ multGammaC (suffWeight τ ε A R Λ))ᶜ := hcount.dense_compl ℝ
  have hcont : Continuous (suffH τ ε A R Λ δ) :=
    (differentiable_suffH hsep hC hreal hε hR hm hδ).continuous
  have hclosed : IsClosed {z : ℂ |
      ‖suffH τ ε A R Λ δ z‖ ≤ max K 0 * Real.exp C₀ * Real.exp ((τ - ε) * |z.im|)} :=
    isClosed_le hcont.norm (by fun_prop)
  have hsub : (Λ ∪ multGammaC (suffWeight τ ε A R Λ))ᶜ ⊆ {z : ℂ |
      ‖suffH τ ε A R Λ δ z‖ ≤ max K 0 * Real.exp C₀ * Real.exp ((τ - ε) * |z.im|)} :=
    fun z hz ↦ hoff z (fun h ↦ hz (Or.inl h)) (fun h ↦ hz (Or.inr h))
  have := hclosed.closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at this
  exact fun z ↦ this (mem_univ z)

/-- **Lower bound** `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ` (p. 408). -/
theorem exists_norm_deriv_suffH_ge (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hA : 0 < A) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2)
    (hd : 0 < d)
    (hδΛ : ∀ γ ∈ multGamma (suffWeight τ ε A R Λ), ∀ w ∈ Λ,
      d ≤ ‖(γ : ℂ) + (δ γ : ℂ) * I - w‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Λ,
      c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv (suffH τ ε A R Λ δ) w‖ := by
  have hw := isMultWeight_suffWeight hsep.countable hε hR.le hm
  obtain ⟨c, hc, hcF⟩ := exists_norm_perturbedF_ge hw hδ 0 hd
  obtain ⟨C₁, hC₁⟩ := suffPsi_ge hsep hC hreal hA hR τ ε
  obtain ⟨Cu, hCu⟩ := exists_neg_le_tsum_log_pseudoHyp hsep hC hreal
  have hgA := isGenusOneData_suffConv hsep hC hreal A hR
  refine ⟨c * Real.exp (-C₁ - Cu) / 2, by positivity, fun w₀ hw₀ ↦ ?_⟩
  set s₀ := |w₀.im|
  have hs₀ : 0 < s₀ := abs_pos.mpr (hreal w₀ hw₀)
  set m := suffWeight τ ε A R Λ
  -- `H'(w₀) = F̃(w₀) F_A'(w₀)`
  have hderiv : deriv (suffH τ ε A R Λ δ) w₀ =
      perturbedF m 0 δ w₀ * deriv (suffE A R Λ) w₀ := by
    have hF := (differentiable_perturbedF hw hδ 0 w₀).hasDerivAt
    have hE := (differentiable_canonicalProd hgA w₀).hasDerivAt
    have hH : HasDerivAt (suffH τ ε A R Λ δ)
        (deriv (perturbedF m 0 δ) w₀ * suffE A R Λ w₀ +
          perturbedF m 0 δ w₀ * deriv (suffE A R Λ) w₀) w₀ := hF.mul hE
    rw [hH.deriv, show suffE A R Λ w₀ = 0 from (canonicalProd_eq_zero_iff hgA).mpr hw₀,
      mul_zero, zero_add]
  -- `|F̃(w₀)| ≥ c e^{U(w₀)}`
  have hw₀Γ : w₀ ∉ multGammaC m := by
    rintro ⟨γ, -, h⟩
    exact hreal w₀ hw₀ (by rw [← h]; simp)
  have hF := hcF w₀ hw₀Γ (by
    rintro _ ⟨t, ht, rfl⟩
    rw [norm_sub_rev]
    exact hδΛ t ht w₀ hw₀)
  -- `log|F_A'(w₀)|`
  have hE'ne : deriv (suffE A R Λ) w₀ ≠ 0 := deriv_canonicalProd_ne_zero hgA hw₀
  have hlog := log_norm_deriv_canonicalProd hgA hreal hw₀
  have hΨ := hC₁ w₀ hw₀
  have hU := hCu w₀ hw₀
  simp only [suffPsi] at hΨ
  set L := Real.log ‖deriv (suffE A R Λ) w₀‖ with hLdef
  have hL : Real.log (min 1 (2 * s₀)) - Real.log (2 * s₀) - C₁ - Cu + (τ - ε) * s₀ -
      multU m 0 w₀ ≤ L := by
    rw [hLdef]
    unfold suffE
    rw [hlog]
    linarith
  have hE' : Real.exp L = ‖deriv (suffE A R Λ) w₀‖ := Real.exp_log (norm_pos_iff.mpr hE'ne)
  have hmin : 0 < min 1 (2 * s₀) := lt_min zero_lt_one (by positivity)
  -- the factor `min(1, 2s₀)/(2s₀) ≥ 1/(2(1 + s₀))`
  have hfac : 1 / (2 * (1 + s₀)) ≤ min 1 (2 * s₀) / (2 * s₀) := by
    rcases le_total 1 (2 * s₀) with h | h
    · rw [min_eq_left h]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [min_eq_right h, div_self (by positivity)]
      rw [div_le_one (by positivity)]
      linarith
  have hQ : Real.exp (Real.log (min 1 (2 * s₀)) - Real.log (2 * s₀) - C₁ - Cu + (τ - ε) * s₀) =
      min 1 (2 * s₀) / (2 * s₀) * Real.exp (-C₁ - Cu) * Real.exp ((τ - ε) * s₀) := by
    rw [show Real.log (min 1 (2 * s₀)) - Real.log (2 * s₀) - C₁ - Cu + (τ - ε) * s₀ =
      Real.log (min 1 (2 * s₀) / (2 * s₀)) + (-C₁ - Cu) + (τ - ε) * s₀ by
        rw [Real.log_div hmin.ne' (by positivity)]; ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  rw [hderiv, norm_mul, ← hE']
  calc c * Real.exp (-C₁ - Cu) / 2 * Real.exp ((τ - ε) * s₀) / (1 + s₀)
      = c * (1 / (2 * (1 + s₀)) * Real.exp (-C₁ - Cu) * Real.exp ((τ - ε) * s₀)) := by
        field_simp
    _ ≤ c * (min 1 (2 * s₀) / (2 * s₀) * Real.exp (-C₁ - Cu) * Real.exp ((τ - ε) * s₀)) := by
        gcongr
    _ = c * Real.exp (multU m 0 w₀) * Real.exp (Real.log (min 1 (2 * s₀)) - Real.log (2 * s₀) -
          C₁ - Cu + (τ - ε) * s₀ - multU m 0 w₀) := by
        have hsub := Real.exp_sub (Real.log (min 1 (2 * s₀)) - Real.log (2 * s₀) - C₁ - Cu +
          (τ - ε) * s₀) (multU m 0 w₀)
        rw [hsub, hQ]
        field_simp
    _ ≤ ‖perturbedF m 0 δ w₀‖ * Real.exp L := by
        refine mul_le_mul hF (Real.exp_le_exp.mpr hL) (Real.exp_pos _).le (norm_nonneg _)

end suffH

/-- **The function `H_Λ`** (pp. 407–408), in the form used on p. 410: for `Λ` separated, two-sided
Carleson, `D⁺(Λ) < τ/π` and `Λ ∩ ℝ = ∅`, there are `0 < ε < τ` and an entire `H` vanishing on `Λ`
with `|H(z)| ≤ C e^{(τ−ε)|Im z|}` and `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ`. -/
theorem exists_HA {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi))
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    ∃ (H : ℂ → ℂ) (ε C c : ℝ), 0 < ε ∧ ε < τ ∧ 0 < c ∧ Differentiable ℂ H ∧
      (∀ w ∈ Λ, H w = 0) ∧ (∀ z : ℂ, ‖H z‖ ≤ C * Real.exp ((τ - ε) * |z.im|)) ∧
      ∀ w ∈ Λ, c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv H w‖ := by
  obtain ⟨ε, A, R, hε, hετ, hA, hR, hm⟩ := exists_suffParams hτ hC hD
  obtain ⟨δ, d, hd, hδ, hδΛ⟩ := exists_perturbation (multGamma (suffWeight τ ε A R Λ)) hsep
  obtain ⟨C, hCb⟩ := exists_norm_suffH_le hsep hC hreal hε hA hR hm hδ
  obtain ⟨c, hc, hcb⟩ := exists_norm_deriv_suffH_ge hsep hC hreal hε hA hR hm hδ hd hδΛ
  exact ⟨suffH τ ε A R Λ δ, ε, C, c, hε, hετ, hc,
    differentiable_suffH hsep hC hreal hε hR hm hδ,
    fun w hw ↦ suffH_eq_zero hsep hC hreal hR hw, hCb, hcb⟩

end OCS
