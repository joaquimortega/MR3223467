/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Defs

/-!
# Sequences of real points: splitting, enumeration, densities, extension of data

No function theory here. See `blueprint/M02_Sequences.md`.

## Implementation notes

* The density lemmas about displacements, finite sets and half sequences all follow from one private
  comparison lemma, `density_transfer`.
* In `exists_union_lowerDensity_pos` the hypothesis on intervals with at most two points is used to
  bound the number of points of `Λ` in intervals of length one. It is mathematically redundant: the
  bound `D⁺(Λ) < d` already gives such a bound.
-/

open Set Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {Λ Γ : Set ℝ} {ε η : ℝ}

/-! ### Separation and splitting -/

theorem IsSeparated.mono (h : IsSeparated Γ) (hs : Λ ⊆ Γ) : IsSeparated Λ := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ h x (hs hx) y (hs hy) hxy⟩

/-- A separated set and a point at positive distance. -/
protected theorem IsSeparated.insert (h : IsSeparated Λ) (ξ : ℝ) : IsSeparated (insert ξ Λ) := by
  by_cases hξ : ξ ∈ Λ
  · rwa [insert_eq_of_mem hξ]
  obtain ⟨δ, hδ, h⟩ := h
  have key : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ ∀ x ∈ Λ, η ≤ |ξ - x| := by
    by_cases hp : ∃ p ∈ Λ, |ξ - p| < δ / 2
    · obtain ⟨p, hp, hpξ⟩ := hp
      have h0 : 0 < |ξ - p| := abs_pos.2 (sub_ne_zero.2 fun e ↦ hξ (e ▸ hp))
      refine ⟨min (|ξ - p|) (δ / 2), lt_min h0 (by positivity),
        (min_le_right _ _).trans (by linarith), fun x hx ↦ ?_⟩
      rcases eq_or_ne p x with rfl | hpx
      · exact min_le_left _ _
      refine (min_le_right _ _).trans ?_
      have h1 := h p hp x hx hpx
      have h2 := abs_sub_le p ξ x
      rw [abs_sub_comm p ξ] at h2
      linarith
    · push Not at hp
      exact ⟨δ / 2, by positivity, by linarith, hp⟩
  obtain ⟨η, hη, hηδ, hξη⟩ := key
  refine ⟨η, hη, ?_⟩
  rintro x (rfl | hx) y (rfl | hy) hxy
  · exact absurd rfl hxy
  · exact hξη y hy
  · rw [abs_sub_comm]
    exact hξη x hx
  · exact hηδ.trans (h x hx y hy hxy)

theorem IsSeparated.finite_inter_Icc (h : IsSeparated Λ) (x y : ℝ) : (Λ ∩ Icc x y).Finite := by
  obtain ⟨δ, hδ, h⟩ := h
  refine Set.Finite.of_finite_image (f := fun z ↦ ⌊z / δ⌋)
    ((finite_Icc ⌊x / δ⌋ ⌊y / δ⌋).subset ?_) ?_
  · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
    exact ⟨Int.floor_le_floor (by gcongr; exact hz.1),
      Int.floor_le_floor (by gcongr; exact hz.2)⟩
  · intro u hu v hv huv
    by_contra hne
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor huv
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h1
    exact absurd (h u hu.1 v hv.1 hne) (not_le.2 h1)

/-- The points of `Λ` that have another point of `Λ` on their left at distance less than `η`. -/
def secondPoints (Λ : Set ℝ) (η : ℝ) : Set ℝ :=
  {y ∈ Λ | ∃ x ∈ Λ, y - η < x ∧ x < y}

/-- If every interval of length `2η` has at most two points of `Λ`, the second points of the close
pairs and the other points are two `η`-separated sequences. -/
theorem separated_diff_secondPoints
    (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) :
    (∀ x ∈ Λ \ secondPoints Λ η, ∀ y ∈ Λ \ secondPoints Λ η, x ≠ y → η ≤ |x - y|) ∧
      ∀ x ∈ secondPoints Λ η, ∀ y ∈ secondPoints Λ η, x ≠ y → η ≤ |x - y| := by
  have key : ∀ x ∈ secondPoints Λ η, ∀ y ∈ secondPoints Λ η, x < y → η ≤ |x - y| := by
    rintro x ⟨hx, x', hx', h1, h2⟩ y ⟨hy, -⟩ hxy
    by_contra! hlt
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hxy)] at hlt
    obtain ⟨u, hu1, hu2⟩ := exists_between (show y - 2 * η < x' by linarith)
    have h3 : ({x', x, y} : Set ℝ) ⊆ Λ ∩ Ioo u (u + 2 * η) := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨hx', hu2, by linarith⟩
      · exact ⟨hx, by linarith, by linarith⟩
      · exact ⟨hy, by linarith, by linarith⟩
    have h4 := (encard_le_encard h3).trans (h u)
    rw [encard_eq_three.2 ⟨x', x, y, h2.ne, (h2.trans hxy).ne, hxy.ne, rfl⟩] at h4
    exact absurd h4 (by decide)
  have key' : ∀ x ∈ Λ \ secondPoints Λ η, ∀ y ∈ Λ \ secondPoints Λ η, x < y → η ≤ |x - y| := by
    rintro x ⟨hx, -⟩ y ⟨hy, hy'⟩ hxy
    by_contra! hlt
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hxy)] at hlt
    exact hy' ⟨hy, x, hx, by linarith, hxy⟩
  constructor
  · intro x hx y hy hne
    rcases hne.lt_or_gt with h | h
    · exact key' x hx y hy h
    · rw [abs_sub_comm]; exact key' y hy x hx h
  · intro x hx y hy hne
    rcases hne.lt_or_gt with h | h
    · exact key x hx y hy h
    · rw [abs_sub_comm]; exact key y hy x hx h

/-- `Λ` is a union of two disjoint separated sequences if and only if the short intervals have at
most two points of `Λ`. -/
theorem exists_separated_union_iff :
    (∃ Λ₁ Λ₂ : Set ℝ, IsSeparated Λ₁ ∧ IsSeparated Λ₂ ∧ Disjoint Λ₁ Λ₂ ∧ Λ = Λ₁ ∪ Λ₂) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2 := by
  constructor
  · rintro ⟨Λ₁, Λ₂, ⟨δ₁, hδ₁, h₁⟩, ⟨δ₂, hδ₂, h₂⟩, -, rfl⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ↦ ?_⟩
    have one : ∀ (M : Set ℝ) (δ : ℝ), min δ₁ δ₂ ≤ δ →
        (∀ u ∈ M, ∀ v ∈ M, u ≠ v → δ ≤ |u - v|) →
        (M ∩ Ioo x (x + min δ₁ δ₂)).encard ≤ 1 := by
      intro M δ hδ hM
      refine encard_le_one_iff.2 fun u v hu hv ↦ ?_
      by_contra hne
      have h1 : |u - v| < min δ₁ δ₂ :=
        abs_sub_lt_iff.2 ⟨by linarith [hu.2.2, hv.2.1], by linarith [hv.2.2, hu.2.1]⟩
      linarith [hM u hu.1 v hv.1 hne]
    rw [union_inter_distrib_right]
    refine (encard_union_le _ _).trans ?_
    exact (add_le_add (one Λ₁ δ₁ (min_le_left _ _) h₁)
      (one Λ₂ δ₂ (min_le_right _ _) h₂)).trans_eq one_add_one_eq_two
  · rintro ⟨ε, hε, h⟩
    have h' := separated_diff_secondPoints (Λ := Λ) (η := ε / 2)
      (by rwa [mul_div_cancel₀ ε two_ne_zero])
    exact ⟨Λ \ secondPoints Λ (ε / 2), secondPoints Λ (ε / 2),
      ⟨ε / 2, half_pos hε, h'.1⟩, ⟨ε / 2, half_pos hε, h'.2⟩, disjoint_sdiff_left,
      (sdiff_union_of_subset (sep_subset _ _)).symm⟩

/-- **Enumeration** of a sequence that is locally finite and unbounded in both directions. -/
theorem exists_strictMono_range_eq (hfin : ∀ x y : ℝ, (Λ ∩ Icc x y).Finite)
    (habove : ¬ BddAbove Λ) (hbelow : ¬ BddBelow Λ) :
    ∃ l : ℤ → ℝ, StrictMono l ∧ range l = Λ := by
  have hne : Nonempty Λ := by
    rcases Λ.eq_empty_or_nonempty with h | h
    · exact absurd (h ▸ bddAbove_empty) habove
    · exact h.to_subtype
  have : NoMaxOrder Λ := ⟨fun a ↦ by
    obtain ⟨b, hb, hab⟩ := not_bddAbove_iff.1 habove a
    exact ⟨⟨b, hb⟩, hab⟩⟩
  have : NoMinOrder Λ := ⟨fun a ↦ by
    obtain ⟨b, hb, hab⟩ := not_bddBelow_iff.1 hbelow a
    exact ⟨⟨b, hb⟩, hab⟩⟩
  have : LocallyFiniteOrder Λ := LocallyFiniteOrder.ofFiniteIcc fun a b ↦
    Set.Finite.of_finite_image (f := Subtype.val)
      ((hfin a b).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z.property, hz.1, hz.2⟩))
      Subtype.val_injective.injOn
  let := LinearLocallyFiniteOrder.succOrder Λ
  let := LinearLocallyFiniteOrder.predOrder Λ
  let e : Λ ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  refine ⟨fun n ↦ (e.symm n : ℝ), fun m n hmn ↦ e.symm.strictMono hmn, ?_⟩
  exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- A line `Re z = c` in the gap `(x, x + η)` which stays away from a set `P` with at most `N`
points in each interval of length one. -/
theorem exists_mem_Ioo_forall_le_abs_sub (N : ℕ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ P : Set ℝ, (∀ x : ℝ, (P ∩ Icc x (x + 1)).encard ≤ N) → ∀ x : ℝ,
      ∃ c : ℝ, x + κ ≤ c ∧ c ≤ x + η - κ ∧ ∀ p ∈ P, κ ≤ |c - p| := by
  set K : ℕ := ⌈η⌉₊ + 1 with hK
  set m : ℕ := N * K
  set h : ℝ := η / (2 * (m + 1)) with hh
  have hh0 : 0 < h := by positivity
  have hmh : ((m : ℝ) + 1) * h = η / 2 := by rw [hh]; field_simp
  refine ⟨min (h / 2) (η / 4), lt_min (half_pos hh0) (by positivity), fun P hP x ↦ ?_⟩
  set κ := min (h / 2) (η / 4)
  have hκ1 : κ ≤ h / 2 := min_le_left _ _
  have hκ2 : κ ≤ η / 4 := min_le_right _ _
  set c : Fin (m + 1) → ℝ := fun j ↦ x + η / 4 + ((j : ℝ) + 1 / 2) * h with hc
  have hcmem : ∀ j, x + η / 4 ≤ c j ∧ c j ≤ x + 3 * η / 4 := by
    intro j
    have hj : (j : ℝ) + 1 ≤ m + 1 := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have h1 : 0 ≤ ((j : ℝ) + 1 / 2) * h := by positivity
    have h2 : ((j : ℝ) + 1 / 2) * h ≤ (m + 1) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh0.le
    simp only [hc]
    constructor <;> linarith
  suffices ∃ j, ∀ p ∈ P, κ ≤ |c j - p| by
    obtain ⟨j, hj⟩ := this
    exact ⟨c j, by linarith [(hcmem j).1], by linarith [(hcmem j).2], hj⟩
  by_contra! hcon
  choose p hpP hp using hcon
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have h1 : |c i - c j| < h := by
      have h2 := abs_sub_le (c i) (p i) (c j)
      rw [abs_sub_comm (p i), hij] at h2
      have h3 := hp i
      rw [hij] at h3
      linarith [hp j]
    have h4 : c i - c j = (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) * h := by
      simp only [hc]; push_cast; ring
    have h5 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
      refine Int.one_le_abs (sub_ne_zero.2 fun e ↦ hne (Fin.ext ?_))
      exact_mod_cast e
    rw [h4, abs_mul, abs_of_pos hh0, ← Int.cast_abs] at h1
    have h6 : (1 : ℝ) ≤ (|((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) := by exact_mod_cast h5
    nlinarith
  have hsub : range p ⊆ P ∩ Icc x (x + K) := by
    rintro _ ⟨j, rfl⟩
    have h1 := abs_lt.1 (hp j)
    have h2 : η ≤ K := by
      rw [hK]; push_cast; linarith [Nat.le_ceil η]
    exact ⟨hpP j, by linarith [(hcmem j).1], by linarith [(hcmem j).2]⟩
  have hall : (P ∩ Icc x (x + K)).encard ≤ m := by
    have h1 : P ∩ Icc x (x + K) ⊆ ⋃ i ∈ Finset.range K, P ∩ Icc (x + i) (x + i + 1) := by
      rintro z ⟨hz, h1, h2⟩
      have h3 : ⌊z - x⌋₊ ≤ K := by
        rw [← Nat.floor_natCast (R := ℝ) K]
        exact Nat.floor_le_floor (by linarith)
      have h4 : (⌊z - x⌋₊ : ℝ) ≤ z - x := Nat.floor_le (by linarith)
      have h5 := Nat.lt_floor_add_one (z - x)
      simp only [mem_iUnion, Finset.mem_range, exists_prop]
      rcases h3.lt_or_eq with h6 | h6
      · exact ⟨_, h6, hz, by linarith, by linarith⟩
      · have hK1 : 1 ≤ K := by omega
        rw [h6] at h4
        refine ⟨K - 1, by omega, hz, ?_⟩
        rw [Nat.cast_sub hK1, Nat.cast_one]
        constructor <;> linarith
    have h2 : ∀ k : ℕ, (⋃ i ∈ Finset.range k, P ∩ Icc (x + i) (x + i + 1)).encard ≤
        (N * k : ℕ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.range_add_one, Finset.set_biUnion_insert]
        refine (encard_union_le _ _).trans ((add_le_add (hP _) ih).trans_eq ?_)
        push_cast
        ring
    exact (encard_le_encard h1).trans (h2 K)
  have h7 := (encard_le_encard hsub).trans hall
  rw [← image_univ, hinj.injOn.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at h7
  have h8 : m + 1 ≤ m := by exact_mod_cast h7
  omega

/-! ### Densities -/

/-- The number of points of `Λ` in the interval `(x, x + R)`. -/
private def cnt (Λ : Set ℝ) (x R : ℝ) : ℝ≥0∞ :=
  ((Λ ∩ Ioo x (x + R)).encard : ℝ≥0∞)

private theorem cnt_mono (h : Λ ⊆ Γ) (x R : ℝ) : cnt Λ x R ≤ cnt Γ x R :=
  ENat.toENNReal_le.2 (encard_le_encard (inter_subset_inter_left _ h))

theorem upperDensity_mono (h : Λ ⊆ Γ) : upperDensity Λ ≤ upperDensity Γ := by
  refine limsup_le_limsup (Eventually.of_forall fun R ↦ ?_)
  exact ENNReal.div_le_div_right (iSup_mono fun x ↦ cnt_mono h x R) _

theorem lowerDensity_mono (h : Λ ⊆ Γ) : lowerDensity Λ ≤ lowerDensity Γ := by
  refine liminf_le_liminf (Eventually.of_forall fun R ↦ ?_)
  exact ENNReal.div_le_div_right (iInf_mono fun x ↦ cnt_mono h x R) _

theorem lowerDensity_le_upperDensity : lowerDensity Λ ≤ upperDensity Λ := by
  refine (liminf_le_liminf (Eventually.of_forall fun R ↦ ?_)).trans (liminf_le_limsup)
  exact ENNReal.div_le_div_right
    ((iInf_le (fun x ↦ cnt Λ x R) 0).trans (le_iSup (fun x ↦ cnt Λ x R) 0)) _

theorem upperDensity_union_le : upperDensity (Λ ∪ Γ) ≤ upperDensity Λ + upperDensity Γ := by
  refine (limsup_le_limsup (Eventually.of_forall fun R ↦ ?_)).trans (ENNReal.limsup_add_le _ _)
  rw [Pi.add_apply, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right (iSup_le fun x ↦ ?_) _
  refine le_trans ?_ (add_le_add (le_iSup (fun x ↦ cnt Λ x R) x) (le_iSup (fun x ↦ cnt Γ x R) x))
  rw [union_inter_distrib_right]
  exact (ENat.toENNReal_le.2 (encard_union_le _ _)).trans_eq (ENat.toENNReal_add _ _)

theorem lt_lowerDensity_iff {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal d < lowerDensity Λ ↔ ∃ d' : ℝ, d < d' ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ x : ℝ, ENNReal.ofReal (d' * R) ≤ ((Λ ∩ Ioo x (x + R)).encard : ℝ≥0∞) := by
  constructor
  · intro h
    obtain ⟨r, -, hdr, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
    have hdr' : d < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hdr).1
    have hr0 : 0 ≤ r := hd.trans hdr'.le
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hr)
    refine ⟨r, hdr', max R₀ 1, lt_max_of_lt_right one_pos, fun R hR x ↦ ?_⟩
    have h1 := (hR₀ R ((le_max_left _ _).trans hR)).le
    have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hR0).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hr0] at h1
    exact h1.trans (iInf_le (fun x ↦ cnt Λ x R) x)
  · rintro ⟨d', hd', R₀, hR₀, h⟩
    refine ((ENNReal.ofReal_lt_ofReal_iff (hd.trans_lt hd')).2 hd').trans_le ?_
    refine le_liminf_of_le (h := eventually_atTop.2 ⟨R₀, fun R hR ↦ ?_⟩)
    have hR0 : 0 < R := hR₀.trans_le hR
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hR0).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (hd.trans hd'.le)]
    exact le_iInf (h R hR)

theorem upperDensity_lt_iff {d : ℝ} (hd : 0 < d) :
    upperDensity Λ < ENNReal.ofReal d ↔ ∃ d' : ℝ, 0 ≤ d' ∧ d' < d ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ,
        ((Λ ∩ Ioo x (x + R)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (d' * R) := by
  constructor
  · intro h
    obtain ⟨r, hr0, hr, hrd⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
    have hrd' : r < d := (ENNReal.ofReal_lt_ofReal_iff hd).1 hrd
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hr)
    refine ⟨r, hr0, hrd', max R₀ 1, lt_max_of_lt_right one_pos, fun R hR x ↦ ?_⟩
    have h1 := (hR₀ R ((le_max_left _ _).trans hR)).le
    have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hR0).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hr0] at h1
    exact (le_iSup (fun x ↦ cnt Λ x R) x).trans h1
  · rintro ⟨d', hd'0, hd', R₀, hR₀, h⟩
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hd).2 hd')
    refine limsup_le_of_le (h := eventually_atTop.2 ⟨R₀, fun R hR ↦ ?_⟩)
    have hR0 : 0 < R := hR₀.trans_le hR
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hR0).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hd'0]
    exact iSup_le (h R hR)

/-- Comparison of densities: if `a` times the number of points of `Λ` in an interval is at most the
number of points of `Γ` in a slightly larger interval, up to a constant, then `a D(Λ) ≤ D(Γ)`. -/
private theorem density_transfer {a c K : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (h : ∀ x R : ℝ, ENNReal.ofReal a * cnt Λ x R ≤ cnt Γ (x - c) (R + 2 * c) + ENNReal.ofReal K) :
    ENNReal.ofReal a * lowerDensity Λ ≤ lowerDensity Γ ∧
      ENNReal.ofReal a * upperDensity Λ ≤ upperDensity Γ := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  constructor
  · refine le_of_forall_lt fun b hb ↦ ?_
    have hbtop : b ≠ ∞ := hb.ne_top
    obtain ⟨d, hd, rfl⟩ : ∃ d : ℝ, 0 ≤ d ∧ b = ENNReal.ofReal d :=
      ⟨b.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hbtop).symm⟩
    have h1 : ENNReal.ofReal (d / a) < lowerDensity Λ := by
      rw [ENNReal.ofReal_div_of_pos ha]
      exact ENNReal.div_lt_of_lt_mul' hb
    obtain ⟨d', hd', R₀, hR₀, h2⟩ := (lt_lowerDensity_iff (div_nonneg hd ha.le)).1 h1
    have had : d < a * d' := by rwa [div_lt_iff₀' ha] at hd'
    set e := (d + a * d') / 2 with he
    have hde : d < e := by rw [he]; linarith
    have hea : 0 < a * d' - e := by rw [he]; linarith
    refine (lt_lowerDensity_iff hd).2 ⟨e, hde, max (R₀ + 2 * c)
      ((2 * c * (a * d') + K) / (a * d' - e)), lt_max_of_lt_left (by linarith), fun R hR x ↦ ?_⟩
    have hR1 : R₀ + 2 * c ≤ R := (le_max_left _ _).trans hR
    have hR2 := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hea] at hR2
    have h3 := h2 (R - 2 * c) (by linarith) (x + c)
    have h4 := h (x + c) (R - 2 * c)
    rw [add_sub_cancel_right, sub_add_cancel] at h4
    have h5 := (mul_le_mul_right h3 (ENNReal.ofReal a)).trans h4
    rw [← ENNReal.ofReal_mul ha.le] at h5
    refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := K))).1 (le_trans ?_ h5)
    rw [← ENNReal.ofReal_add (mul_nonneg (hd.trans hde.le) (by linarith)) hK]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨r, -, hr, hrb⟩ := ENNReal.lt_iff_exists_real_btwn.1 hb
    refine le_trans ?_ hrb.le
    have hr0 : 0 < r := ENNReal.ofReal_pos.1 (pos_of_gt hr)
    obtain ⟨d', hd'0, hd', R₀, hR₀, h2⟩ := (upperDensity_lt_iff hr0).1 hr
    set e := (d' + r) / 2 with he
    have hde : d' < e := by rw [he]; linarith
    have her : e < r := by rw [he]; linarith
    have he0 : 0 ≤ e := hd'0.trans hde.le
    have h6 : upperDensity Λ < ENNReal.ofReal (r / a) := by
      refine (upperDensity_lt_iff (div_pos hr0 ha)).2 ⟨e / a, div_nonneg he0 ha.le,
        (div_lt_div_iff_of_pos_right ha).2 her, max R₀ ((2 * c * d' + K) / (e - d')),
        lt_max_of_lt_left hR₀, fun R hR x ↦ ?_⟩
      have hR1 : R₀ ≤ R := (le_max_left _ _).trans hR
      have hR2 := (le_max_right _ _).trans hR
      rw [div_le_iff₀ (sub_pos.2 hde)] at hR2
      have h3 := h2 (R + 2 * c) (by linarith) (x - c)
      have h4 := (h x R).trans (add_le_add_left h3 (ENNReal.ofReal K))
      rw [← ENNReal.ofReal_add (mul_nonneg hd'0 (by linarith)) hK] at h4
      have h5 : ENNReal.ofReal a * cnt Λ x R ≤ ENNReal.ofReal a * ENNReal.ofReal (e / a * R) := by
        rw [← ENNReal.ofReal_mul ha.le, ← mul_assoc, mul_div_cancel₀ e ha.ne']
        exact h4.trans (ENNReal.ofReal_le_ofReal (by linarith))
      exact (ENNReal.mul_le_mul_iff_right ha0 ENNReal.ofReal_ne_top).1 h5
    rw [ENNReal.ofReal_div_of_pos ha] at h6
    rw [mul_comm]
    exact ENNReal.mul_le_of_le_div h6.le

theorem lowerDensity_diff_finite {T : Set ℝ} (hT : T.Finite) :
    lowerDensity (Λ \ T) = lowerDensity Λ := by
  refine le_antisymm (lowerDensity_mono sdiff_subset) ?_
  have h := (density_transfer (Λ := Λ) (Γ := Λ \ T) (a := 1) (c := 0) (K := T.ncard)
    one_pos le_rfl (Nat.cast_nonneg _) fun x R ↦ ?_).1
  · rwa [ENNReal.ofReal_one, one_mul] at h
  have h1 : Λ ∩ Ioo x (x + R) ⊆ ((Λ \ T) ∩ Ioo x (x + R)) ∪ T := by
    intro z hz
    by_cases hzT : z ∈ T
    · exact Or.inr hzT
    · exact Or.inl ⟨⟨hz.1, hzT⟩, hz.2⟩
  have h2 := (encard_le_encard h1).trans (encard_union_le _ _)
  rw [← hT.cast_ncard_eq] at h2
  rw [ENNReal.ofReal_one, one_mul, mul_zero, add_zero, sub_zero, ENNReal.ofReal_natCast]
  exact (ENat.toENNReal_le.2 h2).trans_eq (ENat.toENNReal_add _ _)

/-- Both densities are unchanged by an injective displacement of bounded size. -/
private theorem density_image_of_abs_sub_le {φ : ℝ → ℝ} (hφ : InjOn φ Λ)
    (h : ∀ x ∈ Λ, |φ x - x| ≤ ε) :
    upperDensity (φ '' Λ) = upperDensity Λ ∧ lowerDensity (φ '' Λ) = lowerDensity Λ := by
  set c := max ε 0 + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hφc : ∀ z ∈ Λ, -c < φ z - z ∧ φ z - z < c := fun z hz ↦
    abs_lt.1 ((h z hz).trans_lt (by rw [hc]; linarith [le_max_left ε 0]))
  have h1 := density_transfer (Λ := Λ) (Γ := φ '' Λ) (a := 1) (c := c) (K := 0) one_pos hc0
    le_rfl fun x R ↦ by
      rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, add_zero]
      refine ENat.toENNReal_le.2 ?_
      rw [← (hφ.mono inter_subset_left).encard_image]
      refine encard_le_encard ?_
      rintro _ ⟨z, ⟨hz, hz1, hz2⟩, rfl⟩
      have := hφc z hz
      exact ⟨mem_image_of_mem φ hz, by linarith, by linarith⟩
  have h2 := density_transfer (Λ := φ '' Λ) (Γ := Λ) (a := 1) (c := c) (K := 0) one_pos hc0
    le_rfl fun x R ↦ by
      rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, add_zero]
      refine ENat.toENNReal_le.2 ((encard_le_encard (?_ : _ ⊆
        φ '' (Λ ∩ Ioo (x - c) (x - c + (R + 2 * c))))).trans (encard_image_le _ _))
      rintro _ ⟨⟨z, hz, rfl⟩, hz1, hz2⟩
      have := hφc z hz
      exact ⟨z, ⟨hz, by linarith, by linarith⟩, rfl⟩
  simp only [ENNReal.ofReal_one, one_mul] at h1 h2
  exact ⟨le_antisymm h2.2 h1.2, le_antisymm h2.1 h1.1⟩

/-- Moving every point by at most `ε`, injectively, does not change the densities. -/
theorem upperDensity_image_of_abs_sub_le {φ : ℝ → ℝ} (hφ : InjOn φ Λ)
    (h : ∀ x ∈ Λ, |φ x - x| ≤ ε) : upperDensity (φ '' Λ) = upperDensity Λ := by
  exact (density_image_of_abs_sub_le hφ h).1

theorem lowerDensity_image_of_abs_sub_le {φ : ℝ → ℝ} (hφ : InjOn φ Λ)
    (h : ∀ x ∈ Λ, |φ x - x| ≤ ε) : lowerDensity (φ '' Λ) = lowerDensity Λ := by
  exact (density_image_of_abs_sub_le hφ h).2

theorem lowerDensity_image_const_mul {r : ℝ} (hr : 0 < r) :
    lowerDensity ((fun x ↦ r * x) '' Λ) = lowerDensity Λ / ENNReal.ofReal r := by
  have hcnt : ∀ x R : ℝ, cnt ((fun x ↦ r * x) '' Λ) x R = cnt Λ (x / r) (R / r) := by
    intro x R
    have h1 : (fun x ↦ r * x) '' Λ ∩ Ioo x (x + R) =
        (fun x ↦ r * x) '' (Λ ∩ Ioo (x / r) (x / r + R / r)) := by
      rw [image_inter_preimage (fun x ↦ r * x) Λ (Ioo x (x + R)) |>.symm,
        preimage_const_mul_Ioo₀ _ _ hr, add_div]
    rw [cnt, cnt, h1, (mul_right_injective₀ hr.ne').encard_image]
  have hinf : ∀ R : ℝ, (⨅ x, cnt ((fun x ↦ r * x) '' Λ) x R) = ⨅ x, cnt Λ x (R / r) := by
    intro R
    simp_rw [hcnt]
    exact (Equiv.divRight₀ r hr.ne').iInf_comp (g := fun x ↦ cnt Λ x (R / r))
  set g : ℝ → ℝ≥0∞ := fun R ↦ (⨅ x, cnt Λ x R) / ENNReal.ofReal R with hg
  have hmap : map (fun R ↦ R / r) atTop = atTop := by
    have := (OrderIso.divRight₀ r hr).map_atTop
    exact this
  have hg' : liminf (fun R ↦ g (R / r)) atTop = lowerDensity Λ := by
    change liminf (g ∘ fun R ↦ R / r) atTop = liminf g atTop
    rw [liminf_comp, hmap]
  rw [← hg', ENNReal.div_eq_inv_mul,
    ← ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hr).ne')]
  refine liminf_congr (Eventually.of_forall fun R ↦ ?_)
  change (⨅ x, cnt ((fun x ↦ r * x) '' Λ) x R) / ENNReal.ofReal R = _
  rw [hinf, hg]
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have h1 : ENNReal.ofReal R = ENNReal.ofReal r * ENNReal.ofReal (R / r) := by
    rw [← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ R hr.ne']
  simp only [div_eq_mul_inv] at h1 ⊢
  rw [h1, ENNReal.mul_inv (Or.inl hr0) (Or.inl ENNReal.ofReal_ne_top), mul_left_comm]

/-- A sequence of positive lower density has a point in every interval of a fixed length. -/
theorem exists_nonempty_inter_Ioo_of_lowerDensity_pos (h : 0 < lowerDensity Λ) :
    ∃ G : ℝ, 0 < G ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + G)).Nonempty := by
  obtain ⟨d', hd', R₀, hR₀, h'⟩ := (lt_lowerDensity_iff le_rfl).1 (by rwa [ENNReal.ofReal_zero])
  refine ⟨R₀, hR₀, fun x ↦ ?_⟩
  have h1 := (ENNReal.ofReal_pos.2 (mul_pos hd' hR₀)).trans_le (h' R₀ le_rfl x)
  rw [← encard_ne_zero]
  intro h0
  rw [h0] at h1
  simp at h1

/-- Counting in the two halves of an increasing sequence. -/
private theorem encard_half {l : ℤ → ℝ} (hl : StrictMono l) (i : ℤ)
    (hfin : ∀ x y : ℝ, (range l ∩ Icc x y).Finite) (x y : ℝ) :
    ∃ p n : ℕ, ((range fun k : ℤ ↦ l (2 * k + i)) ∩ Ioo x y).encard = p ∧
      (range l ∩ Ioo x y).encard = n ∧ 2 * p ≤ n + 1 ∧ n ≤ 2 * p + 1 := by
  have h1 : (range fun k : ℤ ↦ l (2 * k + i)) ∩ Ioo x y =
      (fun k : ℤ ↦ l (2 * k + i)) '' ((fun k : ℤ ↦ 2 * k + i) ⁻¹' (l ⁻¹' Ioo x y)) := by
    rw [inter_comm, ← image_preimage_eq_inter_range]
    rfl
  have h2 : range l ∩ Ioo x y = l '' (l ⁻¹' Ioo x y) := by
    rw [inter_comm, ← image_preimage_eq_inter_range]
  have hinj : Function.Injective fun k : ℤ ↦ l (2 * k + i) :=
    hl.injective.comp fun a b hab ↦ by simpa using hab
  rw [h1, h2, hinj.encard_image, hl.injective.encard_image]
  have hS : (l ⁻¹' Ioo x y).Finite := by
    refine Set.Finite.of_finite_image ((hfin x y).subset ?_) hl.injective.injOn
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨mem_range_self k, Ioo_subset_Icc_self hk⟩
  rcases (l ⁻¹' Ioo x y).eq_empty_or_nonempty with h0 | h0
  · exact ⟨0, 0, by simp [h0], by simp [h0], by omega, by omega⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image _ id hS h0
  obtain ⟨M, hM, hmax⟩ := exists_max_image _ id hS h0
  have hmM : m ≤ M := hmin M hM
  have hI : l ⁻¹' Ioo x y = ↑(Finset.Icc m M) := by
    ext k
    rw [Finset.coe_Icc]
    refine ⟨fun hk ↦ ⟨hmin k hk, hmax k hk⟩, fun hk ↦ ?_⟩
    exact ⟨(show x < l m from hm.1).trans_le (hl.monotone hk.1),
      (hl.monotone hk.2).trans_lt (show l M < y from hM.2)⟩
  have hJ : (fun k : ℤ ↦ 2 * k + i) ⁻¹' (l ⁻¹' Ioo x y) =
      ↑(Finset.Icc ((m - i + 1) / 2) ((M - i) / 2)) := by
    ext k
    rw [hI]
    simp only [Finset.coe_Icc, mem_preimage, mem_Icc]
    omega
  refine ⟨_, _, by rw [hJ, encard_coe_eq_coe_finsetCard],
    by rw [hI, encard_coe_eq_coe_finsetCard], ?_, ?_⟩ <;>
  · simp only [Int.card_Icc]
    omega

/-- The two halves `{l (2k)}`, `{l (2k+1)}` of an increasing sequence have half its densities. -/
theorem density_half {l : ℤ → ℝ} (hl : StrictMono l) (i : ℤ)
    (hfin : ∀ x y : ℝ, (range l ∩ Icc x y).Finite) :
    upperDensity (range fun k : ℤ ↦ l (2 * k + i)) = upperDensity (range l) / 2 ∧
      lowerDensity (range fun k : ℤ ↦ l (2 * k + i)) = lowerDensity (range l) / 2 := by
  set A := range fun k : ℤ ↦ l (2 * k + i)
  have key : ∀ x R : ℝ, 2 * cnt A x R ≤ cnt (range l) x R + 1 ∧
      cnt (range l) x R ≤ 2 * cnt A x R + 1 := by
    intro x R
    obtain ⟨p, n, hp, hn, h1, h2⟩ := encard_half hl i hfin x (x + R)
    rw [cnt, cnt, hp, hn]
    simp only [ENat.toENNReal_coe]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have h1 := density_transfer (Λ := A) (Γ := range l) (a := 2) (c := 0) (K := 1) two_pos le_rfl
    zero_le_one fun x R ↦ by
      rw [mul_zero, add_zero, sub_zero, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      exact (key x R).1
  have h2 := density_transfer (Λ := range l) (Γ := A) (a := 2⁻¹) (c := 0) (K := 2⁻¹)
    (by norm_num) le_rfl (by norm_num) fun x R ↦ by
      rw [mul_zero, add_zero, sub_zero, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      refine (mul_le_mul_right (key x R).2 _).trans_eq ?_
      rw [mul_add, mul_one, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_mul]
  rw [ENNReal.ofReal_ofNat] at h1
  rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h2
  have half : ∀ u v : ℝ≥0∞, 2 * u ≤ v → 2⁻¹ * v ≤ u → u = v / 2 := by
    intro u v h h'
    refine le_antisymm ?_ ?_
    · rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
      exact h
    · rwa [ENNReal.div_eq_inv_mul]
  exact ⟨half _ _ h1.2 h2.2, half _ _ h1.1 h2.1⟩

/-- **Corollary 5**, the geometric part: a sequence with `D⁺(Λ) < d` can be completed to one with
positive lower density, without points close to `Λ`. -/
theorem exists_union_lowerDensity_pos {d : ℝ} (hd : 0 < d)
    (hΛ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2)
    (hD : upperDensity Λ < ENNReal.ofReal d) :
    ∃ T : Set ℝ, Disjoint Λ T ∧ IsSeparated T ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Λ, ∀ t ∈ T, κ ≤ |x - t|) ∧
      upperDensity (Λ ∪ T) < ENNReal.ofReal d ∧ 0 < lowerDensity (Λ ∪ T) := by
  obtain ⟨ε, hε, h2⟩ := hΛ
  obtain ⟨d', hd'0, hd', R₀, hR₀, hup⟩ := (upperDensity_lt_iff hd).1 hD
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x : ℝ, (Λ ∩ Icc x (x + 1)).encard ≤ N := by
    obtain ⟨Λ₁, Λ₂, ⟨δ₁, hδ₁, h₁⟩, ⟨δ₂, hδ₂, h₂⟩, -, rfl⟩ :=
      exists_separated_union_iff.2 ⟨ε, hε, h2⟩
    have one : ∀ (M : Set ℝ) (δ : ℝ), 0 < δ → (∀ u ∈ M, ∀ v ∈ M, u ≠ v → δ ≤ |u - v|) →
        ∃ N : ℕ, ∀ x : ℝ, (M ∩ Icc x (x + 1)).encard ≤ N := by
      intro M δ hδ hM
      refine ⟨⌊1 / δ⌋₊ + 2, fun x ↦ ?_⟩
      have hinj : InjOn (fun z ↦ ⌊(z - x) / δ⌋₊) (M ∩ Icc x (x + 1)) := by
        intro u hu v hv huv
        by_contra hne
        have hu0 : 0 ≤ (u - x) / δ := div_nonneg (by linarith [hu.2.1]) hδ.le
        have hv0 : 0 ≤ (v - x) / δ := div_nonneg (by linarith [hv.2.1]) hδ.le
        have h3 : ⌊(u - x) / δ⌋ = ⌊(v - x) / δ⌋ := by
          rw [← Int.natCast_floor_eq_floor hu0, ← Int.natCast_floor_eq_floor hv0]
          exact congrArg _ huv
        have h4 := Int.abs_sub_lt_one_of_floor_eq_floor h3
        rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ, div_lt_one hδ] at h4
        exact absurd (hM u hu.1 v hv.1 hne) (not_le.2 h4)
      have hsub : (fun z ↦ ⌊(z - x) / δ⌋₊) '' (M ∩ Icc x (x + 1)) ⊆
          ↑(Finset.range (⌊1 / δ⌋₊ + 2)) := by
        rintro _ ⟨z, hz, rfl⟩
        have : ⌊(z - x) / δ⌋₊ ≤ ⌊1 / δ⌋₊ :=
          Nat.floor_le_floor (by gcongr; linarith [hz.2.2])
        rw [Finset.coe_range, mem_Iio]
        change ⌊(z - x) / δ⌋₊ < ⌊1 / δ⌋₊ + 2
        omega
      rw [← hinj.encard_image]
      refine (encard_le_encard hsub).trans_eq ?_
      rw [encard_coe_eq_coe_finsetCard, Finset.card_range]
    obtain ⟨N₁, hN₁⟩ := one Λ₁ δ₁ hδ₁ h₁
    obtain ⟨N₂, hN₂⟩ := one Λ₂ δ₂ hδ₂ h₂
    refine ⟨N₁ + N₂, fun x ↦ ?_⟩
    rw [union_inter_distrib_right, Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (hN₁ x) (hN₂ x))
  set L : ℝ := max 4 (4 / (d - d'))
  have hL4 : 4 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hdd : 0 < d - d' := sub_pos.2 hd'
  have hLd : 1 / L < d - d' := by
    have h1 : 4 / (d - d') ≤ L := le_max_right _ _
    rw [div_le_iff₀ hdd] at h1
    rw [div_lt_iff₀ hL0]
    linarith
  obtain ⟨κ, hκ, hgap⟩ := exists_mem_Ioo_forall_le_abs_sub N one_pos
  choose t ht1 ht2 ht3 using fun j : ℤ ↦ hgap Λ hN (j * L)
  have hsep : ∀ i j : ℤ, i < j → 3 ≤ t j - t i := by
    intro i j hij
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h3 := mul_le_mul_of_nonneg_right h1 hL0.le
    linarith [ht1 j, ht2 i]
  have htinj : Function.Injective t := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · linarith [hsep i j h]
    · exact h
    · linarith [hsep j i h]
  have hdist : ∀ x ∈ Λ, ∀ s ∈ range t, κ ≤ |x - s| := by
    rintro x hx _ ⟨j, rfl⟩
    rw [abs_sub_comm]
    exact ht3 j x hx
  have hcount : ∀ x R : ℝ, 1 ≤ R → cnt (range t) x R ≤ ENNReal.ofReal (R / L + 2) ∧
      ENNReal.ofReal (R / L - 2) ≤ cnt (range t) x R := by
    intro x R hR
    have e1 : (x + R) / L - (x - 1) / L = R / L + 1 / L := by ring
    have e2 : (x + R - 1) / L - x / L = R / L - 1 / L := by ring
    have hL1 : 1 / L ≤ 1 := (div_le_one hL0).2 (by linarith)
    constructor
    · have hsub : range t ∩ Ioo x (x + R) ⊆
          t '' ↑(Finset.Icc ⌈(x - 1) / L⌉ ⌊(x + R) / L⌋) := by
        rintro _ ⟨⟨j, rfl⟩, h1, h2⟩
        refine ⟨j, ?_, rfl⟩
        rw [Finset.coe_Icc, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hL0,
          le_div_iff₀ hL0]
        constructor <;> linarith [ht1 j, ht2 j]
      have h3 := (encard_le_encard hsub).trans (encard_image_le _ _)
      rw [encard_coe_eq_coe_finsetCard] at h3
      refine (ENat.toENNReal_le.2 h3).trans ?_
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : (x - 1) / L ≤ (x + R) / L := by gcongr; linarith
      have h5 : ⌈(x - 1) / L⌉ ≤ ⌊(x + R) / L⌋ + 1 := by
        refine Int.ceil_le.2 (h4.trans ?_)
        push_cast
        exact (Int.lt_floor_add_one _).le
      have h6 := Int.card_Icc_of_le _ _ h5
      have h7 : ((Finset.Icc ⌈(x - 1) / L⌉ ⌊(x + R) / L⌋).card : ℝ) =
          ⌊(x + R) / L⌋ + 1 - ⌈(x - 1) / L⌉ := by exact_mod_cast h6
      rw [h7]
      linarith [Int.floor_le ((x + R) / L), Int.le_ceil ((x - 1) / L)]
    · have hsub : t '' ↑(Finset.Icc ⌈x / L⌉ ⌊(x + R - 1) / L⌋) ⊆ range t ∩ Ioo x (x + R) := by
        rintro _ ⟨j, hj, rfl⟩
        rw [Finset.coe_Icc, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hL0,
          le_div_iff₀ hL0] at hj
        exact ⟨mem_range_self j, by linarith [ht1 j, hj.1], by linarith [ht2 j, hj.2]⟩
      have h3 := encard_le_encard hsub
      rw [htinj.encard_image, encard_coe_eq_coe_finsetCard] at h3
      refine le_trans ?_ (ENat.toENNReal_le.2 h3)
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 := Int.self_le_toNat (⌊(x + R - 1) / L⌋ + 1 - ⌈x / L⌉)
      rw [← Int.card_Icc] at h6
      have h7 : (⌊(x + R - 1) / L⌋ : ℝ) + 1 - ⌈x / L⌉ ≤
          ((Finset.Icc ⌈x / L⌉ ⌊(x + R - 1) / L⌋).card : ℝ) := by exact_mod_cast h6
      linarith [Int.lt_floor_add_one ((x + R - 1) / L), Int.ceil_lt_add_one (x / L)]
  refine ⟨range t, ?_, ⟨3, three_pos, ?_⟩, ⟨κ, hκ, hdist⟩, ?_, ?_⟩
  · refine disjoint_left.2 fun x hx hxt ↦ ?_
    have := hdist x hx x hxt
    rw [sub_self, abs_zero] at this
    linarith
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_trichotomy i j with h | h | h
    · rw [abs_sub_comm]
      exact (hsep i j h).trans (le_abs_self _)
    · exact absurd (congrArg t h) hne
    · exact (hsep j i h).trans (le_abs_self _)
  · set e := (d' + 1 / L + d) / 2 with he
    have he1 : d' + 1 / L < e := by rw [he]; linarith
    have he2 : e < d := by rw [he]; linarith
    have he0 : 0 ≤ e := (add_nonneg hd'0 (by positivity)).trans he1.le
    refine (upperDensity_lt_iff hd).2 ⟨e, he0, he2, max (max R₀ 1) (2 / (e - (d' + 1 / L))),
      lt_max_of_lt_left (lt_max_of_lt_left hR₀), fun R hR x ↦ ?_⟩
    have hR1 : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hR2 : 1 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hR3 := (le_max_right _ _).trans hR
    rw [div_le_iff₀ (sub_pos.2 he1)] at hR3
    have h3 : cnt (Λ ∪ range t) x R ≤ cnt Λ x R + cnt (range t) x R := by
      rw [cnt, union_inter_distrib_right]
      exact (ENat.toENNReal_le.2 (encard_union_le _ _)).trans_eq (ENat.toENNReal_add _ _)
    refine h3.trans ((add_le_add (hup R hR1 x) (hcount x R hR2).1).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hd'0 (by linarith)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : R / L = 1 / L * R := by ring
    linarith
  · have h0 : ENNReal.ofReal 0 < lowerDensity (range t) := by
      refine (lt_lowerDensity_iff le_rfl).2 ⟨1 / (2 * L), by positivity, 4 * L, by positivity,
        fun R hR x ↦ ?_⟩
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcount x R (by linarith)).2
      have h1 : 4 ≤ R / L := (le_div_iff₀ hL0).2 hR
      have h2 : 1 / (2 * L) * R = R / L / 2 := by ring
      linarith
    rw [ENNReal.ofReal_zero] at h0
    exact h0.trans_le (lowerDensity_mono subset_union_right)

/-! ### Extension of data -/

/-- A Lipschitz function on a closed subset of the line extends to the line with the same constant
(also for complex values: it is affine in the gaps). -/
theorem exists_lipschitz_extension {a : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hc : IsClosed Λ)
    (h : ∀ x ∈ Λ, ∀ y ∈ Λ, ‖a x - a y‖ ≤ M * |x - y|) :
    ∃ b : ℝ → ℂ, (∀ x ∈ Λ, b x = a x) ∧ ∀ x y : ℝ, ‖b x - b y‖ ≤ M * |x - y| := by
  classical
  set p : ℝ → ℝ := fun x ↦ sSup (Λ ∩ Iic x) with hp
  set q : ℝ → ℝ := fun x ↦ sInf (Λ ∩ Ici x) with hq
  set b : ℝ → ℂ := fun x ↦
    if (Λ ∩ Iic x).Nonempty then
      if (Λ ∩ Ici x).Nonempty then
        a (p x) + (((x - p x) / (q x - p x) : ℝ) : ℂ) * (a (q x) - a (p x))
      else a (p x)
    else if (Λ ∩ Ici x).Nonempty then a (q x) else 0 with hb
  have hbΛ : ∀ x ∈ Λ, b x = a x := by
    intro x hx
    have h1 : p x = x := IsGreatest.csSup_eq ⟨⟨hx, self_mem_Iic⟩, fun z hz ↦ hz.2⟩
    have h2 : q x = x := IsLeast.csInf_eq ⟨⟨hx, self_mem_Ici⟩, fun z hz ↦ hz.2⟩
    have h3 : (Λ ∩ Iic x).Nonempty := ⟨x, hx, self_mem_Iic⟩
    have h4 : (Λ ∩ Ici x).Nonempty := ⟨x, hx, self_mem_Ici⟩
    simp only [hb, h1, h2, h3, h4, ite_true, sub_self, zero_div, Complex.ofReal_zero, zero_mul,
      add_zero]
  -- the increment of the affine function in a gap
  have haff : ∀ s u v : ℝ, u ∈ Λ → v ∈ Λ → u < v → 0 ≤ s →
      ‖((s / (v - u) : ℝ) : ℂ) * (a v - a u)‖ ≤ M * s := by
    intro s u v hu hv huv hs
    have h1 := h v hv u hu
    rw [abs_of_pos (sub_pos.2 huv)] at h1
    have h2 : 0 ≤ s / (v - u) := div_nonneg hs (sub_pos.2 huv).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
    refine (mul_le_mul_of_nonneg_left h1 h2).trans_eq ?_
    have := (sub_pos.2 huv).ne'
    field_simp
  have hleft : ∀ x u : ℝ, x ≤ u → u ∈ Λ → (∀ z ∈ Λ, x ≤ z → u ≤ z) →
      ‖b x - b u‖ ≤ M * (u - x) := by
    intro x u hxu hu hmin
    rcases hxu.eq_or_lt with rfl | hlt
    · simp
    have h2 : q x = u := IsLeast.csInf_eq ⟨⟨hu, hxu⟩, fun z hz ↦ hmin z hz.1 hz.2⟩
    have h4 : (Λ ∩ Ici x).Nonempty := ⟨u, hu, hxu⟩
    rw [hbΛ u hu]
    by_cases h3 : (Λ ∩ Iic x).Nonempty
    · have hpx : p x ∈ Λ ∩ Iic x :=
        (hc.inter isClosed_Iic).csSup_mem h3 ⟨x, fun z hz ↦ hz.2⟩
      have hpx' : p x < x := by
        refine lt_of_le_of_ne hpx.2 fun e ↦ ?_
        have := hmin x (e ▸ hpx.1) le_rfl
        linarith
      have hpu : p x < u := hpx'.trans hlt
      have e : b x - a u = -((((u - x) / (u - p x) : ℝ) : ℂ) * (a u - a (p x))) := by
        have h5 : ((u - x) / (u - p x) : ℝ) = 1 - (x - p x) / (u - p x) := by
          have := (sub_pos.2 hpu).ne'
          field_simp
          ring
        simp only [hb, h2, h3, h4, ite_true]
        rw [h5]
        push_cast
        ring
      rw [e, norm_neg]
      exact haff _ _ _ hpx.1 hu hpu (sub_nonneg.2 hxu)
    · have : b x = a u := by simp only [hb, h2, h3, h4, ite_true, ite_false]
      rw [this, sub_self, norm_zero]
      exact mul_nonneg hM (sub_nonneg.2 hxu)
  have hright : ∀ v y : ℝ, v ≤ y → v ∈ Λ → (∀ z ∈ Λ, z ≤ y → z ≤ v) →
      ‖b v - b y‖ ≤ M * (y - v) := by
    intro v y hvy hv hmax
    rcases hvy.eq_or_lt with rfl | hlt
    · simp
    have h1 : p y = v := IsGreatest.csSup_eq ⟨⟨hv, hvy⟩, fun z hz ↦ hmax z hz.1 hz.2⟩
    have h3 : (Λ ∩ Iic y).Nonempty := ⟨v, hv, hvy⟩
    rw [hbΛ v hv, norm_sub_rev]
    by_cases h4 : (Λ ∩ Ici y).Nonempty
    · have hqy : q y ∈ Λ ∩ Ici y :=
        (hc.inter isClosed_Ici).csInf_mem h4 ⟨y, fun z hz ↦ hz.2⟩
      have hqy' : y < q y := by
        refine lt_of_le_of_ne hqy.2 fun e ↦ ?_
        have := hmax y (e ▸ hqy.1) le_rfl
        linarith
      have e : b y - a v = (((y - v) / (q y - v) : ℝ) : ℂ) * (a (q y) - a v) := by
        simp only [hb, h1, h3, h4, ite_true]
        ring
      rw [e]
      exact haff _ _ _ hv hqy.1 (hlt.trans hqy') (sub_nonneg.2 hvy)
    · have : b y = a v := by simp only [hb, h1, h3, h4, ite_true, ite_false]
      rw [this, sub_self, norm_zero]
      exact mul_nonneg hM (sub_nonneg.2 hvy)
  have main : ∀ x y : ℝ, x ≤ y → ‖b x - b y‖ ≤ M * (y - x) := by
    intro x y hxy
    by_cases hne : (Λ ∩ Icc x y).Nonempty
    · have hcpt : IsCompact (Λ ∩ Icc x y) := isCompact_Icc.inter_left hc
      obtain ⟨u, hu⟩ := hcpt.exists_isLeast hne
      obtain ⟨v, hv⟩ := hcpt.exists_isGreatest hne
      have huv : u ≤ v := hu.2 hv.1
      have h1 := hleft x u hu.1.2.1 hu.1.1 fun z hz hxz ↦ by
        rcases le_or_gt z y with h | h
        · exact hu.2 ⟨hz, hxz, h⟩
        · exact hu.1.2.2.trans h.le
      have h2 := hright v y hv.1.2.2 hv.1.1 fun z hz hzy ↦ by
        rcases le_or_gt x z with h | h
        · exact hv.2 ⟨hz, h, hzy⟩
        · exact h.le.trans hv.1.2.1
      have h3 : ‖b u - b v‖ ≤ M * (v - u) := by
        rw [hbΛ u hu.1.1, hbΛ v hv.1.1]
        refine (h u hu.1.1 v hv.1.1).trans_eq ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
      have h4 := norm_sub_le_norm_sub_add_norm_sub (b x) (b u) (b y)
      have h5 := norm_sub_le_norm_sub_add_norm_sub (b u) (b v) (b y)
      linarith
    · have h1 : Λ ∩ Iic y = Λ ∩ Iic x := by
        ext z
        refine ⟨fun hz ↦ ⟨hz.1, ?_⟩, fun hz ↦ ⟨hz.1, le_trans hz.2 hxy⟩⟩
        by_contra hzx
        exact hne ⟨z, hz.1, (not_le.1 hzx).le, hz.2⟩
      have h2 : Λ ∩ Ici y = Λ ∩ Ici x := by
        ext z
        refine ⟨fun hz ↦ ⟨hz.1, le_trans hxy hz.2⟩, fun hz ↦ ⟨hz.1, ?_⟩⟩
        by_contra hzy
        exact hne ⟨z, hz.1, hz.2, (not_le.1 hzy).le⟩
      have h3 : p y = p x := by simp only [hp, h1]
      have h4 : q y = q x := by simp only [hq, h2]
      have h0 : 0 ≤ M * (y - x) := mul_nonneg hM (sub_nonneg.2 hxy)
      by_cases h5 : (Λ ∩ Iic x).Nonempty
      · by_cases h6 : (Λ ∩ Ici x).Nonempty
        · have hpx : p x ∈ Λ ∩ Iic x :=
            (hc.inter isClosed_Iic).csSup_mem h5 ⟨x, fun z hz ↦ hz.2⟩
          have hqx : q x ∈ Λ ∩ Ici x :=
            (hc.inter isClosed_Ici).csInf_mem h6 ⟨x, fun z hz ↦ hz.2⟩
          have hpq : p x < q x := by
            refine lt_of_le_of_ne (le_trans hpx.2 hqx.2) fun e ↦ hne ⟨p x, hpx.1, ?_, ?_⟩
            · exact e ▸ hqx.2
            · exact le_trans hpx.2 hxy
          have e : b y - b x = (((y - x) / (q x - p x) : ℝ) : ℂ) * (a (q x) - a (p x)) := by
            simp only [hb, h1, h2, h3, h4, h5, h6, ite_true]
            push_cast
            ring
          rw [norm_sub_rev, e]
          exact haff _ _ _ hpx.1 hqx.1 hpq (sub_nonneg.2 hxy)
        · have : b y = b x := by simp only [hb, h1, h2, h3, h5, h6, ite_true, ite_false]
          rwa [this, sub_self, norm_zero]
      · have : b y = b x := by simp only [hb, h1, h2, h4, h5, ite_false]
        rwa [this, sub_self, norm_zero]
  refine ⟨b, hbΛ, fun x y ↦ ?_⟩
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact main x y hxy
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact main y x hxy

end BandLip
