/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Carleson.Basic
public import OrtegaCerdaSeip.Foundations.Polar

/-!
# M03 (Carleson) — Separated sequences and Carleson sequences

See `blueprint/M03_Carleson.md` (§1.6).

* `diracSum Λ c = Σ_{λ ∈ Λ} c(λ) δ_λ`, and the dictionary
  `IsTwoSidedCarlesonSeq Λ ↔ ∃ K, IsCarlesonWith (diracSum Λ |Im|) K`;
* counting for `δ`-separated sets in discs and in the rectangles `rect t r A` (area argument);
* for separated two-sided Carleson sequences: `Σ_{λ ∈ Λ ∩ D(x,r)} (1 + |Im λ|) ≤ K r` for `r ≥ 1`,
  hence every measure `Σ_{λ ∈ Λ'} c(λ) δ_λ` with `Λ' ⊆ Λ`, `c(λ) ≤ 1 + |Im λ|` is large-scale
  Carleson with a constant independent of `Λ'` (what M14 needs to apply Lemma 4, p. 410);
* stability under translations: separation (with constant `δ/(1 + 2|Im c|)`, since `σ` is not
  invariant under vertical translations) and, for separated sequences, the Carleson condition
  (p. 407).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Sums of point masses -/

/-- The measure `Σ_{λ ∈ Λ} c(λ) δ_λ`. -/
def diracSum (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) : Measure ℂ :=
  Measure.sum fun w : Λ ↦ c w • Measure.dirac (w : ℂ)

theorem diracSum_apply (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) {s : Set ℂ} (hs : MeasurableSet s) :
    diracSum Λ c s = ∑' w : ↥(Λ ∩ s), c w := by
  rw [diracSum, Measure.sum_apply _ hs]
  simp only [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  have h : ∀ w : ℂ, c w * s.indicator 1 w = s.indicator c w := fun w ↦ by
    by_cases hw : w ∈ s <;> simp [hw]
  simp only [h]
  rw [tsum_subtype Λ (s.indicator c), tsum_subtype (Λ ∩ s) c, indicator_indicator]

/-- The two-sided Carleson condition for a sequence is the Carleson property of the measure
`Σ |Im λ| δ_λ`. -/
theorem isTwoSidedCarlesonSeq_iff (Λ : Set ℂ) :
    IsTwoSidedCarlesonSeq Λ ↔
      ∃ K, IsCarlesonWith (diracSum Λ fun w ↦ ENNReal.ofReal |w.im|) K := by
  simp only [IsTwoSidedCarlesonSeq, IsCarlesonWith, diracSum_apply _ _ measurableSet_ball]

/-! ## Counting points of separated sets -/

/-- A set all of whose finite subsets have at most `N` elements has at most `N` elements. -/
theorem encard_le_ofReal_of_forall_finset {α : Type*} {s : Set α} {N : ℝ}
    (h : ∀ F : Finset α, ↑F ⊆ s → (F.card : ℝ) ≤ N) :
    (s.encard : ℝ≥0∞) ≤ ENNReal.ofReal N := by
  by_cases hs : s.Finite
  · rw [hs.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h hs.toFinset (by simp))
  · obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hs (⌊N⌋₊ + 1)
    have := h F hF
    rw [hcard] at this
    push_cast at this
    have : 0 ≤ N := le_trans (by positivity) this
    linarith [Nat.lt_floor_add_one N]

/-- **Packing.**  If the points of a finite set `F` are `2ρ`-separated and the discs `D(a, ρ)`,
`a ∈ F`, lie in a set `T` of area at most `V`, then `#F · πρ² ≤ V`. -/
theorem card_mul_le_of_packing {F : Finset ℂ} {ρ V : ℝ} (hρ : 0 < ρ) {T : Set ℂ} (hV : 0 ≤ V)
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * ρ ≤ ‖a - b‖) (hT : ∀ a ∈ F, ball a ρ ⊆ T)
    (hTV : volume T ≤ ENNReal.ofReal V) : (F.card : ℝ) * (Real.pi * ρ ^ 2) ≤ V := by
  have hdisj : (F : Set ℂ).PairwiseDisjoint fun a ↦ ball a ρ := by
    intro a ha b hb hab
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [hF a ha b hb hab]
  have h1 : volume (⋃ a ∈ F, ball a ρ) = ∑ a ∈ F, volume (ball a ρ) :=
    measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball
  have h2 : volume (⋃ a ∈ F, ball a ρ) ≤ ENNReal.ofReal V :=
    (measure_mono (iUnion₂_subset hT)).trans hTV
  rw [h1] at h2
  simp only [volume_ball_complex _ hρ.le, Finset.sum_const, nsmul_eq_mul] at h2
  rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hV] at h2

/-- Separation in the distance `σ` implies Euclidean separation with the same constant
(`σ(a, b) ≤ |a - b|`). -/
theorem IsSeparated.exists_pos_le_norm_sub {Λ : Set ℂ} (h : IsSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖ := by
  obtain ⟨δ, hδ, hsep⟩ := h
  refine ⟨δ, hδ, fun a ha b hb hab ↦ (hsep a ha b hb hab).trans ?_⟩
  exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

/-- A `δ`-separated set has at most `(2r/δ + 1)²` points in a disc of radius `r`. -/
theorem encard_inter_ball_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖) (z : ℂ) (r : ℝ) :
    (Λ ∩ ball z r).encard ≤ ENNReal.ofReal ((2 * r / δ + 1) ^ 2) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, inter_empty, encard_empty]
    simp
  refine encard_le_ofReal_of_forall_finset fun F hF ↦ ?_
  have hδ2 : 0 < δ / 2 := by positivity
  have hpack := card_mul_le_of_packing hδ2 (T := ball z (r + δ / 2))
    (V := Real.pi * (r + δ / 2) ^ 2) (by positivity)
    (fun a ha b hb hab ↦ by linarith [hΛ a (hF ha).1 b (hF hb).1 hab])
    (fun a ha ↦ ball_subset_ball' (by have := (hF ha).2; rw [mem_ball] at this; linarith))
    (volume_ball_complex _ (by positivity)).le
  have key : (2 * r / δ + 1) ^ 2 = (r + δ / 2) ^ 2 / (δ / 2) ^ 2 := by
    field_simp
  rw [key, le_div_iff₀ (by positivity)]
  have hπ := Real.pi_pos
  nlinarith

/-- A `δ`-separated set has at most `4(r + δ)(2A + δ)/(πδ²)` points in the rectangle
`{t < Re z < t + r, |Im z| < A}`. -/
theorem encard_inter_rect_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖) (t r A : ℝ) :
    (Λ ∩ rect t r A).encard ≤
      ENNReal.ofReal (4 * (r + δ) * (2 * A + δ) / (Real.pi * δ ^ 2)) := by
  by_cases hne : (Λ ∩ rect t r A).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, encard_empty]
    simp
  obtain ⟨z₀, -, hz₀⟩ := hne
  obtain ⟨h1, h2, h3⟩ := hz₀
  have : 0 < r := by linarith
  have hA : 0 < A := (abs_nonneg _).trans_lt h3
  refine encard_le_ofReal_of_forall_finset fun F hF ↦ ?_
  have hδ2 : 0 < δ / 2 := by positivity
  have hsub : ∀ a ∈ F, ball a (δ / 2) ⊆ {z : ℂ | t - δ / 2 < z.re ∧ z.re < t + r + δ / 2 ∧
      -A - δ / 2 ≤ z.im ∧ z.im ≤ A + δ / 2} := by
    intro a ha w hw
    obtain ⟨-, ha1, ha2, ha3⟩ := hF ha
    rw [mem_ball, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - a)).trans_lt hw
    have him := (Complex.abs_im_le_norm (w - a)).trans_lt hw
    rw [Complex.sub_re, abs_lt] at hre
    rw [Complex.sub_im, abs_lt] at him
    rw [abs_lt] at ha3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hvol := volume_reIoo_imIcc (t - δ / 2) (t + r + δ / 2) (-A - δ / 2) (A + δ / 2)
  rw [← ENNReal.ofReal_mul (by linarith)] at hvol
  have hpack := card_mul_le_of_packing hδ2
    (V := (t + r + δ / 2 - (t - δ / 2)) * (A + δ / 2 - (-A - δ / 2))) (by nlinarith)
    (fun a ha b hb hab ↦ by linarith [hΛ a (hF ha).1 b (hF hb).1 hab]) hsub hvol.le
  have := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem IsSeparated.countable {Λ : Set ℂ} (h : IsSeparated Λ) : Λ.Countable := by
  obtain ⟨δ, hδ, hΛ⟩ := h.exists_pos_le_norm_sub
  refine PairwiseDisjoint.countable_of_isOpen (s := fun a ↦ ball a (δ / 2)) ?_
    (fun _ _ ↦ isOpen_ball) (fun a _ ↦ nonempty_ball.2 (by positivity))
  intro a ha b hb hab
  apply ball_disjoint_ball
  rw [dist_eq_norm]
  linarith [hΛ a ha b hb hab]

/-! ## Carleson sequences -/

/-- A point of a disc centred on the real axis is at height less than the radius. -/
theorem abs_im_lt_of_mem_ball {x r : ℝ} {w : ℂ} (hw : w ∈ ball (x : ℂ) r) : |w.im| < r := by
  rw [mem_ball, dist_eq_norm] at hw
  calc |w.im| = |(w - x).im| := by simp
    _ ≤ ‖w - x‖ := Complex.abs_im_le_norm _
    _ < r := hw

theorem abs_re_sub_lt_of_mem_ball {x r : ℝ} {w : ℂ} (hw : w ∈ ball (x : ℂ) r) :
    |w.re - x| < r := by
  rw [mem_ball, dist_eq_norm] at hw
  calc |w.re - x| = |(w - x).re| := by simp
    _ ≤ ‖w - x‖ := Complex.abs_re_le_norm _
    _ < r := hw

/-- Points of a two-sided Carleson sequence far from the real axis are sparse:
`A · #{λ ∈ Λ ∩ D(x, r) : |Im λ| ≥ A} ≤ K r`. -/
theorem IsTwoSidedCarlesonSeq.ofReal_mul_encard_le {Λ : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ x : ℝ, ∀ r : ℝ, 0 < r → ∀ A : ℝ,
      ENNReal.ofReal A * (Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}).encard ≤
        K * ENNReal.ofReal r := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun x r hr A ↦ ?_⟩
  calc ENNReal.ofReal A * ((Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}).encard : ℝ≥0∞)
      = ∑' _ : ↥(Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}), ENNReal.ofReal A := by
        rw [ENNReal.tsum_set_const, mul_comm]
    _ ≤ ∑' w : ↥(Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}), ENNReal.ofReal |(w : ℂ).im| :=
        tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal w.property.2
    _ ≤ ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| :=
        tsum_mono_subtype (fun w : ℂ ↦ ENNReal.ofReal |w.im|) inter_subset_left
    _ ≤ K * ENNReal.ofReal r := hK x r hr

/-- For a separated two-sided Carleson sequence, `Σ_{λ ∈ Λ ∩ D(x,r)} (1 + |Im λ|) ≤ K r` for
`r ≥ 1`. -/
theorem tsum_one_add_abs_im_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ x : ℝ, ∀ r : ℝ, 1 ≤ r →
      ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|) ≤
        K * ENNReal.ofReal r := by
  obtain ⟨δ, hδ, hΛ⟩ := hsep.exists_pos_le_norm_sub
  obtain ⟨K₁, hK₁⟩ := hC.ofReal_mul_encard_le
  obtain ⟨K₀, hK₀⟩ := hC
  set C : ℝ := 4 * (2 + δ) ^ 2 / (Real.pi * δ ^ 2) with hCdef
  refine ⟨K₁ + Real.toNNReal C + K₀, fun x r hr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hcover : Λ ∩ ball (x : ℂ) r ⊆
      (Λ ∩ ball (x : ℂ) r ∩ {w | 1 ≤ |w.im|}) ∪ (Λ ∩ rect (x - r) (2 * r) 1) := by
    rintro w ⟨hwΛ, hw⟩
    by_cases him : 1 ≤ |w.im|
    · exact Or.inl ⟨⟨hwΛ, hw⟩, him⟩
    · have := abs_re_sub_lt_of_mem_ball hw
      rw [abs_lt] at this
      exact Or.inr ⟨hwΛ, by linarith, by linarith, not_le.1 him⟩
  have hcount1 : ((Λ ∩ ball (x : ℂ) r ∩ {w | 1 ≤ |w.im|}).encard : ℝ≥0∞) ≤
      K₁ * ENNReal.ofReal r := by
    have := hK₁ x r hr0 1
    rwa [ENNReal.ofReal_one, one_mul] at this
  have hcount2 : ((Λ ∩ rect (x - r) (2 * r) 1).encard : ℝ≥0∞) ≤
      Real.toNNReal C * ENNReal.ofReal r := by
    refine (encard_inter_rect_le hδ hΛ _ _ _).trans ?_
    change _ ≤ ENNReal.ofReal C * ENNReal.ofReal r
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hCdef, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hr hδ.le]
  have hsplit : ∀ w : ↥(Λ ∩ ball (x : ℂ) r),
      ENNReal.ofReal (1 + |(w : ℂ).im|) = 1 + ENNReal.ofReal |(w : ℂ).im| := fun w ↦ by
    rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  calc ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|)
      = ∑' w : ↥(Λ ∩ ball (x : ℂ) r), (1 + ENNReal.ofReal |(w : ℂ).im|) := tsum_congr hsplit
    _ = ((Λ ∩ ball (x : ℂ) r).encard : ℝ≥0∞) +
          ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| := by
        rw [tsum_add, ENNReal.tsum_set_one]
    _ ≤ (K₁ * ENNReal.ofReal r + Real.toNNReal C * ENNReal.ofReal r) + K₀ * ENNReal.ofReal r := by
        refine add_le_add ?_ (hK₀ x r hr0)
        calc ((Λ ∩ ball (x : ℂ) r).encard : ℝ≥0∞)
            ≤ (((Λ ∩ ball (x : ℂ) r ∩ {w | 1 ≤ |w.im|}) ∪
                (Λ ∩ rect (x - r) (2 * r) 1)).encard : ℝ≥0∞) := by
              exact_mod_cast encard_le_encard hcover
          _ ≤ ((Λ ∩ ball (x : ℂ) r ∩ {w | 1 ≤ |w.im|}).encard : ℝ≥0∞) +
                ((Λ ∩ rect (x - r) (2 * r) 1).encard : ℝ≥0∞) := by
              exact_mod_cast encard_union_le _ _
          _ ≤ _ := add_le_add hcount1 hcount2
    _ = ((K₁ + Real.toNNReal C + K₀ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r := by
        push_cast
        ring

/-- **The measures of p. 410.**  For a separated two-sided Carleson sequence `Λ`, every measure
`Σ_{λ ∈ Λ'} c(λ) δ_λ` with `Λ' ⊆ Λ` and `c(λ) ≤ 1 + |Im λ|` is large-scale Carleson, with a
constant independent of `Λ'` and `c`. -/
theorem isCarlesonLarge_diracSum {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ Λ' ⊆ Λ, ∀ c : ℂ → ℝ≥0∞, (∀ w ∈ Λ', c w ≤ ENNReal.ofReal (1 + |w.im|)) →
      IsCarlesonLarge (diracSum Λ' c) K := by
  obtain ⟨K, hK⟩ := tsum_one_add_abs_im_le hsep hC
  refine ⟨K, fun Λ' hΛ' c hc x r hr ↦ ?_⟩
  rw [diracSum_apply _ _ measurableSet_ball]
  calc ∑' w : ↥(Λ' ∩ ball (x : ℂ) r), c w
      ≤ ∑' w : ↥(Λ' ∩ ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|) :=
        tsum_le_tsum fun w ↦ hc w w.property.1
    _ ≤ ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|) :=
        tsum_mono_subtype (fun w : ℂ ↦ ENNReal.ofReal (1 + |w.im|))
          (inter_subset_inter_left _ hΛ')
    _ ≤ K * ENNReal.ofReal r := hK x r hr

/-! ## Vertical shifts (p. 407) -/

/-- Translates of a separated set are separated, with constant `δ/(1 + 2|Im c|)`: `σ` is invariant
under real translations, but not under vertical ones (blueprint M03 §1.6.10). -/
theorem IsSeparated.image_add {Λ : Set ℂ} (h : IsSeparated Λ) (c : ℂ) :
    IsSeparated ((fun w ↦ w + c) '' Λ) := by
  obtain ⟨δ, hδ, hsep⟩ := h
  have hm : 0 ≤ |c.im| := abs_nonneg _
  refine ⟨δ / (1 + 2 * |c.im|), by positivity, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  have hab : a ≠ b := fun e ↦ hne (by rw [e])
  have h1 := hsep a ha b hb hab
  unfold sigmaDist at h1 ⊢
  have hn : ‖a + c - conj (b + c)‖ ≤ ‖a - conj b‖ + 2 * |c.im| := by
    have : a + c - conj (b + c) = (a - conj b) + (c - conj c) := by rw [map_add]; ring
    rw [this, Complex.sub_conj]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_two]
  rw [show a + c - (b + c) = a - b by ring]
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hn hδ.le,
    mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * |c.im|),
    mul_nonneg (mul_nonneg hδ.le (norm_nonneg (a - conj b))) hm]

/-- A vertical shift of a separated two-sided Carleson sequence is a two-sided Carleson
sequence. -/
theorem IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (a : ℝ) :
    IsTwoSidedCarlesonSeq ((fun w ↦ w + (a : ℂ) * I) '' Λ) := by
  obtain ⟨δ, hδ, hΛ⟩ := hsep.exists_pos_le_norm_sub
  obtain ⟨K, hK⟩ := tsum_one_add_abs_im_le hsep hC
  set e : ℂ → ℂ := fun w ↦ w + (a : ℂ) * I with he
  have he_inj : Function.Injective e := add_left_injective _
  have hΛe : ∀ u ∈ e '' Λ, ∀ v ∈ e '' Λ, u ≠ v → δ ≤ ‖u - v‖ := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv : u ≠ v := fun h ↦ hne (by rw [h])
    simpa [he] using hΛ u hu v hv huv
  set C₁ : ℝ := (2 / δ + 1) ^ 2
  set C₂ : ℝ≥0 := Real.toNNReal (1 + |a|) * K * Real.toNNReal (1 + |a|) with hC₂
  have ha : 0 ≤ |a| := abs_nonneg a
  refine ⟨Real.toNNReal C₁ + C₂, fun x r hr ↦ ?_⟩
  rcases le_total r 1 with hr1 | hr1
  · -- small radii: at most `(2/δ + 1)²` points, each of height `< r`
    calc ∑' w : ↥(e '' Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|
        ≤ ∑' _ : ↥(e '' Λ ∩ ball (x : ℂ) r), ENNReal.ofReal r :=
          tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal (abs_im_lt_of_mem_ball w.property.2).le
      _ = ((e '' Λ ∩ ball (x : ℂ) r).encard : ℝ≥0∞) * ENNReal.ofReal r :=
          ENNReal.tsum_set_const _ _
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal r := by
          refine mul_le_mul_left ((encard_inter_ball_le hδ hΛe _ _).trans
            (ENNReal.ofReal_le_ofReal ?_)) _
          change (2 * r / δ + 1) ^ 2 ≤ (2 / δ + 1) ^ 2
          gcongr
          linarith
      _ ≤ ((Real.toNNReal C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r := by
          refine mul_le_mul_left ?_ _
          rw [ENNReal.coe_add]
          exact le_self_add
  · -- large radii: pull back to `Λ` and use `Σ (1 + |Im λ|) ≲ r`
    rw [← image_inter_preimage e Λ,
      tsum_image (fun w : ℂ ↦ ENNReal.ofReal |w.im|) he_inj.injOn]
    have hsub : Λ ∩ e ⁻¹' ball (x : ℂ) r ⊆ Λ ∩ ball (x : ℂ) (r + |a|) := by
      rintro w ⟨hw, hwb⟩
      refine ⟨hw, ?_⟩
      rw [mem_preimage, mem_ball] at hwb
      rw [mem_ball]
      have hd : dist w (e w) = |a| := by
        simp [he, dist_eq_norm]
      linarith [dist_triangle w (e w) x]
    calc ∑' w : ↥(Λ ∩ e ⁻¹' ball (x : ℂ) r), ENNReal.ofReal |(e w).im|
        ≤ ∑' w : ↥(Λ ∩ e ⁻¹' ball (x : ℂ) r),
            ENNReal.ofReal (1 + |a|) * ENNReal.ofReal (1 + |(w : ℂ).im|) := by
          refine tsum_le_tsum fun w ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have him : (e w).im = (w : ℂ).im + a := by simp [he]
          rw [him]
          nlinarith [abs_add_le (w : ℂ).im a, abs_nonneg (w : ℂ).im,
            mul_nonneg ha (abs_nonneg (w : ℂ).im)]
      _ = ENNReal.ofReal (1 + |a|) *
            ∑' w : ↥(Λ ∩ e ⁻¹' ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (1 + |a|) *
            ∑' w : ↥(Λ ∩ ball (x : ℂ) (r + |a|)), ENNReal.ofReal (1 + |(w : ℂ).im|) :=
          mul_le_mul_right (tsum_mono_subtype
            (fun w : ℂ ↦ ENNReal.ofReal (1 + |w.im|)) hsub) _
      _ ≤ ENNReal.ofReal (1 + |a|) * (K * ENNReal.ofReal (r + |a|)) :=
          mul_le_mul_right (hK x _ (by linarith)) _
      _ ≤ ENNReal.ofReal (1 + |a|) * (K * ENNReal.ofReal ((1 + |a|) * r)) := by
          gcongr
          nlinarith
      _ = C₂ * ENNReal.ofReal r := by
          rw [ENNReal.ofReal_mul (by positivity), hC₂, ENNReal.coe_mul, ENNReal.coe_mul]
          change _ = ENNReal.ofReal (1 + |a|) * K * ENNReal.ofReal (1 + |a|) * _
          ring
      _ ≤ ((Real.toNNReal C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r := by
          refine mul_le_mul_left ?_ _
          rw [ENNReal.coe_add]
          exact le_add_self

end OCS
