/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Necessity.SepCarleson
public import OrtegaCerdaSeip.Bernstein.NormalFamily
public import OrtegaCerdaSeip.Carleson.Sequences

/-!
# M16 (Beurling) — Weak limits of translates

See `blueprint/M16_WeakLimits.md` and, for the overview of Phase 2, `blueprint/PHASE2.md`.

**Source.** A. Beurling, *Collected Works* vol. 2 (Birkhäuser 1989), Mittag-Leffler lectures
1977–78: Ch. IV §1, pp. 341–345 (weak convergence `Λ_n ⇀ Λ`, weak limits of translates,
Theorems 1–4), and Ch. V §1, pp. 351–353 (Lemma 1: `K₀(Λ) ≤ liminf K₀(Λ_n)`).

Beurling works with real, uniformly discrete sets and extracts subsequences.  Here the sets are
complex, and limits are taken along an **ultrafilter** `𝒰` on an index type `ι`: the limit set is

  `ulimSet 𝒰 Λ = {z | ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ w ∈ Λ i, ‖w - z‖ < ε}`.

Ultrafilter limits always exist in compact sets, so no subsequence is ever extracted (the style of
`Bernstein/NormalFamily.lean`).

* §1 Euclidean separation `IsESep Λ s`: implied by `IsSeparated` and by interpolation (M10);
  local finiteness and countability (packing, `encard_inter_ball_le`); real translations.
* §2 `ulimSet` and its basic properties: W1 (by definition), W2 (no stray points:
  `eventually_forall_exists_ulimSet`), separation passes to the limit (`isESep_ulimSet`), partners
  (`exists_partner`), distance from a point (`le_norm_sub_of_mem_ulimSet`).
* §3 Limits of functions small on `Λ i` vanish on the limit set (`eq_zero_on_ulimSet_of_tendsto`),
  extraction from the failure of sampling (`exists_memBernstein_eq_zero_on_ulimSet`,
  `exists_witness_of_not_isSamplingConst`), and translation invariance of `IsSamplingConst`,
  `IsInterpolatingWithConst`, rectangle counts and the densities.
* §4 Lower semicontinuity of the interpolation constant (Beurling Ch. V, Lemma 1):
  `isInterpolatingWithConst_ulimSet`.
* §5 Counting points of the limit set in rectangles (`encard_inter_rect_le_ulimSet`,
  `ofReal_mul_le_encard_inter_rect_ulimSet`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## 1. Euclidean separation -/

/-- `Λ` is `s`-separated in the Euclidean metric. -/
def IsESep (Λ : Set ℂ) (s : ℝ) : Prop :=
  ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → s ≤ ‖a - b‖

section ESep

variable {Λ : Set ℂ} {s : ℝ}

/-- `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|) ≤ |z − ζ|`. -/
theorem sigmaDist_le_norm_sub (z ζ : ℂ) : sigmaDist z ζ ≤ ‖z - ζ‖ :=
  div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

/-- `σ`-separation implies Euclidean separation (with the same constant). -/
theorem IsSeparated.exists_isESep (h : IsSeparated Λ) : ∃ s > 0, IsESep Λ s :=
  let ⟨δ, hδ, hΛ⟩ := h.exists_pos_le_norm_sub
  ⟨δ, hδ, hΛ⟩

theorem IsESep.mono (h : IsESep Λ s) {s' : ℝ} (hs' : s' ≤ s) : IsESep Λ s' :=
  fun a ha b hb hab ↦ hs'.trans (h a ha b hb hab)

theorem IsESep.subset (h : IsESep Λ s) {Λ' : Set ℂ} (hsub : Λ' ⊆ Λ) : IsESep Λ' s :=
  fun a ha b hb hab ↦ h a (hsub ha) b (hsub hb) hab

/-- Two points of an `s`-separated set within `s/2` of the same point coincide. -/
theorem IsESep.eq_of_norm_sub_lt (h : IsESep Λ s) {a b z : ℂ} (ha : a ∈ Λ) (hb : b ∈ Λ)
    (haz : ‖a - z‖ < s / 2) (hbz : ‖b - z‖ < s / 2) : a = b := by
  by_contra hab
  have h1 := h a ha b hb hab
  have h2 : ‖a - b‖ ≤ ‖a - z‖ + ‖b - z‖ := by
    rw [show a - b = (a - z) - (b - z) by ring]
    exact norm_sub_le _ _
  linarith

/-- Real translates `Λ − t` keep the separation constant (in fact all translates do). -/
theorem IsESep.translate (h : IsESep Λ s) (t : ℝ) : IsESep ((· - (t : ℂ)) '' Λ) s := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hab' : a ≠ b := fun e ↦ hab (by rw [e])
  simpa using h a ha b hb hab'

/-- An interpolating sequence with constant `K` is `1/(4K e^{2τ})`-separated (M10,
`IsInterpolatingWithConst.le_sigmaDist`). -/
theorem IsInterpolatingWithConst.isESep {τ K : ℝ} (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) : IsESep Λ (1 / (4 * K * Real.exp (2 * τ))) :=
  fun a ha b hb hab ↦ (h.le_sigmaDist hτ a ha b hb hab).trans (sigmaDist_le_norm_sub a b)

/-- **Local finiteness.** An `s`-separated set meets every closed disc in a finite set (packing,
`encard_inter_ball_le`). -/
theorem IsESep.finite_inter_ball (h : IsESep Λ s) (hs : 0 < s) (c : ℂ) (R : ℝ) :
    (Λ ∩ closedBall c R).Finite := by
  have h1 := encard_inter_ball_le hs h c (R + 1)
  have h2 : (Λ ∩ ball c (R + 1)).encard ≤ (⌈(2 * (R + 1) / s + 1) ^ 2⌉₊ : ℕ∞) := by
    have h3 : ENNReal.ofReal ((2 * (R + 1) / s + 1) ^ 2) ≤
        (⌈(2 * (R + 1) / s + 1) ^ 2⌉₊ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    have := h1.trans h3
    exact_mod_cast this
  exact (finite_of_encard_le_coe h2).subset
    (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))

/-- An `s`-separated set (`s > 0`) is countable. -/
theorem IsESep.countable (h : IsESep Λ s) (hs : 0 < s) : Λ.Countable := by
  have : Λ = ⋃ n : ℕ, Λ ∩ closedBall 0 n := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    exact ⟨fun hz ↦ ⟨⌈‖z‖⌉₊, hz, Nat.le_ceil _⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  rw [this]
  exact countable_iUnion fun n ↦ (h.finite_inter_ball hs 0 n).countable

end ESep

/-! ## 2. Ultrafilter limits of sets -/

/-- The **limit set** of a family of sets `Λ i` along an ultrafilter `𝒰`: the points `z` that are
approximated, for `𝒰`-many `i`, by points of `Λ i` (Beurling's weak limit `Λ_n ⇀ Λ`, Ch. IV §1). -/
def ulimSet {ι : Type*} (𝒰 : Ultrafilter ι) (Λ : ι → Set ℂ) : Set ℂ :=
  {z | ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ι), ∃ w ∈ Λ i, ‖w - z‖ < ε}

section ULim

variable {ι : Type*} {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ} {s : ℝ}

/-- **W1** (by definition): every point of the limit set is approximated by points of `Λ i`, for
`𝒰`-many `i`. -/
theorem eventually_exists_near_of_mem_ulimSet {z : ℂ} (hz : z ∈ ulimSet 𝒰 Λ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in (𝒰 : Filter ι), ∃ w ∈ Λ i, ‖w - z‖ < ε :=
  hz ε hε

/-- **W2** (no stray points): for `𝒰`-many `i`, every point of `Λ i` in the disc of radius `R` is
`ε`-close to the limit set.  Otherwise choose bad points `w_i`; their ultrafilter limit (in the
compact disc) lies in the limit set, a contradiction. -/
theorem eventually_forall_exists_ulimSet (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i, ‖w‖ ≤ R → ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < ε := by
  classical
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  -- the bad points
  have hbad : ∀ i, ∃ w : ℂ, (¬∀ w ∈ Λ i, ‖w‖ ≤ R → ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < ε) →
      w ∈ Λ i ∧ ‖w‖ ≤ R ∧ ∀ z ∈ ulimSet 𝒰 Λ, ε ≤ ‖w - z‖ := by
    intro i
    by_cases hi : ∀ w ∈ Λ i, ‖w‖ ≤ R → ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < ε
    · exact ⟨0, fun h ↦ absurd hi h⟩
    · push Not at hi
      obtain ⟨w, hw, hwR, hwz⟩ := hi
      exact ⟨w, fun _ ↦ ⟨hw, hwR, hwz⟩⟩
  choose w hw using hbad
  have hev : ∀ᶠ i in (𝒰 : Filter ι), w i ∈ Λ i ∧ ‖w i‖ ≤ R ∧ ∀ z ∈ ulimSet 𝒰 Λ, ε ≤ ‖w i - z‖ :=
    hcon.mono fun i hi ↦ hw i hi
  -- the ultrafilter limit of the bad points
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds'
    (Ultrafilter.map w 𝒰)
    (Ultrafilter.mem_map.2 (hev.mono fun i hi ↦ by simpa using hi.2.1))
  have ht : Tendsto w (𝒰 : Filter ι) (𝓝 z₀) := hz₀
  have hz₀mem : z₀ ∈ ulimSet 𝒰 Λ := by
    intro δ hδ
    filter_upwards [hev, Metric.tendsto_nhds.1 ht δ hδ] with i hi hd
    exact ⟨w i, hi.1, by rwa [← dist_eq_norm]⟩
  obtain ⟨i, hi, hd⟩ := (hev.and (Metric.tendsto_nhds.1 ht ε hε)).exists
  rw [dist_eq_norm] at hd
  linarith [hi.2.2 z₀ hz₀mem]

/-- **Lemma 2.3.** Uniform `s`-separation passes to the limit set.  (The hypothesis `0 < s` is not
needed; it is kept for the signature of the blueprint.) -/
theorem isESep_ulimSet (h : ∀ i, IsESep (Λ i) s) : IsESep (ulimSet 𝒰 Λ) s := by
  intro z hz z' hz' hzz'
  by_contra hlt
  push Not at hlt
  set d := ‖z - z'‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hzz')
  set ε := min d (s - d) / 4 with hε
  have hε0 : 0 < ε := by
    have : 0 < min d (s - d) := lt_min hd0 (by linarith)
    positivity
  have hε1 : 2 * ε < d := by
    have := min_le_left d (s - d)
    rw [hε]; linarith
  have hε2 : d + 2 * ε < s := by
    have := min_le_right d (s - d)
    rw [hε]; linarith
  obtain ⟨i, ⟨w, hw, hwz⟩, ⟨w', hw', hwz'⟩⟩ :=
    ((hz ε hε0).and (hz' ε hε0)).exists
  have e : w - w' = (z - z') + (w - z) - (w' - z') := by ring
  have hup : ‖w - w'‖ < s := by
    rw [e]
    calc ‖z - z' + (w - z) - (w' - z')‖ ≤ ‖z - z'‖ + ‖w - z‖ + ‖w' - z'‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ < s := by linarith
  have hlow : 0 < ‖w - w'‖ := by
    have : d ≤ ‖w - w'‖ + ‖w - z‖ + ‖w' - z'‖ := by
      rw [hd, show z - z' = (w - w') - (w - z) + (w' - z') by ring]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    linarith
  have hww' : w ≠ w' := fun e ↦ by simp [e] at hlow
  linarith [h i w hw w' hw' hww']

/-- **Lemma 2.4 (partners).**  Under uniform `s`-separation, a point `z` of the limit set has, for
`𝒰`-many `i`, exactly one point `p i ∈ Λ i` within `s/2`, and `p i → z` along `𝒰`. -/
theorem exists_partner (hs : 0 < s) (hsep : ∀ i, IsESep (Λ i) s) {z : ℂ}
    (hz : z ∈ ulimSet 𝒰 Λ) :
    ∃ p : ι → ℂ, Tendsto p (𝒰 : Filter ι) (𝓝 z) ∧
      ∀ᶠ i in (𝒰 : Filter ι), p i ∈ Λ i ∧ ‖p i - z‖ < s / 2 ∧
        ∀ w ∈ Λ i, ‖w - z‖ < s / 2 → w = p i := by
  classical
  have hs2 : 0 < s / 2 := by positivity
  let p : ι → ℂ := fun i ↦ if h : ∃ w ∈ Λ i, ‖w - z‖ < s / 2 then h.choose else z
  have hp : ∀ᶠ i in (𝒰 : Filter ι), p i ∈ Λ i ∧ ‖p i - z‖ < s / 2 ∧
      ∀ w ∈ Λ i, ‖w - z‖ < s / 2 → w = p i := by
    filter_upwards [hz _ hs2] with i hi
    have hpi : p i = hi.choose := dite_eq_left hi
    rw [hpi]
    exact ⟨hi.choose_spec.1, hi.choose_spec.2, fun w hw hwz ↦
      (hsep i).eq_of_norm_sub_lt hw hi.choose_spec.1 hwz hi.choose_spec.2⟩
  refine ⟨p, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hp⟩
  filter_upwards [hp, hz _ (lt_min hε hs2)] with i hpi ⟨w, hw, hwz⟩
  have hwz' : ‖w - z‖ < s / 2 := hwz.trans_le (min_le_right _ _)
  rw [dist_eq_norm, ← hpi.2.2 w hw hwz']
  exact hwz.trans_le (min_le_left _ _)

/-- **Lemma 2.4, existence and uniqueness form.** -/
theorem eventually_existsUnique_near_of_mem_ulimSet (hsep : ∀ i, IsESep (Λ i) s) {z : ℂ}
    (hz : z ∈ ulimSet 𝒰 Λ) {ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ s / 2) :
    ∀ᶠ i in (𝒰 : Filter ι), ∃! w, w ∈ Λ i ∧ ‖w - z‖ < ε := by
  filter_upwards [hz ε hε] with i ⟨w, hw, hwz⟩
  exact ⟨w, ⟨hw, hwz⟩, fun w' ⟨hw', hw'z⟩ ↦
    (hsep i).eq_of_norm_sub_lt hw' hw (hw'z.trans_le hεs) (hwz.trans_le hεs)⟩

/-- **Lemma 2.5 (distance from a point).** -/
theorem le_norm_sub_of_mem_ulimSet {c : ℂ} {δ : ℝ} (h : ∀ i, ∀ w ∈ Λ i, δ ≤ ‖w - c‖) :
    ∀ z ∈ ulimSet 𝒰 Λ, δ ≤ ‖z - c‖ := by
  intro z hz
  by_contra hlt
  push Not at hlt
  obtain ⟨i, w, hw, hwz⟩ := (hz (δ - ‖z - c‖) (by linarith)).exists
  have := h i w hw
  have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
    rw [show w - c = (w - z) + (z - c) by ring]
    exact norm_add_le _ _
  linarith

end ULim

/-! ## 3. Limits of functions small on the sets -/

section Limits

variable {ι : Type*} {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ}

/-- **Lemma 3.1.**  Let `F i ∈ 𝓑_τ` with `|F i| ≤ M` on `ℝ`, converging pointwise along `𝒰` to `f`
on the limit set.  If `sup_{w ∈ Λ i} |F i(w)| e^{-τ|Im w|} → 0` along `𝒰`, then `f = 0` on the limit
set.  (Lipschitz bound `MemBernstein.abs_sub_le` between `z` and a nearby `w ∈ Λ i`.) -/
theorem eq_zero_on_ulimSet_of_tendsto {τ M : ℝ} (hτ : 0 ≤ τ) {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ i, MemBernstein τ (F i)) (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M)
    (hlim : ∀ z ∈ ulimSet 𝒰 Λ, Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 (f z)))
    (hsmall : ∀ η > 0, ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i,
      ‖F i w‖ * Real.exp (-τ * |w.im|) ≤ η) :
    ∀ z ∈ ulimSet 𝒰 Λ, f z = 0 := by
  intro z hz
  obtain ⟨i₀, -⟩ := Filter.nonempty_of_mem (univ_mem : univ ∈ (𝒰 : Filter ι))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i₀ 0)
  set L := Real.exp (2 * τ) * M
  have hL0 : 0 ≤ L := by positivity
  set e := Real.exp (-τ * |z.im|) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg z.im])
  -- `‖f z‖ e ≤ (2 + L) η` for every `η > 0`
  have key : ∀ η > 0, ‖f z‖ * e ≤ (2 + L) * η := by
    intro η hη
    obtain ⟨i, ⟨w, hw, hwz⟩, hsm, hconv⟩ := ((hz η hη).and ((hsmall η hη).and
      (Metric.tendsto_nhds.1 (hlim z hz) η hη))).exists
    rw [dist_eq_norm] at hconv
    have h1 := (abs_le.1 ((hF i).abs_sub_le hτ (hM i) z w)).2
    have h2 := hsm w hw
    have h3 : L * ‖z - w‖ ≤ L * η := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hwz.le hL0
    have h4 : ‖f z‖ * e ≤ ‖F i z‖ * e + ‖F i z - f z‖ * e := by
      rw [← add_mul]
      gcongr
      calc ‖f z‖ = ‖F i z - (F i z - f z)‖ := by ring_nf
        _ ≤ ‖F i z‖ + ‖F i z - f z‖ := norm_sub_le _ _
    have h5 : ‖F i z - f z‖ * e ≤ η := (mul_le_of_le_one_right (norm_nonneg _) he1).trans hconv.le
    simp only [he] at h4 h5 ⊢
    nlinarith
  by_contra hne
  have hpos : 0 < ‖f z‖ * e := mul_pos (norm_pos_iff.2 hne) he0
  have := key (‖f z‖ * e / (2 * (2 + L))) (by positivity)
  have e2 : (2 + L) * (‖f z‖ * e / (2 * (2 + L))) = ‖f z‖ * e / 2 := by
    field_simp
  linarith

/-- **Lemma 3.2 (extraction from the failure of sampling).**  Let `τ ≤ τ_i ≤ T` with `τ_i → τ`
along `𝒰`, and `F i ∈ 𝓑_{τ_i}` with `|F i| ≤ 1` on `ℝ`, `|F i(0)| ≥ 1/2`, and
`sup_{w ∈ Λ i} |F i(w)| e^{-τ_i|Im w|} → 0` along `𝒰`.  Then some `g ∈ 𝓑_τ` with `|g| ≤ 1` on `ℝ`
and `|g(0)| ≥ 1/2` vanishes on the limit set.  (Normal families at type `T`; the weights
`e^{-T|Im w|} ≤ e^{-τ_i|Im w|}` reduce the smallness to type `T`, and Lemma 3.1 applies.) -/
theorem exists_memBernstein_eq_zero_on_ulimSet {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ}
    {τ T : ℝ} (hτ : 0 ≤ τ) {τi : ι → ℝ} (hτi : ∀ i, τ ≤ τi i ∧ τi i ≤ T)
    (hlim : Tendsto τi (𝒰 : Filter ι) (𝓝 τ)) {F : ι → ℂ → ℂ}
    (hF : ∀ i, MemBernstein (τi i) (F i)) (hF1 : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ 1)
    (hF0 : ∀ i, 1 / 2 ≤ ‖F i 0‖)
    (hsmall : ∀ η > 0, ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i,
      ‖F i w‖ * Real.exp (-τi i * |w.im|) ≤ η) :
    ∃ g, MemBernstein τ g ∧ (∀ x : ℝ, ‖g x‖ ≤ 1) ∧ 1 / 2 ≤ ‖g 0‖ ∧
      ∀ z ∈ ulimSet 𝒰 Λ, g z = 0 := by
  obtain ⟨i₀, -⟩ := Filter.nonempty_of_mem (univ_mem : univ ∈ (𝒰 : Filter ι))
  have hT : 0 ≤ T := hτ.trans ((hτi i₀).1.trans (hτi i₀).2)
  have hFT : ∀ i, MemBernstein T (F i) := fun i ↦ (hF i).mono (hτi i).2
  obtain ⟨g, hgT, hg1, hconv⟩ := MemBernstein.exists_tendstoLocallyUniformly 𝒰 hT hFT hF1
  have hpt : ∀ z, Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 (g z)) := fun z ↦
    hconv.tendsto_comp hgT.1.continuous.continuousAt tendsto_const_nhds
  -- `|g(z)| ≤ lim e^{τ_i |Im z|} = e^{τ |Im z|}`
  have hb : ∀ z, ‖g z‖ ≤ 1 * Real.exp (τ * |z.im|) := by
    intro z
    have hexp : Tendsto (fun i ↦ 1 * Real.exp (τi i * |z.im|)) (𝒰 : Filter ι)
        (𝓝 (1 * Real.exp (τ * |z.im|))) :=
      ((hlim.mul_const |z.im|).rexp).const_mul 1
    exact le_of_tendsto_of_tendsto' (hpt z).norm hexp fun i ↦
      (hF i).norm_le (hτ.trans (hτi i).1) (hF1 i) z
  refine ⟨g, memBernstein_of_norm_le hgT.1 hτ hb, hg1,
    ge_of_tendsto (hpt 0).norm (Eventually.of_forall hF0), ?_⟩
  refine eq_zero_on_ulimSet_of_tendsto hT hFT hF1 (fun z _ ↦ hpt z) fun η hη ↦ ?_
  filter_upwards [hsmall η hη] with i hi w hw
  refine le_trans ?_ (hi w hw)
  gcongr
  nlinarith [(hτi i).2, abs_nonneg w.im]

/-- **Converse of Lemma 3.1** (for M18): a function of `𝓑_τ` vanishing on the limit set is small,
for `𝒰`-many `i`, on the points of `Λ i` in a given disc (W2 and the Lipschitz bound). -/
theorem eventually_norm_mul_exp_le_of_eq_zero_on_ulimSet {τ L : ℝ} (hτ : 0 ≤ τ) {g : ℂ → ℂ}
    (hg : MemBernstein τ g) (hL : ∀ x : ℝ, ‖g x‖ ≤ L) (h0 : ∀ z ∈ ulimSet 𝒰 Λ, g z = 0)
    (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i, ‖w‖ ≤ R → ‖g w‖ * Real.exp (-τ * |w.im|) ≤ η := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set c := Real.exp (2 * τ) * L
  have hc0 : 0 ≤ c := by positivity
  filter_upwards [eventually_forall_exists_ulimSet (𝒰 := 𝒰) (Λ := Λ) R
    (show 0 < η / (c + 1) by positivity)] with i hi w hw hwR
  obtain ⟨z, hz, hwz⟩ := hi w hw hwR
  have h1 := (abs_le.1 (hg.abs_sub_le hτ hL w z)).2
  rw [h0 z hz, norm_zero, zero_mul, sub_zero] at h1
  have h2 : c * ‖w - z‖ ≤ c * (η / (c + 1)) := mul_le_mul_of_nonneg_left hwz.le hc0
  have h3 : c * (η / (c + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Limits

/-! ### Normalising a non-sampling witness (Lemma 3.3) -/

section Witness

variable {τ : ℝ} {Λ : Set ℂ}

/-- **Lemma 3.3.**  If `Λ` is not sampling for `𝓑_τ` with constant `C > 0`, some `f ∈ 𝓑_τ` with
`|f| ≤ 1` on `ℝ` has `|f(x₀)| ≥ 1/2` at a real point and `|f| e^{-τ|Im|} ≤ 2/C` on `Λ`.  (Normalise
by `sup_ℝ |f| = sup_ℂ |f| e^{-τ|Im|}`, `MemBernstein.iSup_eq`; in fact `1/C` works.) -/
theorem exists_witness_of_not_isSamplingConst (hτ : 0 ≤ τ) {C : ℝ≥0} (hC : 0 < C)
    (h : ¬ IsSamplingConst τ Λ C) :
    ∃ (f : ℂ → ℂ) (x₀ : ℝ), MemBernstein τ f ∧ (∀ x : ℝ, ‖f x‖ ≤ 1) ∧ 1 / 2 ≤ ‖f x₀‖ ∧
      ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ 2 / C := by
  simp only [IsSamplingConst, not_forall, not_le, exists_prop] at h
  obtain ⟨f, hf, hlt⟩ := h
  set S := ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))
  set B := ⨆ w ∈ Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))
  have hS : S ≠ ⊤ := hf.iSup_ne_top hτ
  have hSR : S = ⨆ x : ℝ, ENNReal.ofReal ‖f x‖ := hf.iSup_eq hτ
  have hCB : (C : ℝ≥0∞) * B ≠ ⊤ := ne_top_of_lt (hlt.trans_le le_top)
  have hB : B ≠ ⊤ := by
    intro hB
    rw [hB, ENNReal.mul_top (by exact_mod_cast hC.ne')] at hCB
    exact hCB rfl
  set m := S.toReal with hm
  have hS0 : S ≠ 0 := ne_bot_of_gt hlt
  have hm0 : 0 < m := ENNReal.toReal_pos hS0 hS
  have hfx : ∀ x : ℝ, ‖f x‖ ≤ m := fun x ↦ by
    refine (ENNReal.ofReal_le_iff_le_toReal hS).1 ?_
    rw [hSR]
    exact le_iSup (fun x : ℝ ↦ ENNReal.ofReal ‖f x‖) x
  have hfw : ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B.toReal := fun w hw ↦
    (ENNReal.ofReal_le_iff_le_toReal hB).1
      (le_iSup₂ (f := fun w (_ : w ∈ Λ) ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))) w hw)
  have hCBm : (C : ℝ) * B.toReal ≤ m := by
    have := ENNReal.toReal_mono hS hlt.le
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at this
  -- a real point where `|f| > m/2`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, m / 2 < ‖f x₀‖ := by
    have h1 : ENNReal.ofReal (m / 2) < S := by
      rw [← ENNReal.ofReal_toReal hS, ← hm]
      exact (ENNReal.ofReal_lt_ofReal_iff hm0).2 (by linarith)
    rw [hSR, lt_iSup_iff] at h1
    obtain ⟨x₀, hx₀⟩ := h1
    exact ⟨x₀, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hx₀⟩
  refine ⟨fun z ↦ ((m : ℂ)⁻¹) * f z, x₀, hf.const_mul _, fun x ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm0.le, inv_mul_le_iff₀ hm0,
      mul_one]
    exact hfx x
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm0.le, le_inv_mul_iff₀ hm0]
    linarith
  · have hC' : (0 : ℝ) < C := by exact_mod_cast hC
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm0.le, mul_assoc,
      inv_mul_le_iff₀ hm0, mul_div_assoc', le_div_iff₀ hC']
    have := hfw w hw
    nlinarith

/-- **Lemma 3.3, translated form.**  Translating by `x₀` (`MemBernstein.comp_sub_ofReal`) moves the
near-maximum to `0` and replaces `Λ` by `Λ − x₀`. -/
theorem exists_witness_zero_of_not_isSamplingConst (hτ : 0 ≤ τ) {C : ℝ≥0} (hC : 0 < C)
    (h : ¬ IsSamplingConst τ Λ C) :
    ∃ (f : ℂ → ℂ) (x₀ : ℝ), MemBernstein τ f ∧ (∀ x : ℝ, ‖f x‖ ≤ 1) ∧ 1 / 2 ≤ ‖f 0‖ ∧
      ∀ w ∈ (· - (x₀ : ℂ)) '' Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ 2 / C := by
  obtain ⟨f, x₀, hf, hf1, hfx₀, hfΛ⟩ := exists_witness_of_not_isSamplingConst hτ hC h
  have e : (fun z ↦ f (z + x₀)) = fun z ↦ f (z - ((-x₀ : ℝ) : ℂ)) := by
    ext z
    push_cast
    ring_nf
  refine ⟨fun z ↦ f (z + x₀), x₀, e ▸ hf.comp_sub_ofReal (-x₀), fun x ↦ ?_, by simpa using hfx₀,
    ?_⟩
  · simpa using hf1 (x + x₀)
  · rintro _ ⟨w, hw, rfl⟩
    simpa using hfΛ w hw

end Witness

/-! ### Translation invariance -/

section Translate

variable {τ : ℝ} {Λ : Set ℂ}

/-- Real translates of a sampling set are sampling, with the same constant (compose with
`z ↦ z - t`, which leaves `|Im|` unchanged). -/
theorem IsSamplingConst.translate {C : ℝ≥0} (h : IsSamplingConst τ Λ C) (t : ℝ) :
    IsSamplingConst τ ((· - (t : ℂ)) '' Λ) C := by
  intro f hf
  have hg := h _ (hf.comp_sub_ofReal t)
  calc (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|)))
      ≤ ⨆ z : ℂ, ENNReal.ofReal (‖f (z - t)‖ * Real.exp (-τ * |z.im|)) :=
        iSup_le fun z ↦ le_iSup_of_le (z + t) (by simp)
    _ ≤ C * ⨆ w ∈ Λ, ENNReal.ofReal (‖f (w - t)‖ * Real.exp (-τ * |w.im|)) := hg
    _ ≤ C * ⨆ w ∈ (· - (t : ℂ)) '' Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|)) := by
        gcongr (C : ℝ≥0∞) * ?_
        exact iSup₂_le fun w hw ↦ le_iSup₂_of_le (f := fun w (_ : w ∈ (· - (t : ℂ)) '' Λ) ↦
          ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))) (w - t) (mem_image_of_mem _ hw)
          (by simp)

/-- Real translates of an interpolating set are interpolating, with the same constant. -/
theorem IsInterpolatingWithConst.translate {K : ℝ} (h : IsInterpolatingWithConst τ Λ K) (t : ℝ) :
    IsInterpolatingWithConst τ ((· - (t : ℂ)) '' Λ) K := by
  intro a M ha
  obtain ⟨f, hf, hfa, hfb⟩ := h (fun w ↦ a (w - t)) M (fun w hw ↦ by
    simpa using ha (w - t) ⟨w, hw, rfl⟩)
  refine ⟨fun z ↦ f (z - ((-t : ℝ) : ℂ)), hf.comp_sub_ofReal (-t), ?_, fun x ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    simp [hfa w hw]
  · simpa using hfb (x + t)

/-- Monotonicity of the rectangles `rect t r A = {t < Re z < t + r, |Im z| < A}`. -/
theorem rect_subset_rect {t r A t' r' A' : ℝ} (ht : t' ≤ t) (hr : t + r ≤ t' + r')
    (hA : A ≤ A') : rect t r A ⊆ rect t' r' A' := fun _ ⟨h1, h2, h3⟩ ↦
  ⟨by linarith, by linarith, by linarith⟩

theorem mem_rect_sub_ofReal_iff {z : ℂ} {x t r A : ℝ} :
    z - (x : ℂ) ∈ rect t r A ↔ z ∈ rect (t + x) r A := by
  simp only [rect, mem_ofPred_eq, sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, h3⟩

/-- Rectangle counts of a real translate. -/
theorem encard_translate_inter_rect (Λ : Set ℂ) (x t r A : ℝ) :
    ((· - (x : ℂ)) '' Λ ∩ rect t r A).encard = (Λ ∩ rect (t + x) r A).encard := by
  have e : (· - (x : ℂ)) '' Λ ∩ rect t r A = (· - (x : ℂ)) '' (Λ ∩ rect (t + x) r A) := by
    ext z
    simp only [mem_inter_iff, mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact ⟨w, ⟨hw, mem_rect_sub_ofReal_iff.1 hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwr⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, mem_rect_sub_ofReal_iff.2 hwr⟩
  rw [e, (sub_left_injective.injOn : InjOn (· - (x : ℂ)) _).encard_image]

theorem nMinus_translate (Λ : Set ℂ) (x A r : ℝ) :
    nMinus ((· - (x : ℂ)) '' Λ) A r = nMinus Λ A r := by
  simp only [nMinus, encard_translate_inter_rect]
  exact (Equiv.addRight x).iInf_comp (g := fun t ↦ ((Λ ∩ rect t r A).encard : ℝ≥0∞))

theorem nPlus_translate (Λ : Set ℂ) (x A r : ℝ) :
    nPlus ((· - (x : ℂ)) '' Λ) A r = nPlus Λ A r := by
  simp only [nPlus, encard_translate_inter_rect]
  exact (Equiv.addRight x).iSup_comp (g := fun t ↦ ((Λ ∩ rect t r A).encard : ℝ≥0∞))

theorem lowerDensity_translate (Λ : Set ℂ) (x : ℝ) :
    lowerDensity ((· - (x : ℂ)) '' Λ) = lowerDensity Λ := by
  simp only [lowerDensity, nMinus_translate]

theorem upperDensity_translate (Λ : Set ℂ) (x : ℝ) :
    upperDensity ((· - (x : ℂ)) '' Λ) = upperDensity Λ := by
  simp only [upperDensity, nPlus_translate]

end Translate

/-! ## 4. Lower semicontinuity of the interpolation constant (Beurling Ch. V, Lemma 1) -/

section Interp

variable {ι : Type*} {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ} {τ : ℝ}

/-- **Lemma 4.1** (Beurling, Ch. V, Lemma 1: `K₀(Λ*) ≤ liminf K₀(Λ_n)`).  If all `Λ i` are
interpolating with constant `K` and uniformly `s`-separated, the (non-empty) limit set is
interpolating with constant `K`.

The datum `a` on the limit set is transplanted to every `Λ i`: `b(w) = a(z) e^{τ(|Im w| − |Im z|)}`
if `‖w − z‖ < s/2` for some (unique) `z` of the limit set, `b(w) = 0` otherwise.  Interpolants
`f_i` of `b` on `Λ i` converge (normal families) to `f ∈ 𝓑_τ`, and at the partner `p_i → z` of
`z`, `f_i(p_i) = a(z) e^{τ(|Im p_i| − |Im z|)} → a(z)`, while `f_i(p_i) → f(z)` by locally uniform
convergence. -/
theorem isInterpolatingWithConst_ulimSet (hτ : 0 ≤ τ) {K s : ℝ} (hs : 0 < s)
    (hK : ∀ i, IsInterpolatingWithConst τ (Λ i) K) (hsep : ∀ i, IsESep (Λ i) s)
    (hne : (ulimSet 𝒰 Λ).Nonempty) : IsInterpolatingWithConst τ (ulimSet 𝒰 Λ) K := by
  classical
  intro a M ha
  obtain ⟨z₀, hz₀⟩ := hne
  have hM : 0 ≤ M := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (ha z₀ hz₀)
  have hsepL : IsESep (ulimSet 𝒰 Λ) s := isESep_ulimSet hsep
  -- the transplanted datum (the same for every `i`)
  let b : ℂ → ℂ := fun w ↦ if h : ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < s / 2 then
      a h.choose * (Real.exp (τ * (|w.im| - |h.choose.im|)) : ℂ) else 0
  have hb : ∀ w, ‖b w‖ * Real.exp (-τ * |w.im|) ≤ M := by
    intro w
    by_cases h : ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < s / 2
    · simp only [b, dite_eq_left h]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
        ← Real.exp_add]
      convert ha _ h.choose_spec.1 using 3
      ring
    · simp [b, h, hM]
  have hbz : ∀ z ∈ ulimSet 𝒰 Λ, ∀ w, ‖w - z‖ < s / 2 →
      b w = a z * (Real.exp (τ * (|w.im| - |z.im|)) : ℂ) := by
    intro z hz w hw
    have h : ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < s / 2 := ⟨z, hz, hw⟩
    have hcz : h.choose = z := hsepL.eq_of_norm_sub_lt h.choose_spec.1 hz
      (by rw [norm_sub_rev]; exact h.choose_spec.2) (by rw [norm_sub_rev]; exact hw)
    simp only [b, dite_eq_left h, hcz]
  -- interpolants on every `Λ i` and their limit
  choose f hf hfb hfK using fun i ↦ hK i b M (fun w _ ↦ hb w)
  obtain ⟨g, hg, hgK, hconv⟩ := MemBernstein.exists_tendstoLocallyUniformly 𝒰 hτ hf hfK
  refine ⟨g, hg, fun z hz ↦ ?_, hgK⟩
  obtain ⟨p, hp, hpev⟩ := exists_partner hs hsep hz
  have h1 : Tendsto (fun i ↦ f i (p i)) (𝒰 : Filter ι) (𝓝 (g z)) :=
    hconv.tendsto_comp hg.1.continuous.continuousAt hp
  have hcont : Continuous fun w : ℂ ↦ a z * (Real.exp (τ * (|w.im| - |z.im|)) : ℂ) := by
    fun_prop
  have h2 : Tendsto (fun i ↦ f i (p i)) (𝒰 : Filter ι) (𝓝 (a z)) := by
    have := (hcont.tendsto z).comp hp
    simp only [sub_self, mul_zero, Real.exp_zero, ofReal_one, mul_one] at this
    refine this.congr' ?_
    filter_upwards [hpev] with i hi
    simp only [Function.comp_apply]
    rw [hfb i _ hi.1, hbz z hz _ hi.2.1]
  exact tendsto_nhds_unique h1 h2

end Interp

/-! ## 5. Counting points of the limit set -/

section Count

variable {ι : Type*} {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ} {s : ℝ}

/-- **Lemma 5.1.**  Under uniform `s`-separation and `0 < η ≤ s/2`, for `𝒰`-many `i` the slightly
smaller rectangle contains at most as many points of `Λ i` as the rectangle contains points of the
limit set.  (W2 with `ε = η` gives a map `w ↦ z` into the limit set, injective by separation.  The
hypothesis `0 < s` follows from `0 < η ≤ s/2`; it is kept for the signature of the blueprint.) -/
theorem encard_inter_rect_le_ulimSet (hsep : ∀ i, IsESep (Λ i) s)
    {t r A η : ℝ} (hη : 0 < η) (hηs : η ≤ s / 2) :
    ∀ᶠ i in (𝒰 : Filter ι),
      (Λ i ∩ rect (t + η) (r - 2 * η) (A - η)).encard ≤ (ulimSet 𝒰 Λ ∩ rect t r A).encard := by
  classical
  filter_upwards [eventually_forall_exists_ulimSet (𝒰 := 𝒰) (Λ := Λ) (|t| + |r| + |A|) hη]
    with i hi
  have hex : ∀ w ∈ Λ i ∩ rect (t + η) (r - 2 * η) (A - η),
      ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < η := by
    rintro w ⟨hw, h1, h2, h3⟩
    refine hi w hw ((Complex.norm_le_abs_re_add_abs_im w).trans ?_)
    have hre : |w.re| ≤ |t| + |r| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le t, le_abs_self t, le_abs_self r]
    have him : |w.im| ≤ |A| := by linarith [le_abs_self A]
    linarith
  choose! φ hφ hφw using hex
  refine encard_le_encard_of_injOn (f := φ) ?_ ?_
  · intro w hw
    refine ⟨hφ w hw, ?_⟩
    have hd := hφw w hw
    obtain ⟨-, h1, h2, h3⟩ := hw
    have hre := (Complex.abs_re_le_norm (w - φ w)).trans_lt hd
    have him := (Complex.abs_im_le_norm (w - φ w)).trans_lt hd
    rw [Complex.sub_re, abs_lt] at hre
    rw [Complex.sub_im] at him
    refine ⟨by linarith, by linarith, ?_⟩
    have := abs_sub_abs_le_abs_sub (φ w).im w.im
    rw [abs_sub_comm] at this
    linarith
  · intro w hw w' hw' he
    have h1 := hφw w hw
    have h2 := hφw w' hw'
    rw [he] at h1
    exact (hsep i).eq_of_norm_sub_lt hw.1 hw'.1 (h1.trans_le hηs) (h2.trans_le hηs)

/-- **Corollary 5.2.**  A uniform lower bound `d r ≤ #(Λ i ∩ rect t r A)` (for `r ≥ r₀`) passes to
the limit set, at the cost of `r ↦ r − 1` and `A ↦ A + 1`.  (Lemma 5.1 with
`η = min (s/2) (1/2)`; the statement about the limit set does not depend on `i`.) -/
theorem ofReal_mul_le_encard_inter_rect_ulimSet (hs : 0 < s) (hsep : ∀ i, IsESep (Λ i) s)
    {A d r₀ : ℝ} (hd : 0 ≤ d)
    (hcount : ∀ i, ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ (Λ i ∩ rect t r A).encard) :
    ∀ t : ℝ, ∀ r ≥ r₀ + 1,
      ENNReal.ofReal (d * (r - 1)) ≤ (ulimSet 𝒰 Λ ∩ rect t r (A + 1)).encard := by
  intro t r hr
  set η := min (s / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηs : η ≤ s / 2 := min_le_left _ _
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨i, hi⟩ := (encard_inter_rect_le_ulimSet (𝒰 := 𝒰) (t := t) (r := r) (A := A + 1)
    hsep hη hηs).exists
  have hsub : Λ i ∩ rect (t + η) (r - 2 * η) A ⊆ Λ i ∩ rect (t + η) (r - 2 * η) (A + 1 - η) :=
    inter_subset_inter_right _ (rect_subset_rect le_rfl le_rfl (by linarith))
  calc ENNReal.ofReal (d * (r - 1)) ≤ ENNReal.ofReal (d * (r - 2 * η)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hd)
    _ ≤ (Λ i ∩ rect (t + η) (r - 2 * η) A).encard := hcount i (t + η) (r - 2 * η) (by linarith)
    _ ≤ (Λ i ∩ rect (t + η) (r - 2 * η) (A + 1 - η)).encard := by
        exact_mod_cast encard_le_encard hsub
    _ ≤ (ulimSet 𝒰 Λ ∩ rect t r (A + 1)).encard := by exact_mod_cast hi

end Count

end OCS
