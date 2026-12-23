/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic
public import BandlimitedLipschitz.Sequences

/-!
# Interpolating sequences: constants, subsets, close pairs

The interpolation constant (p. 309), Claims 5, 6 and 10. See `blueprint/M06_Interpolation.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ K ε η : ℝ} {Λ Γ : Set ℝ}

/-- An affine combination of two functions of `B¹_τ`. -/
private theorem memLip_affine_comb (hτ : 0 ≤ τ) {F G : ℂ → ℂ} (hF : MemLip τ F) (hG : MemLip τ G)
    (c₁ c₂ c₃ : ℂ) :
    MemLip τ (fun z ↦ c₁ * F z + c₂ * G z + c₃) ∧
      ∀ z, deriv (fun z ↦ c₁ * F z + c₂ * G z + c₃) z = c₁ * deriv F z + c₂ * deriv G z :=
  ⟨((hF.const_mul c₁).add (hG.const_mul c₂)).add (memLip_const hτ c₃), fun z ↦
    ((((hF.1 z).hasDerivAt.const_mul c₁).add
      ((hG.1 z).hasDerivAt.const_mul c₂)).add_const c₃).deriv⟩

/-- A set has more than two points if and only if it has three different points. -/
private theorem two_lt_encard_iff_exists {s : Set ℝ} :
    2 < s.encard ↔ ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · intro h
    obtain ⟨t, hts, ht⟩ := exists_subset_encard_eq (s := s) (k := 3)
      (by rw [← two_add_one_eq_three]; exact Order.add_one_le_of_lt h)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := encard_eq_three.mp ht
    exact ⟨a, b, c, hts (by simp), hts (by simp), hts (by simp), hab, hac, hbc⟩
  · rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    have h3 : ({a, b, c} : Set ℝ).encard = 3 := encard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hsub : ({a, b, c} : Set ℝ) ⊆ s := by
      simp [insert_subset_iff, ha, hb, hc]
    exact lt_of_lt_of_le (by rw [h3]; decide) (encard_le_encard hsub)

/-! ### The interpolation constant (p. 309) -/

/-- The data of the Baire argument: the functions on `Λ` with Lipschitz constant `1` that vanish
at `x₀`. -/
private def lipData (x₀ : Λ) : Set (Λ → ℂ) :=
  {a | a x₀ = 0 ∧ ∀ x y : Λ, ‖a x - a y‖ ≤ |(x : ℝ) - y|}

/-- The data `a` on `Λ` have a solution in `B¹_τ` with `|F'| ≤ K` on `ℝ`. -/
private def HasSol (τ K : ℝ) (a : Λ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x : Λ, F x = a x) ∧ ∀ x : ℝ, ‖deriv F x‖ ≤ K

/-- Data of `lipData x₀` grow at most like the distance to `x₀`. -/
private lemma norm_le_of_mem_lipData {x₀ : Λ} {a : Λ → ℂ} (ha : a ∈ lipData x₀) (x : Λ) :
    ‖a x‖ ≤ |(x : ℝ) - x₀| := by
  simpa [ha.1] using ha.2 x x₀

/-- The set of normalized data is compact in the product topology. -/
private lemma isCompact_lipData (x₀ : Λ) : IsCompact (lipData x₀) := by
  have hsub : lipData x₀ ⊆ Set.pi univ fun x : Λ ↦ Metric.closedBall (0 : ℂ) |(x : ℝ) - x₀| :=
    fun a ha x _ ↦ by simpa using norm_le_of_mem_lipData ha x
  refine (isCompact_univ_pi fun x : Λ ↦ isCompact_closedBall _ _).of_isClosed_subset ?_ hsub
  have : lipData x₀ =
      {a | a x₀ = 0} ∩ ⋂ x : Λ, ⋂ y : Λ, {a | ‖a x - a y‖ ≤ |(x : ℝ) - y|} := by
    ext a
    simp [lipData]
  rw [this]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_)
  exact isClosed_le ((continuous_apply x).sub (continuous_apply y)).norm continuous_const

/-- The data that have a solution with constant `n` form a closed set, by normal families. -/
private lemma isClosed_setOf_hasSol (hτ : 0 ≤ τ) (x₀ : Λ) (n : ℕ) :
    IsClosed {a : lipData x₀ | HasSol τ n a.val} := by
  refine isClosed_of_closure_subset fun a ha ↦ ?_
  obtain ⟨𝒰, hmem, hle⟩ := mem_closure_iff_ultrafilter.mp ha
  have hch : ∀ i : lipData x₀, ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x : ℝ, ‖deriv F x‖ ≤ n) ∧
      ‖F 0‖ ≤ n * |(x₀ : ℝ)| ∧ (HasSol τ n i.val → ∀ x : Λ, F x = i.val x) := by
    intro i
    by_cases hi : HasSol τ n i.val
    · obtain ⟨F, hF, hFa, hFd⟩ := hi
      refine ⟨F, hF, hFd, ?_, fun _ ↦ hFa⟩
      have h0 : F (x₀ : ℝ) = 0 := (hFa x₀).trans i.property.1
      simpa [h0] using hF.norm_sub_le hFd 0 x₀
    · exact ⟨fun _ ↦ 0, memLip_const hτ 0, fun x ↦ by simp, by simpa using by positivity,
        fun h ↦ absurd h hi⟩
  choose F hF hFd hF0 hFa using hch
  obtain ⟨G, hG, hGd, hlim, -⟩ := MemLip.exists_tendstoLocallyUniformly 𝒰 hτ hF hFd hF0
  refine ⟨G, hG, fun x ↦ ?_, hGd⟩
  refine tendsto_nhds_unique
    ((hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (x : ℂ))) ?_
  have h1 : Tendsto (fun i : lipData x₀ ↦ i.val x) (𝒰 : Filter (lipData x₀)) (𝓝 (a.val x)) :=
    (((continuous_apply x).comp continuous_subtypeVal).tendsto a).mono_left hle
  refine h1.congr' ?_
  filter_upwards [hmem] with i hi using (hFa i hi x).symm

/-- The Baire category step: for some `n`, all normalized data near some solvable data `a₀` on a
finite set have a solution with constant `n`. -/
private lemma exists_nhds_hasSol (hτ : 0 ≤ τ) (h : IsInterpolating τ Λ) (x₀ : Λ) :
    ∃ (n : ℕ) (a₀ : Λ → ℂ), a₀ ∈ lipData x₀ ∧ HasSol τ n a₀ ∧ ∃ (S : Finset Λ) (r : ℝ),
      0 < r ∧ ∀ c ∈ lipData x₀, (∀ x ∈ S, ‖c x - a₀ x‖ < r) → HasSol τ n c := by
  have : CompactSpace (lipData x₀) := isCompact_iff_compactSpace.mp (isCompact_lipData x₀)
  have : Nonempty (lipData x₀) := ⟨⟨0, rfl, fun x y ↦ by simp⟩⟩
  set E : ℕ → Set (lipData x₀) := fun n ↦ {a | HasSol τ n a.val}
  have hunion : ⋃ n, E n = univ := by
    refine eq_univ_of_forall fun a ↦ mem_iUnion.mpr ?_
    set b : ℝ → ℂ := Function.extend Subtype.val a.val 0
    have hbx : ∀ x : Λ, b x = a.val x := fun x ↦ Subtype.val_injective.extend_apply _ _ x
    have hlip : LipOn Λ b 1 := by
      intro x hx y hy
      rw [hbx ⟨x, hx⟩, hbx ⟨y, hy⟩, one_mul]
      exact a.property.2 _ _
    obtain ⟨F, hF, hFa⟩ := h b (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((divDiffNorm_le_ofReal_iff zero_le_one).mpr hlip))
    obtain ⟨n, hn⟩ := exists_nat_ge (lipNorm F).toReal
    refine ⟨n, F, hF, fun x ↦ (hFa x x.property).trans (hbx x), ?_⟩
    refine (lipNorm_le_ofReal_iff n.cast_nonneg).mp ?_
    exact (ENNReal.ofReal_toReal hF.lipNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal hn)
  obtain ⟨n, a₀, ha₀⟩ :=
    nonempty_interior_of_iUnion_of_closed (isClosed_setOf_hasSol hτ x₀) hunion
  obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp (isOpen_interior (s := E n))
  have ha₀U : a₀.val ∈ U := by
    rw [← hU] at ha₀
    exact ha₀
  obtain ⟨S, u, hu, hSu⟩ := isOpen_pi_iff.mp hUo a₀.val ha₀U
  have : ∀ x ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0, Metric.ball (a₀.val x) r ⊆ u x := by
    intro x hx
    obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (hu x hx).1 _ (hu x hx).2
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact (Metric.ball_subset_ball hs.2.le).trans hru
  obtain ⟨r, hr, hr0⟩ := (((eventually_all_finset S).mpr this).and self_mem_nhdsWithin).exists
  refine ⟨n, a₀.val, a₀.property, interior_subset (s := E n) ha₀, S, r, hr0, fun c hc hcS ↦ ?_⟩
  refine interior_subset (s := E n) (show (⟨c, hc⟩ : lipData x₀) ∈ interior (E n) from ?_)
  rw [← hU]
  refine hSu fun x hx ↦ hr x hx ?_
  rw [Metric.mem_ball, dist_eq_norm]
  exact hcS x hx

/-- All normalized data have a solution with one constant: `b` is an affine combination of `a₀` and
of data near `a₀`. -/
private lemma exists_forall_hasSol (hτ : 0 ≤ τ) (h : IsInterpolating τ Λ) (x₀ : Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b ∈ lipData x₀, HasSol τ K b := by
  obtain ⟨n, a₀, ha₀, ⟨F₀, hF₀, hF₀a, hF₀d⟩, S, r, hr0, hS⟩ := exists_nhds_hasSol hτ h x₀
  set D : ℝ := 1 + ∑ x ∈ S, |(x : ℝ) - x₀|
  have hD0 : 0 < D := by positivity
  set t : ℝ := min 1 (r / (4 * D))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htr : t * (2 * D) < r := by
    have h1 : t * (4 * D) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_pos ht0 hD0]
  set K : ℝ := 2 * n / t with hK
  refine ⟨K, by positivity, fun b hb ↦ ?_⟩
  set c : Λ → ℂ := fun x ↦ (1 - t : ℝ) * a₀ x + (t : ℝ) * b x with hc
  have hcX : c ∈ lipData x₀ := by
    refine ⟨by simp [hc, ha₀.1, hb.1], fun x y ↦ ?_⟩
    have e : c x - c y = (1 - t : ℝ) * (a₀ x - a₀ y) + (t : ℝ) * (b x - b y) := by
      simp only [c]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht1),
      Complex.norm_of_nonneg ht0.le]
    nlinarith [mul_le_mul_of_nonneg_left (ha₀.2 x y) (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_left (hb.2 x y) ht0.le]
  obtain ⟨F₁, hF₁, hF₁a, hF₁d⟩ : HasSol τ n c := by
    refine hS c hcX fun x hx ↦ ?_
    have e : c x - a₀ x = (t : ℝ) * (b x - a₀ x) := by
      simp only [c]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_of_nonneg ht0.le]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ ht0.le) htr
    have h3 : |(x : ℝ) - x₀| ≤ D := by
      have := Finset.single_le_sum (f := fun y : Λ ↦ |(y : ℝ) - x₀|)
        (fun _ _ ↦ abs_nonneg _) hx
      linarith
    linarith [norm_sub_le (b x) (a₀ x), norm_le_of_mem_lipData hb x, norm_le_of_mem_lipData ha₀ x]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  obtain ⟨hm, hd⟩ := memLip_affine_comb hτ hF₁ hF₀ (t : ℂ)⁻¹ (-((t : ℂ)⁻¹ * (1 - t : ℝ))) 0
  refine ⟨_, hm, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [hF₁a, hF₀a, hc]
    field_simp
    ring
  · rw [hd]
    have e : (t : ℂ)⁻¹ * deriv F₁ x + -((t : ℂ)⁻¹ * (1 - t : ℝ)) * deriv F₀ x
        = (t : ℂ)⁻¹ * (deriv F₁ x - (1 - t : ℝ) * deriv F₀ x) := by ring
    rw [e, norm_mul, norm_inv, Complex.norm_of_nonneg ht0.le, hK, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht0.le)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht1), two_mul]
    refine add_le_add (hF₁d x) ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hF₀d x)

/-- **The interpolation constant** (p. 309): an interpolating sequence is interpolating with a
constant. -/
theorem IsInterpolating.exists_interpWith (hτ : 0 ≤ τ) (h : IsInterpolating τ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ InterpWith τ Λ K := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, fun a M _ _ ↦ ⟨fun _ ↦ 0, memLip_const hτ 0, by simp, fun x ↦ by simp⟩⟩
  obtain ⟨K, hK0, hsol⟩ := exists_forall_hasSol hτ h ⟨x₀, hx₀⟩
  refine ⟨K, hK0, fun a M hM ha ↦ ?_⟩
  rcases hM.eq_or_lt with rfl | hM0
  · refine ⟨fun _ ↦ a x₀, memLip_const hτ _, fun x hx ↦ ?_, fun x ↦ by simp⟩
    have := ha x hx x₀ hx₀
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this.symm
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  obtain ⟨F, hF, hFa, hFd⟩ := hsol (fun x ↦ (a x - a x₀) / M) ⟨by simp, fun x y ↦ by
    rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, Complex.norm_of_nonneg hM,
      div_le_iff₀ hM0, mul_comm]
    exact ha x x.property y y.property⟩
  obtain ⟨hm, hd⟩ := memLip_affine_comb hτ hF hF (M : ℂ) 0 (a x₀)
  refine ⟨_, hm, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · simp only [hFa ⟨x, hx⟩]
    field_simp
    ring
  · rw [hd, zero_mul, add_zero, norm_mul, Complex.norm_of_nonneg hM, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hFd x) hM

/-- The infimum in the definition of `K₀(Λ)` is attained. -/
theorem interpConst_le_ofReal_iff (hτ : 0 ≤ τ) (hK : 0 ≤ K) :
    interpConst τ Λ ≤ ENNReal.ofReal K ↔ InterpWith τ Λ K := by
  constructor
  · intro h a M hM ha
    have hda : divDiffNorm Λ a ≤ ENNReal.ofReal M := (divDiffNorm_le_ofReal_iff hM).mpr ha
    have hj : ∀ j : ℕ, ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = a x) ∧
        ∀ x : ℝ, ‖deriv F x‖ ≤ (K + 1 / (j + 1)) * M := by
      intro j
      have hKj : 0 ≤ K + 1 / ((j : ℝ) + 1) := by positivity
      have hlt : interpConst τ Λ < ENNReal.ofReal (K + 1 / (j + 1)) := by
        refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
        exact lt_add_of_pos_right _ (by positivity)
      obtain ⟨C, hC, hCl⟩ := sInf_lt_iff.mp hlt
      obtain ⟨F, hF, hFa, hFd⟩ := hC a (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hda)
      refine ⟨F, hF, hFa, (lipNorm_le_ofReal_iff (mul_nonneg hKj hM)).mp ?_⟩
      rw [ENNReal.ofReal_mul hKj]
      exact hFd.trans (mul_le_mul' hCl.le hda)
    choose F hF hFa hFd using hj
    rcases Λ.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨fun _ ↦ 0, memLip_const hτ 0, by simp, fun x ↦ by simpa using mul_nonneg hK hM⟩
    have hbd : ∀ (j : ℕ) (x : ℝ), ‖deriv (F j) x‖ ≤ (K + 1) * M := by
      intro j x
      refine (hFd j x).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hM)
      exact (div_le_one (by positivity)).mpr (by simp)
    have h0 : ∀ j, ‖F j 0‖ ≤ ‖a x₀‖ + (K + 1) * M * |x₀| := by
      intro j
      have h1 := (hF j).norm_sub_le (hbd j) 0 x₀
      rw [Complex.ofReal_zero, hFa j x₀ hx₀, zero_sub, abs_neg] at h1
      linarith [norm_le_norm_add_norm_sub' (F j 0) (a x₀)]
    set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
    have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    obtain ⟨G, hG, -, hlim, hlim'⟩ := MemLip.exists_tendstoLocallyUniformly 𝒰 hτ hF hbd h0
    refine ⟨G, hG, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have hl := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (x : ℂ))
      refine tendsto_nhds_unique hl (tendsto_const_nhds.congr fun j ↦ ?_)
      exact (hFa j x hx).symm
    · have h2 : Tendsto (fun j : ℕ ↦ (K + 1 / (j + 1)) * M) (𝒰 : Filter ℕ) (𝓝 ((K + 0) * M)) :=
        ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const M).mono_left
          h𝒰le
      rw [add_zero] at h2
      have hl := (hlim'.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (x : ℂ))
      exact le_of_tendsto_of_tendsto' hl.norm h2 fun j ↦ hFd j x
  · intro h
    refine sInf_le fun a ha ↦ ?_
    have hM : 0 ≤ (divDiffNorm Λ a).toReal := ENNReal.toReal_nonneg
    obtain ⟨F, hF, hFa, hFd⟩ := h a _ hM
      ((divDiffNorm_le_ofReal_iff hM).mp (ENNReal.ofReal_toReal ha).symm.le)
    refine ⟨F, hF, hFa, ?_⟩
    have := (lipNorm_le_ofReal_iff (mul_nonneg hK hM)).mpr hFd
    rwa [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal ha] at this

/-- A sequence is interpolating if and only if its interpolation constant is finite. -/
theorem isInterpolating_iff_interpConst_ne_top (hτ : 0 ≤ τ) :
    IsInterpolating τ Λ ↔ interpConst τ Λ ≠ ∞ := by
  constructor
  · intro h
    obtain ⟨K, hK, hi⟩ := h.exists_interpWith hτ
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((interpConst_le_ofReal_iff hτ hK).mpr hi)
  · intro h
    exact ((interpConst_le_ofReal_iff hτ ENNReal.toReal_nonneg).mp
      (ENNReal.ofReal_toReal h).symm.le).isInterpolating

/-- An approximate solution of the interpolation problem gives a solution, by iteration. -/
theorem interpWith_of_approx (hτ : 0 ≤ τ) {q : ℝ} (hK : 0 ≤ K) (hq0 : 0 ≤ q) (hq : q < 1)
    (h : ∀ (a : ℝ → ℂ) (M : ℝ), 0 ≤ M → LipOn Λ a M → ∃ F : ℂ → ℂ, MemLip τ F ∧
      (∀ x : ℝ, ‖deriv F x‖ ≤ K * M) ∧ LipOn Λ (fun x ↦ a x - F x) (q * M)) :
    InterpWith τ Λ (K / (1 - q)) := by
  intro a M hM ha
  have hq1 : 0 < 1 - q := sub_pos.mpr hq
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ ↦ 0, memLip_const hτ 0, by simp, fun x ↦ by
      simpa using mul_nonneg (div_nonneg hK hq1.le) hM⟩
  have hstep : ∀ (b : ℝ → ℂ) (N : ℝ), ∃ F : ℂ → ℂ, 0 ≤ N → LipOn Λ b N → MemLip τ F ∧
      (∀ x : ℝ, ‖deriv F x‖ ≤ K * N) ∧ LipOn Λ (fun x ↦ b x - F x) (q * N) := by
    intro b N
    by_cases hb : 0 ≤ N ∧ LipOn Λ b N
    · obtain ⟨F, hF⟩ := h b N hb.1 hb.2
      exact ⟨F, fun _ _ ↦ hF⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hb⟩
  choose Φ hΦ using hstep
  let r : ℕ → ℝ → ℂ := Nat.rec a fun p b x ↦ b x - Φ b (q ^ p * M) x
  have hrs : ∀ p x, r (p + 1) x = r p x - Φ (r p) (q ^ p * M) x := fun _ _ ↦ rfl
  have hN : ∀ p : ℕ, 0 ≤ q ^ p * M := fun p ↦ mul_nonneg (pow_nonneg hq0 p) hM
  have hr : ∀ p, LipOn Λ (r p) (q ^ p * M) := by
    intro p
    induction p with
    | zero => rw [pow_zero, one_mul]; exact ha
    | succ p ih =>
      rw [pow_succ', mul_assoc]
      exact (hΦ _ _ (hN p) ih).2.2
  set F : ℕ → ℂ → ℂ := fun p ↦ Φ (r p) (q ^ p * M) with hF
  have hFm : ∀ p, MemLip τ (F p) := fun p ↦ (hΦ _ _ (hN p) (hr p)).1
  have hFd : ∀ p, ∀ x : ℝ, ‖deriv (F p) x‖ ≤ K * (q ^ p * M) := fun p ↦
    (hΦ _ _ (hN p) (hr p)).2.1
  set S : ℕ → ℂ → ℂ := fun p z ↦ ∑ j ∈ Finset.range p, F j z with hS
  have hSm : ∀ p, MemLip τ (S p) := by
    intro p
    induction p with
    | zero => simpa [hS] using memLip_const hτ 0
    | succ p ih =>
      simp only [hS, Finset.sum_range_succ]
      exact ih.add (hFm p)
  have hSd : ∀ p z, deriv (S p) z = ∑ j ∈ Finset.range p, deriv (F j) z := fun p z ↦
    deriv_fun_sum fun j _ ↦ (hFm j).1 z
  have hSb : ∀ p, ∀ x : ℝ, ‖deriv (S p) x‖ ≤ K / (1 - q) * M := by
    intro p x
    rw [hSd]
    refine (norm_sum_le_of_le _ fun j _ ↦ hFd j x).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM
    rw [← tsum_geometric_of_lt_one hq0 hq]
    exact (summable_geometric_of_lt_one hq0 hq).sum_le_tsum _ fun j _ ↦ pow_nonneg hq0 j
  have hrS : ∀ p x, r p x = a x - S p x := by
    intro p x
    induction p with
    | zero => simp [hS, r]
    | succ p ih =>
      rw [hrs, ih]
      simp only [hS, hF, Finset.sum_range_succ]
      ring
  set G : ℕ → ℂ → ℂ := fun p z ↦ 1 * S p z + 0 * S p z + (a x₀ - S p x₀) with hG
  have hGm : ∀ p, MemLip τ (G p) := fun p ↦
    (memLip_affine_comb hτ (hSm p) (hSm p) 1 0 _).1
  have hGd : ∀ p, ∀ x : ℝ, ‖deriv (G p) x‖ ≤ K / (1 - q) * M := by
    intro p x
    rw [(memLip_affine_comb hτ (hSm p) (hSm p) 1 0 _).2, one_mul, zero_mul, add_zero]
    exact hSb p x
  have hG0 : ∀ p, ‖G p 0‖ ≤ ‖a x₀‖ + K / (1 - q) * M * |x₀| := by
    intro p
    have h1 := (hGm p).norm_sub_le (hGd p) 0 x₀
    have h2 : G p x₀ = a x₀ := by simp [hG]
    rw [Complex.ofReal_zero, h2, zero_sub, abs_neg] at h1
    linarith [norm_le_norm_add_norm_sub' (G p 0) (a x₀)]
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨H, hH, hHd, hlim, -⟩ := MemLip.exists_tendstoLocallyUniformly 𝒰 hτ hGm hGd hG0
  refine ⟨H, hH, fun x hx ↦ ?_, hHd⟩
  have hl := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (x : ℂ))
  refine tendsto_nhds_unique hl ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ p, ‖G p x - a x‖ ≤ q ^ p * M * |x - x₀| := by
    intro p
    have e : G p x - a x = -(r p x - r p x₀) := by
      rw [hrS, hrS]
      simp only [hG]
      ring
    rw [e, norm_neg]
    exact hr p x hx x₀ hx₀
  have h0 : Tendsto (fun p : ℕ ↦ q ^ p * M * |x - x₀|) (𝒰 : Filter ℕ) (𝓝 (0 * M * |x - x₀|)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const M).mul_const _).mono_left h𝒰le
  rw [zero_mul, zero_mul] at h0
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hb h0

/-- **Claim 5.** Short intervals have at most two points of an interpolating sequence. -/
theorem IsInterpolating.exists_encard_le_two (hτ : 0 < τ) (h : IsInterpolating τ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2 := by
  obtain ⟨K, hK, hi⟩ := h.exists_interpWith hτ.le
  have hτK : 0 ≤ τ * K := mul_nonneg hτ.le hK
  set ε : ℝ := 1 / (τ * K + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : τ * ε * K < 2 := by
    have e : τ * ε * K = τ * K / (τ * K + 1) := by
      rw [hε]
      ring
    rw [e, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨ε, hε0, fun x ↦ le_of_not_gt fun hc ↦ ?_⟩
  have key : ∀ x₁ ∈ Λ ∩ Ioo x (x + ε), ∀ x₂ ∈ Λ ∩ Ioo x (x + ε), ∀ x₃ ∈ Λ ∩ Ioo x (x + ε),
      x₁ < x₂ → x₂ < x₃ → False := by
    intro x₁ h₁ x₂ h₂ x₃ h₃ h12 h23
    have hlip : LipOn Λ (fun y ↦ ((|y - x₂| : ℝ) : ℂ)) 1 := by
      intro u _ v _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
      simpa using abs_abs_sub_abs_le_abs_sub (u - x₂) (v - x₂)
    obtain ⟨F, hF, hFa, hFd⟩ := hi _ 1 zero_le_one hlip
    have hFK : ∀ y : ℝ, ‖deriv F y‖ ≤ K := fun y ↦ (hFd y).trans_eq (mul_one K)
    have h31 := h₃.2.2
    have h11 := h₁.2.1
    have hd := hF.norm_divDiff_sub_divDiff_le (ε := ε) hτ.le hFK (x := x₂) (y := x₃) (x' := x₁)
      (y' := x₂) h23.ne h12.ne
      (by rw [abs_of_pos (sub_pos.mpr h12)]; linarith)
      (by rw [abs_of_pos (sub_pos.mpr h23)]; linarith)
    have e1 : (F x₃ - F x₂) / ((x₃ : ℂ) - x₂) = 1 := by
      have : (x₃ : ℂ) - x₂ ≠ 0 := by
        exact_mod_cast (sub_pos.mpr h23).ne'
      rw [hFa _ h₃.1, hFa _ h₂.1, abs_of_pos (sub_pos.mpr h23), sub_self, abs_zero]
      push_cast
      field_simp
      ring
    have e2 : (F x₂ - F x₁) / ((x₂ : ℂ) - x₁) = -1 := by
      have : (x₂ : ℂ) - x₁ ≠ 0 := by
        exact_mod_cast (sub_pos.mpr h12).ne'
      rw [hFa _ h₁.1, hFa _ h₂.1, abs_of_neg (sub_neg.mpr h12), sub_self, abs_zero]
      push_cast
      field_simp
      ring
    rw [e1, e2] at hd
    norm_num at hd
    linarith
  obtain ⟨p, u, v, hp, hu, hv, hpu, hpv, huv⟩ := two_lt_encard_iff_exists.mp hc
  rcases hpu.lt_or_gt with h1 | h1 <;> rcases hpv.lt_or_gt with h2 | h2 <;>
    rcases huv.lt_or_gt with h3 | h3
  all_goals first
    | exact key p hp u hu v hv h1 h3
    | exact key p hp v hv u hu h2 h3
    | exact key u hu p hp v hv h1 h2
    | exact key u hu v hv p hp h3 h2
    | exact key v hv p hp u hu h2 h1
    | exact key v hv u hu p hp h3 h1

/-- The sequence `Γ` of Section 3: the second points of the close pairs of `Λ` are moved to the
right by `ε`. -/
def shiftSecond (Λ : Set ℝ) (η ε : ℝ) : Set ℝ :=
  (Λ \ secondPoints Λ η) ∪ (fun x ↦ x + ε) '' secondPoints Λ η

open Classical in
/-- The map that moves the second points of the close pairs by `ε`. -/
private def shiftMap (Λ : Set ℝ) (η ε u : ℝ) : ℝ :=
  if u ∈ secondPoints Λ η then u + ε else u

/-- A second point is moved by `ε`. -/
private lemma shiftMap_of_mem {u : ℝ} (hu : u ∈ secondPoints Λ η) : shiftMap Λ η ε u = u + ε :=
  ite_eq_left hu

/-- The other points are not moved. -/
private lemma shiftMap_of_notMem {u : ℝ} (hu : u ∉ secondPoints Λ η) : shiftMap Λ η ε u = u :=
  ite_eq_right hu

/-- The points are moved by at most `ε`. -/
private lemma abs_shiftMap_sub_le (hε : 0 ≤ ε) (u : ℝ) : |shiftMap Λ η ε u - u| ≤ ε := by
  unfold shiftMap
  split_ifs
  · rw [add_sub_cancel_left, abs_of_nonneg hε]
  · simpa using hε

/-- The points are moved to the right. -/
private lemma le_shiftMap (hε : 0 ≤ ε) (u : ℝ) : u ≤ shiftMap Λ η ε u := by
  unfold shiftMap
  split_ifs <;> linarith

/-- `shiftSecond` is the image of `Λ` under `shiftMap`. -/
private theorem shiftSecond_eq_image (ε : ℝ) : shiftSecond Λ η ε = shiftMap Λ η ε '' Λ := by
  have hsub : secondPoints Λ η ⊆ Λ := fun _ h ↦ h.1
  ext z
  constructor
  · rintro (⟨hz, hn⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨z, hz, shiftMap_of_notMem hn⟩
    · exact ⟨u, hsub hu, shiftMap_of_mem hu⟩
  · rintro ⟨u, hu, rfl⟩
    by_cases hs : u ∈ secondPoints Λ η
    · exact Or.inr ⟨u, hs, (shiftMap_of_mem hs).symm⟩
    · rw [shiftMap_of_notMem hs]
      exact Or.inl ⟨hu, hs⟩

/-- The partner of a second point is not a second point. -/
private theorem partner_not_second (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) {p y : ℝ}
    (hp : p ∈ Λ) (hy : y ∈ Λ) (h1 : y - η < p) (h2 : p < y) : p ∉ secondPoints Λ η := by
  rintro ⟨-, w, hw, h3, h4⟩
  refine (h ((w + y) / 2 - η)).not_gt (two_lt_encard_iff_exists.mpr ⟨w, p, y, ⟨hw, ?_⟩, ⟨hp, ?_⟩,
    ⟨hy, ?_⟩, h4.ne, (h4.trans h2).ne, h2.ne⟩)
  all_goals constructor <;> linarith

/-- A second point has only one partner. -/
private theorem partner_unique (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) {p p' y : ℝ}
    (hp : p ∈ Λ) (hp' : p' ∈ Λ) (hy : y ∈ Λ) (h1 : y - η < p) (h2 : p < y) (h1' : y - η < p')
    (h2' : p' < y) : p = p' := by
  by_contra hne
  refine (h (y - 3 / 2 * η)).not_gt (two_lt_encard_iff_exists.mpr
    ⟨p, p', y, ⟨hp, ?_⟩, ⟨hp', ?_⟩, ⟨hy, ?_⟩, hne, h2.ne, h2'.ne⟩)
  all_goals constructor <;> linarith

/-- Two different points of `Λ` are moved to points at distance at least `ε`. -/
private theorem le_abs_shiftMap_sub (hε : 0 < ε) (hεη : 2 * ε ≤ η)
    (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) {u v : ℝ} (hu : u ∈ Λ) (hv : v ∈ Λ)
    (hne : u ≠ v) : ε ≤ |shiftMap Λ η ε u - shiftMap Λ η ε v| := by
  wlog huv : u < v generalizing u v
  · rw [abs_sub_comm]
    exact this hv hu hne.symm (lt_of_le_of_ne (not_lt.mp huv) hne.symm)
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  by_cases hd : v - η < u
  · have hvs : v ∈ secondPoints Λ η := ⟨hv, u, hu, hd, huv⟩
    rw [shiftMap_of_mem hvs, shiftMap_of_notMem (partner_not_second h hu hv hd huv)]
    linarith
  · have := abs_le.mp (abs_shiftMap_sub_le (Λ := Λ) (η := η) hε.le u)
    linarith [le_shiftMap (Λ := Λ) (η := η) hε.le v]

/-- Moving the second points by a small `ε` gives a separated sequence. -/
theorem isSeparated_shiftSecond (hε : 0 < ε) (hεη : 2 * ε ≤ η)
    (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) : IsSeparated (shiftSecond Λ η ε) := by
  rw [shiftSecond_eq_image ε]
  refine ⟨ε, hε, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
  exact le_abs_shiftMap_sub hε hεη h hu hv fun he ↦ hne (by rw [he])

/-- Moving the second points by a small `ε` does not change the upper density. -/
theorem upperDensity_shiftSecond (hε : 0 < ε) (hεη : 2 * ε ≤ η)
    (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) :
    upperDensity (shiftSecond Λ η ε) = upperDensity Λ := by
  rw [shiftSecond_eq_image ε]
  refine upperDensity_image_of_abs_sub_le (ε := ε) (fun u hu v hv he ↦ ?_)
    fun u _ ↦ abs_shiftMap_sub_le hε.le u
  by_contra hne
  have := le_abs_shiftMap_sub hε hεη h hu hv hne
  rw [he, sub_self, abs_zero] at this
  linarith

/-- The data `c` on `Λ` of the proof of Claim 6, for data `a` on the moved sequence: `c` is within
`ε M` of the moved data, and on a close pair it has the divided difference of `a`. -/
private lemma exists_shiftData (hε : 0 < ε) (hεη : 2 * ε ≤ η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) {a : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : LipOn (shiftMap Λ η ε '' Λ) a M) :
    ∃ c : ℝ → ℂ, LipOn Λ c (3 * M) ∧ (∀ u ∈ Λ, ‖c u - a (shiftMap Λ η ε u)‖ ≤ ε * M) ∧
      ∀ u ∈ Λ, ∀ v ∈ Λ, v - η < u → u < v → c u = a u ∧
        (c v - c u) * (((v + ε : ℝ) : ℂ) - u) = (a (v + ε : ℝ) - a u) * ((v : ℂ) - u) := by
  set φ : ℝ → ℝ := shiftMap Λ η ε
  have hφΓ : ∀ u ∈ Λ, ∀ v ∈ Λ, ‖a (φ u) - a (φ v)‖ ≤ M * |φ u - φ v| := fun u hu v hv ↦
    ha _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)
  have hex : ∀ y : ℝ, ∃ p : ℝ, y ∈ secondPoints Λ η → p ∈ Λ ∧ y - η < p ∧ p < y := by
    intro y
    by_cases hy : y ∈ secondPoints Λ η
    · obtain ⟨-, p, hp⟩ := hy
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose par hpar using hex
  classical
  set c : ℝ → ℂ := fun u ↦ if u ∈ secondPoints Λ η then
    a (par u) + ((u - par u : ℝ) : ℂ) / ((u + ε - par u : ℝ) : ℂ) * (a (u + ε) - a (par u))
    else a u
  -- the two facts for a pair of partners
  have hpartner : ∀ u ∈ Λ, ∀ v ∈ Λ, v - η < u → u < v → c u = a u ∧
      c v = a u + ((v - u : ℝ) : ℂ) / ((v + ε - u : ℝ) : ℂ) * (a (v + ε) - a u) ∧
      ‖a (v + ε) - a u‖ ≤ M * (v + ε - u) := by
    intro u hu v hv hd huv
    have hvs : v ∈ secondPoints Λ η := ⟨hv, u, hu, hd, huv⟩
    have hun := partner_not_second h2 hu hv hd huv
    obtain ⟨hp, hp1, hp2⟩ := hpar v hvs
    have hpu : par v = u := partner_unique h2 hp hu hv hp1 hp2 hd huv
    refine ⟨ite_eq_right hun, by simp only [c, ite_eq_left hvs, hpu], ?_⟩
    have := hφΓ v hv u hu
    simp only [φ, shiftMap_of_mem hvs, shiftMap_of_notMem hun] at this
    rwa [abs_of_pos (by linarith : 0 < v + ε - u)] at this
  have hcφ : ∀ u ∈ Λ, ‖c u - a (φ u)‖ ≤ ε * M := by
    intro u hu
    by_cases hs : u ∈ secondPoints Λ η
    · obtain ⟨hp, hp1, hp2⟩ := hpar u hs
      obtain ⟨-, e2, hb⟩ := hpartner _ hp u hu hp1 hp2
      have hpos : 0 < u + ε - par u := by linarith
      have hne : ((u + ε - par u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have e : c u - a (φ u) =
          -((ε : ℂ) / ((u + ε - par u : ℝ) : ℂ) * (a (u + ε) - a (par u))) := by
        have e3 : ((u - par u : ℝ) : ℂ) = ((u + ε - par u : ℝ) : ℂ) - ε := by
          push_cast
          ring
        simp only [φ, shiftMap_of_mem hs]
        rw [e2, e3, sub_div, div_self hne]
        ring
      rw [e, norm_neg, norm_mul, norm_div, Complex.norm_of_nonneg hε.le,
        Complex.norm_of_nonneg hpos.le]
      refine (mul_le_mul_of_nonneg_left hb (div_nonneg hε.le hpos.le)).trans_eq ?_
      field_simp
    · simp only [c, φ, ite_eq_right hs, shiftMap_of_notMem hs, sub_self, norm_zero]
      exact mul_nonneg hε.le hM
  have hclip : LipOn Λ c (3 * M) := by
    intro u hu v hv
    wlog huv : u < v generalizing u v
    · rcases (not_lt.mp huv).eq_or_lt with he | he
      · simp [he]
      · rw [norm_sub_rev, abs_sub_comm]
        exact this v hv u hu he
    rw [norm_sub_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr huv)]
    have hvu : 0 ≤ M * (v - u) := mul_nonneg hM (sub_pos.mpr huv).le
    by_cases hd : v - η < u
    · obtain ⟨e1, e2, hb⟩ := hpartner u hu v hv hd huv
      have hpos : 0 < v + ε - u := by linarith
      rw [e1, e2, add_sub_cancel_left, norm_mul, norm_div,
        Complex.norm_of_nonneg (sub_pos.mpr huv).le, Complex.norm_of_nonneg hpos.le]
      refine (mul_le_mul_of_nonneg_left hb (div_nonneg (sub_pos.mpr huv).le hpos.le)).trans ?_
      have e : (v - u) / (v + ε - u) * (M * (v + ε - u)) = M * (v - u) := by field_simp
      rw [e]
      linarith
    · have : η ≤ v - u := by linarith [not_lt.mp hd]
      have h5 : |φ v - φ u| ≤ v - u + 2 * ε := by
        have a1 := abs_le.mp (abs_shiftMap_sub_le (Λ := Λ) (η := η) hε.le u)
        have a2 := abs_le.mp (abs_shiftMap_sub_le (Λ := Λ) (η := η) hε.le v)
        rw [abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      have h6 : ‖c v - c u‖ ≤ ε * M + M * (v - u + 2 * ε) + ε * M := by
        have e : c v - c u = (c v - a (φ v)) + (a (φ v) - a (φ u)) - (c u - a (φ u)) := by ring
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (hcφ v hv) ((hφΓ v hv u hu).trans ?_))) (hcφ u hu))
        exact mul_le_mul_of_nonneg_left h5 hM
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * ε ≤ v - u by linarith) hM]
  refine ⟨c, hclip, hcφ, fun u hu v hv hd huv ↦ ?_⟩
  obtain ⟨e1, e2, -⟩ := hpartner u hu v hv hd huv
  refine ⟨e1, ?_⟩
  have hne : ((v + ε - u : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : 0 < v + ε - u).ne'
  rw [e2, e1, add_sub_cancel_left, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  field_simp

/-- The error `a - F` of Claim 6 on a close pair: by Bernstein's inequality the divided differences
of `F` on the pair and on the moved pair are close. -/
private lemma norm_error_le_of_close (hτ : 0 ≤ τ) (hε : 0 < ε) {F : ℂ → ℂ} (hF : MemLip τ F)
    {B : ℝ} (hFd : ∀ x : ℝ, ‖deriv F x‖ ≤ B) {a : ℝ → ℂ} {u v : ℝ} (huv : u < v)
    (hu : F u = a u)
    (hΔ : (F v - F u) * (((v + ε : ℝ) : ℂ) - u) = (a (v + ε : ℝ) - a u) * ((v : ℂ) - u)) :
    ‖(a (v + ε : ℝ) - F (v + ε : ℝ)) - (a u - F u)‖ ≤ τ * ε * B * (v + ε - u) := by
  have hpos : 0 < v + ε - u := by linarith
  have hne : ((v + ε : ℝ) : ℂ) - u ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact_mod_cast hpos.ne'
  have hne' : (v : ℂ) - u ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact_mod_cast (sub_pos.mpr huv).ne'
  have hdd := hF.norm_divDiff_sub_divDiff_le (ε := ε) hτ hFd (x := u) (y := v) (x' := u)
    (y' := v + ε) huv.ne (by linarith) (by simpa using hε.le)
    (by rw [sub_add_cancel_left, abs_neg, abs_of_pos hε])
  have hΔ' : (F v - F u) / ((v : ℂ) - u) = (a (v + ε : ℝ) - a u) / (((v + ε : ℝ) : ℂ) - u) :=
    (div_eq_div_iff hne' hne).mpr hΔ
  have e : (a (v + ε : ℝ) - F (v + ε : ℝ)) - (a u - F u) =
      (((v + ε : ℝ) : ℂ) - u) * ((F v - F u) / ((v : ℂ) - u) -
        (F (v + ε : ℝ) - F u) / (((v + ε : ℝ) : ℂ) - u)) := by
    rw [mul_sub, hΔ', mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, ← hu]
    ring
  have hn : ‖((v + ε : ℝ) : ℂ) - u‖ = v + ε - u := by
    rw [← Complex.ofReal_sub, Complex.norm_of_nonneg hpos.le]
  rw [e, norm_mul, hn, mul_comm]
  exact mul_le_mul_of_nonneg_right hdd hpos.le

/-- **Claim 6.** If `ε` is small, moving the second point of each close pair by `ε` gives an
interpolating sequence. -/
protected theorem IsInterpolating.shiftSecond (hτ : 0 < τ) (h : IsInterpolating τ Λ) (hη : 0 < η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → IsInterpolating τ (shiftSecond Λ η ε) := by
  obtain ⟨K, hK, hi⟩ := h.exists_interpWith hτ.le
  set C : ℝ := 3 * τ * K + 4 * (1 + 3 * K) / η
  have h3 : 0 ≤ 3 * τ * K := by positivity
  have h4 : 0 ≤ 4 * (1 + 3 * K) / η := by positivity
  have hC0 : 0 ≤ C := add_nonneg h3 h4
  refine ⟨min (η / 2) (1 / (C + 1)), lt_min (by positivity) (by positivity), fun ε hε hlt ↦ ?_⟩
  have hεη : 2 * ε ≤ η := by linarith [hlt.le.trans (min_le_left _ _)]
  have hq : ε * C < 1 := by
    have h1 : ε * (C + 1) < 1 := (lt_div_iff₀ (by positivity)).mp (hlt.trans_le (min_le_right _ _))
    nlinarith
  refine (interpWith_of_approx (q := ε * C) (K := 3 * K) hτ.le (by positivity)
    (mul_nonneg hε.le hC0) hq fun a M hM ha ↦ ?_).isInterpolating
  rw [shiftSecond_eq_image ε] at ha ⊢
  obtain ⟨c, hclip, hcφ, hpartner⟩ := exists_shiftData hε hεη h2 hM ha
  obtain ⟨F, hF, hFc, hFd⟩ := hi c (3 * M) (by positivity) hclip
  have hFd' : ∀ x : ℝ, ‖deriv F x‖ ≤ 3 * K * M := fun x ↦ (hFd x).trans_eq (by ring)
  refine ⟨F, hF, fun x ↦ (hFd x).trans_eq (by ring), ?_⟩
  set φ : ℝ → ℝ := shiftMap Λ η ε
  have hφd : ∀ u, |φ u - u| ≤ ε := abs_shiftMap_sub_le hε.le
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  wlog huv : u < v generalizing u v
  · rcases (not_lt.mp huv).eq_or_lt with he | he
    · simp [he]
    · rw [norm_sub_rev, abs_sub_comm]
      exact this v hv u hu he
  rw [norm_sub_rev, abs_sub_comm (φ u)]
  by_cases hd : v - η < u
  · obtain ⟨e1, hΔ⟩ := hpartner u hu v hv hd huv
    have eu : φ u = u := shiftMap_of_notMem (partner_not_second h2 hu hv hd huv)
    have ev : φ v = v + ε := shiftMap_of_mem ⟨hv, u, hu, hd, huv⟩
    have hpos : 0 < v + ε - u := by linarith
    rw [eu, ev, abs_of_pos hpos]
    refine (norm_error_le_of_close hτ.le hε hF hFd' huv (by rw [hFc u hu, e1])
      (by rw [hFc u hu, hFc v hv]; exact hΔ)).trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    have e5 : τ * ε * (3 * K * M) = ε * (3 * τ * K) * M := by ring
    rw [e5]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h4) hε.le) hM
  · have : η ≤ v - u := by linarith [not_lt.mp hd]
    have hone : ∀ w ∈ Λ, ‖a (φ w) - F (φ w : ℝ)‖ ≤ ε * M * (1 + 3 * K) := by
      intro w hw
      have e : a (φ w) - F (φ w : ℝ) = -(c w - a (φ w)) + (F w - F (φ w : ℝ)) := by
        rw [hFc w hw]
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have h5 : ‖F w - F (φ w : ℝ)‖ ≤ 3 * K * M * ε := by
        refine (hF.norm_sub_le hFd' w (φ w)).trans ?_
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hφd w) (by positivity)
      linarith [hcφ w hw]
    have hsep : η / 2 ≤ |φ v - φ u| := by
      refine le_trans ?_ (le_abs_self _)
      have a1 := abs_le.mp (hφd u)
      have a2 : v ≤ φ v := le_shiftMap hε.le v
      linarith [a1.2]
    refine (norm_sub_le _ _).trans ((add_le_add (hone v hv) (hone u hu)).trans ?_)
    have e : ε * M * (1 + 3 * K) + ε * M * (1 + 3 * K)
        = ε * (4 * (1 + 3 * K) / η) * M * (η / 2) := by
      field_simp
      ring
    rw [e]
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h3) hε.le) hM) hsep (by positivity) ?_
    exact mul_nonneg (mul_nonneg hε.le hC0) hM

/-- **Claim 10.** A subset of an interpolating sequence is interpolating, and the constant does not
increase. -/
theorem IsInterpolating.mono (hτ : 0 < τ) (h : IsInterpolating τ Γ) (hs : Λ ⊆ Γ) :
    IsInterpolating τ Λ ∧ interpConst τ Λ ≤ interpConst τ Γ := by
  obtain ⟨ε, hε, h2⟩ := h.exists_encard_le_two hτ
  have hcl : IsClosed Λ := by
    refine isClosed_of_closure_subset fun z hz ↦ ?_
    have hfin : (Λ ∩ Ioo (z - ε / 2) (z - ε / 2 + ε)).Finite :=
      finite_of_encard_le_coe (k := 2) ((encard_le_encard (inter_subset_inter_left _ hs)).trans
        (h2 _))
    have hz' : z ∈ closure (Λ ∩ Ioo (z - ε / 2) (z - ε / 2 + ε)) := by
      rw [inter_comm]
      exact isOpen_Ioo.inter_closure ⟨⟨by linarith, by linarith⟩, hz⟩
    rw [hfin.isClosed.closure_eq] at hz'
    exact hz'.1
  have htop : interpConst τ Γ ≠ ∞ := (isInterpolating_iff_interpConst_ne_top hτ.le).mp h
  set K : ℝ := (interpConst τ Γ).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hΓ : InterpWith τ Γ K :=
    (interpConst_le_ofReal_iff hτ.le hK).mp (ENNReal.ofReal_toReal htop).symm.le
  have hΛ : InterpWith τ Λ K := by
    intro a M hM ha
    obtain ⟨b, hba, hb⟩ := exists_lipschitz_extension hM hcl ha
    obtain ⟨F, hF, hFb, hFd⟩ := hΓ b M hM fun x _ y _ ↦ hb x y
    exact ⟨F, hF, fun x hx ↦ (hFb x (hs hx)).trans (hba x hx), hFd⟩
  exact ⟨hΛ.isInterpolating,
    ((interpConst_le_ofReal_iff hτ.le hK).mpr hΛ).trans (ENNReal.ofReal_toReal htop).le⟩

end BandLip
