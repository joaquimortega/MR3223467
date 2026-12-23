/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Sampling
public import BandlimitedLipschitz.Interpolation
public import AnalysisToolkit.Sequences.Carleson

/-!
# Necessity of the density condition for interpolation (Section 3)

Claims 7–9 and the necessity part of Theorem 1. See `blueprint/M07_InterpolationNecessity.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ K δ : ℝ} {Λ : Set ℝ}

/-- `Λ` is separated with constant `δ`. -/
def SepWith (Λ : Set ℝ) (δ : ℝ) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ |x - y|

/-- The limit of a family of sets along an ultrafilter: the limits of the points. -/
def ultraLimit {ι : Type*} (𝒰 : Ultrafilter ι) (L : ι → Set ℝ) : Set ℝ :=
  {x | ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ι), ∃ y ∈ L i, |y - x| < ε}

protected theorem SepWith.ultraLimit {ι : Type*} {𝒰 : Ultrafilter ι} {L : ι → Set ℝ}
    (h : ∀ i, SepWith (L i) δ) : SepWith (ultraLimit 𝒰 L) δ := by
  intro x hx y hy hne
  have : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set e : ℝ := min (ε / 2) (|x - y| / 3)
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  have h1 : e ≤ ε / 2 := min_le_left _ _
  have h2 : e ≤ |x - y| / 3 := min_le_right _ _
  obtain ⟨i, ⟨u, hu, hux⟩, v, hv, hvy⟩ := ((hx e he0).and (hy e he0)).exists
  rw [abs_lt] at hux hvy
  have huv : u ≠ v := by
    rintro rfl
    have : |x - y| ≤ 2 * e := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have h3 : |u - v| ≤ |x - y| + 2 * e := by
    have := abs_le.mp (le_refl |x - y|)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [h i u hu v hv huv]

/-- Multiplying back the quotient by a zero. -/
private theorem sub_mul_dslope {H : ℂ → ℂ} {t : ℂ} (ht : H t = 0) (z : ℂ) :
    (z - t) * dslope H t z = H z := by
  have := sub_smul_dslope H t z
  rwa [ht, sub_zero, smul_eq_mul] at this

/-- The other zeros of `H` are zeros of the quotient. -/
private theorem dslope_eq_zero_of_eq_zero {H : ℂ → ℂ} {t z : ℂ} (ht : H t = 0) (hz : H z = 0)
    (hzt : z ≠ t) : dslope H t z = 0 := by
  rw [dslope_of_ne _ hzt, slope_def_field, ht, hz, sub_zero, zero_div]

/-- The bound of the derivative by the seminorm. -/
private theorem norm_deriv_le_toReal_lipNorm {H : ℂ → ℂ} (hH : MemLip τ H) (x : ℝ) :
    ‖deriv H x‖ ≤ (lipNorm H).toReal :=
  (lipNorm_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal hH.lipNorm_ne_top).symm.le x

/-- **Claim 8**, for limits of sequences along an ultrafilter and for a family of sequences: the
form that the proof of Claim 9 needs. -/
protected theorem InterpWith.ultraLimit {ι : Type*} {𝒰 : Ultrafilter ι} {L : ι → Set ℝ} (hτ : 0 ≤ τ)
    (hδ : 0 < δ) (hs : ∀ i, SepWith (L i) δ) (h : ∀ i, InterpWith τ (L i) K) :
    InterpWith τ (ultraLimit 𝒰 L) K := by
  intro a M hM ha
  have hne : Nonempty ι := 𝒰.neBot.nonempty_of_mem univ_mem |>.to_type
  have hK : 0 ≤ K := (h (Classical.arbitrary ι)).nonneg
  have hcl : IsClosed (BandLip.ultraLimit 𝒰 L) := by
    have hsep : IsSeparated (BandLip.ultraLimit 𝒰 L) := ⟨δ, hδ, SepWith.ultraLimit hs⟩
    refine isClosed_of_closure_subset fun z hz ↦ ?_
    have hz' : z ∈ closure (BandLip.ultraLimit 𝒰 L ∩ Icc (z - 1) (z + 1)) := by
      rw [inter_comm]
      refine closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self)
        (isOpen_Ioo.inter_closure (t := BandLip.ultraLimit 𝒰 L) ⟨?_, hz⟩)
      exact ⟨sub_one_lt z, lt_add_one z⟩
    rw [(hsep.finite_inter_Icc _ _).isClosed.closure_eq] at hz'
    exact hz'.1
  rcases (BandLip.ultraLimit 𝒰 L).eq_empty_or_nonempty with he | ⟨γ₀, hγ₀⟩
  · exact ⟨fun _ ↦ 0, memLip_const hτ 0, by simp [he], fun x ↦ by simpa using mul_nonneg hK hM⟩
  obtain ⟨b, hba, hb⟩ := exists_lipschitz_extension hM hcl ha
  have hch : ∀ i, ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x : ℝ, ‖deriv F x‖ ≤ K * M) ∧
      ‖F 0‖ ≤ ‖b γ₀‖ + M + K * M * (|γ₀| + 1) ∧
      ((∃ y ∈ L i, |y - γ₀| < 1) → ∀ x ∈ L i, F x = b x) := by
    intro i
    by_cases hi : ∃ y ∈ L i, |y - γ₀| < 1
    · obtain ⟨F, hF, hFb, hFd⟩ := h i b M hM fun x _ y _ ↦ hb x y
      refine ⟨F, hF, hFd, ?_, fun _ ↦ hFb⟩
      obtain ⟨y, hy, hyγ⟩ := hi
      have h1 := hF.norm_sub_le hFd 0 y
      rw [Complex.ofReal_zero, hFb y hy, zero_sub, abs_neg] at h1
      have h2 : ‖b y‖ ≤ ‖b γ₀‖ + M := by
        refine (norm_le_norm_add_norm_sub' (b y) (b γ₀)).trans (add_le_add le_rfl ?_)
        exact (hb y γ₀).trans (mul_le_of_le_one_right hM hyγ.le)
      have h3 : |y| ≤ |γ₀| + 1 := by linarith [abs_sub_abs_le_abs_sub y γ₀]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hK hM)
      linarith [norm_le_norm_add_norm_sub' (F 0) (b y)]
    · refine ⟨fun _ ↦ 0, memLip_const hτ 0, fun x ↦ by simpa using mul_nonneg hK hM, ?_,
        fun h ↦ absurd h hi⟩
      rw [norm_zero]
      positivity
  choose F hF hFd hF0 hFb using hch
  obtain ⟨G, hG, hGd, hlim, -⟩ := MemLip.exists_tendstoLocallyUniformly 𝒰 hτ hF hFd hF0
  refine ⟨G, hG, fun γ hγ ↦ ?_, hGd⟩
  rw [← hba γ hγ]
  have hl := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (γ : ℂ))
  have key : ∀ ε : ℝ, 0 < ε → ‖G γ - b γ‖ ≤ (K * M + M) * ε := by
    intro ε hε
    refine le_of_tendsto (hl.sub_const (b γ)).norm ?_
    filter_upwards [hγ ε hε, hγ₀ 1 one_pos] with i ⟨y, hy, hyγ⟩ hi
    have h1 := (hF i).norm_sub_le (hFd i) γ y
    rw [hFb i hi y hy, abs_sub_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left hyγ.le (mul_nonneg hK hM)
    have h3 := (hb y γ).trans (mul_le_mul_of_nonneg_left hyγ.le hM)
    linarith [norm_sub_le_norm_sub_add_norm_sub (F i γ) (b y) (b γ)]
  have h0 : Tendsto (fun ε : ℝ ↦ (K * M + M) * ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (mul_zero _))
  have := ge_of_tendsto h0 (eventually_mem_nhdsWithin.mono fun ε hε ↦ key ε hε)
  rwa [norm_le_zero_iff, sub_eq_zero] at this

private theorem sepWith_translate (h : SepWith Λ δ) (t : ℝ) :
    SepWith ((fun x ↦ x + t) '' Λ) δ := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  rw [add_sub_add_right_eq_sub]
  exact h x hx y hy fun he ↦ hne (by rw [he])

/-- A translate of a function of `B¹_τ`. -/
private theorem memLip_translate {F : ℂ → ℂ} (hF : MemLip τ F) (t : ℝ) :
    MemLip τ (fun z ↦ F (z + t)) ∧ ∀ z, deriv (fun z ↦ F (z + t)) z = deriv F (z + t) := by
  refine ⟨?_, fun z ↦ deriv_comp_add_const _ _ _⟩
  simpa using hF.comp_affine one_pos t

private theorem interpWith_translate (h : InterpWith τ Λ K) (t : ℝ) :
    InterpWith τ ((fun x ↦ x + t) '' Λ) K := by
  intro a M hM ha
  obtain ⟨F, hF, hFa, hFd⟩ := h (fun x ↦ a (x + t)) M hM fun x hx y hy ↦ by
    simpa only [add_sub_add_right_eq_sub] using
      ha _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  obtain ⟨hG, hGd⟩ := memLip_translate hF (-t)
  refine ⟨_, hG, ?_, fun x ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have e : ((x + t : ℝ) : ℂ) + (-t : ℝ) = x := by
      push_cast
      ring
    simp only [e]
    exact hFa x hx
  · rw [hGd, ← Complex.ofReal_add]
    exact hFd _

/-- **Claim 8.** A weak limit of translates of a separated interpolating sequence is interpolating,
with `K₀(Γ) ≤ K₀(Λ)`. -/
theorem IsInterpolating.of_mem_weakLimits (hτ : 0 < τ) (h : IsInterpolating τ Λ)
    (hΛ : IsSeparated Λ) {Γ : Set ℝ} (hΓ : Γ ∈ weakLimits Λ) :
    IsInterpolating τ Γ ∧ interpConst τ Γ ≤ interpConst τ Λ := by
  obtain ⟨x, hx⟩ := hΓ
  obtain ⟨δ, hδ, hs⟩ := hΛ
  have htop : interpConst τ Λ ≠ ∞ := (isInterpolating_iff_interpConst_ne_top hτ.le).mp h
  set K : ℝ := (interpConst τ Λ).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hΛ : InterpWith τ Λ K :=
    (interpConst_le_ofReal_iff hτ.le hK).mp (ENNReal.ofReal_toReal htop).symm.le
  set L : ℕ → Set ℝ := fun k ↦ (fun t ↦ t + x k) '' Λ
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hU : InterpWith τ (BandLip.ultraLimit 𝒰 L) K :=
    InterpWith.ultraLimit hτ.le hδ (fun k ↦ sepWith_translate hs (x k))
      fun k ↦ interpWith_translate hΛ (x k)
  have hsub : Γ ⊆ BandLip.ultraLimit 𝒰 L := by
    intro γ hγ ε hε
    set N : ℝ := |γ| + 1
    have hN0 : 0 < N := by positivity
    have hγN : γ ∈ Icc (-N) N := by
      have := abs_le.mp (le_refl |γ|)
      exact ⟨by linarith, by linarith⟩
    set e : ℝ := min (ε / 2) (1 / 2)
    have he0 : 0 < e := lt_min (by positivity) (by positivity)
    have h1 : e ≤ ε / 2 := min_le_left _ _
    have h2 : e ≤ 1 / 2 := min_le_right _ _
    refine h𝒰 ((hx N hN0 e he0).mono fun k hk ↦ ?_)
    obtain ⟨y, hy, hyγ⟩ := hk.2 γ (Or.inl ⟨hγ, hγN⟩)
    rw [abs_sub_comm] at hyγ
    rcases hy with hy | hy
    · exact ⟨y, hy.1, by linarith⟩
    · exfalso
      have h3 := abs_sub_abs_le_abs_sub y γ
      have h4 : |y| = N := by
        rcases hy with rfl | rfl
        · rw [abs_neg, abs_of_pos hN0]
        · exact abs_of_pos hN0
      linarith
  have hm := hU.isInterpolating.mono hτ hsub
  exact ⟨hm.1, hm.2.trans (((interpConst_le_ofReal_iff hτ.le hK).mpr hU).trans
    (ENNReal.ofReal_toReal htop).le)⟩

/-- First part of the proof of Claim 9: `ρ_Λ(ξ) > 0` for `ξ ∉ Λ`. -/
theorem IsInterpolating.exists_ne_zero (hτ : 0 < τ) (h : IsInterpolating τ Λ)
    (hΛ : IsSeparated Λ) {ξ : ℝ} (hξ : ξ ∉ Λ) :
    ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = 0) ∧ F ξ ≠ 0 := by
  -- first a function that vanishes on `Λ` and is not identically zero
  have h1 : ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = 0) ∧ F ≠ 0 := by
    by_contra hc
    push Not at hc
    have hne : Λ.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro he
      exact one_ne_zero (congrFun (hc (fun _ ↦ 1) (memLip_const hτ.le 1) (by simp [he])) 0)
    obtain ⟨K, hK, hi⟩ := h.exists_interpWith hτ.le
    have hsamp : SampWith τ Λ K := by
      intro F hF M hM hl x
      obtain ⟨G, hG, hGa, hGd⟩ := hi _ M hM hl
      have hsub : MemLip τ (fun z ↦ F z + (-1) * G z) := hF.add (hG.const_mul _)
      have h0 := hc _ hsub fun x hx ↦ by simp [hGa x hx]
      have e : F = G := by
        funext z
        have := congrFun h0 z
        simp only [Pi.zero_apply] at this
        linear_combination this
      rw [e]
      exact hGd x
    have hD := (isSampling_iff_exists_sampWith.mpr ⟨K, hK, hsamp⟩).lt_lowerDensity_of_isSeparated
      hτ hΛ
    obtain ⟨l₁, hl₁⟩ := hne
    set Λ' : Set ℝ := Λ \ {l₁} with hΛ'
    have hD' : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' := by
      rwa [hΛ', lowerDensity_diff_finite (finite_singleton _)]
    obtain ⟨δ, hδ, hs⟩ := hΛ
    have h2 : ∀ x : ℝ, (Λ' ∩ Ioo x (x + δ)).encard ≤ 2 := by
      intro x
      refine le_trans (encard_le_one_iff.mpr fun a b ha hb ↦ ?_) one_le_two
      by_contra hab
      have h3 := hs a ha.1.1 b hb.1.1 hab
      have h4 : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [ha.2.2, hb.2.1]⟩
      linarith
    obtain ⟨K', -, hs'⟩ := isSampling_iff_exists_sampWith.mp
      (isSampling_of_lt_lowerDensity hτ hδ h2 hD')
    set a : ℝ → ℂ := fun x ↦ if x = l₁ then 1 else 0
    have hal : LipOn Λ a (1 / δ) := by
      intro x hx y hy
      by_cases hxy : x = y
      · simp [hxy]
      have h3 : 1 ≤ 1 / δ * |x - y| := by
        rw [one_div_mul_eq_div, one_le_div hδ]
        exact hs x hx y hy hxy
      refine le_trans ?_ h3
      simp only [a]
      split_ifs <;> simp
    obtain ⟨F, hF, hFa, -⟩ := hi a _ (by positivity) hal
    have hF0 : ∀ x ∈ Λ', F x = 0 := fun x hx ↦ by
      rw [hFa x hx.1]
      exact ite_eq_right hx.2
    have hFd : ∀ x : ℝ, ‖deriv F x‖ ≤ 0 := by
      intro x
      have := hs' F hF 0 le_rfl (fun u hu v hv ↦ by simp [hF0 u hu, hF0 v hv]) x
      simpa using this
    have hderiv : ∀ z, deriv F z = 0 := fun z ↦ by
      simpa using hF.norm_deriv_le hFd z
    obtain ⟨y, hy⟩ : Λ'.Nonempty := by
      obtain ⟨G, -, hG⟩ := exists_nonempty_inter_Ioo_of_lowerDensity_pos
        (lt_of_le_of_lt bot_le hD')
      exact (hG 0).mono inter_subset_left
    have h5 : F y = F l₁ := is_const_of_deriv_eq_zero hF.1 hderiv _ _
    rw [hF0 y hy, hFa l₁ hl₁] at h5
    simp [a] at h5
  -- then divide by the zero at `ξ`
  obtain ⟨F, hF, hFΛ, hF0⟩ := h1
  have key : ∀ (n : ℕ) (F g : ℂ → ℂ), MemLip τ F → (∀ x ∈ Λ, F x = 0) → AnalyticAt ℂ g ξ →
      g ξ ≠ 0 → (∀ᶠ z in 𝓝 (ξ : ℂ), F z = (z - ξ) ^ n • g z) →
      ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = 0) ∧ F ξ ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro F g hF hFΛ _ hg0 he
      refine ⟨F, hF, hFΛ, ?_⟩
      rw [he.self_of_nhds, pow_zero, one_smul]
      exact hg0
    | succ n ih =>
      intro F g hF hFΛ hg hg0 he
      have hFξ : F ξ = 0 := by
        rw [he.self_of_nhds, sub_self, zero_pow n.succ_ne_zero, zero_smul]
      have hFb : ∀ x : ℝ, ‖deriv F x‖ ≤ (lipNorm F).toReal :=
        (lipNorm_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (ENNReal.ofReal_toReal hF.lipNorm_ne_top).symm.le
      have hB := (hF.dslope_memBernstein hτ.le hFb hFξ).1
      refine ih (dslope F ξ) g (hB.memLip hτ.le) (fun x hx ↦ ?_) hg hg0 ?_
      · have hne : (x : ℂ) ≠ ξ := by
          exact_mod_cast fun he : x = ξ ↦ hξ (he ▸ hx)
        rw [dslope_of_ne _ hne, slope_def_field, hFΛ x hx, hFξ, sub_self, zero_div]
      · have hc1 : ContinuousAt (dslope F ξ) ξ := hB.1.continuous.continuousAt
        have hc2 : ContinuousAt (fun z : ℂ ↦ (z - ξ) ^ n • g z) ξ :=
          ((continuousAt_id.sub continuousAt_const).pow n).smul hg.continuousAt
        refine (hc1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc2).mp ?_
        filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzne
        have hzξ : z - ξ ≠ 0 := sub_ne_zero.mpr hzne
        rw [dslope_of_ne _ hzne, slope_def_field, hz, hFξ, sub_zero, pow_succ']
        simp only [smul_eq_mul]
        field_simp
  have han : AnalyticAt ℂ F ξ := hF.1.analyticAt _
  have htop : analyticOrderAt F ξ ≠ ⊤ := by
    intro htop
    refine hF0 (funext fun z ↦ ?_)
    have hA : AnalyticOnNhd ℂ F univ := fun z _ ↦ hF.1.analyticAt z
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ (ξ : ℂ))
      (analyticOrderAt_eq_top.mp htop) (mem_univ z)
  obtain ⟨g, hg, hg0, he⟩ := han.analyticOrderAt_ne_top.mp htop
  exact key _ F g hF hFΛ hg hg0 he

/-- An interpolating sequence and one more point are an interpolating sequence. -/
protected theorem IsInterpolating.insert (hτ : 0 < τ) (h : IsInterpolating τ Λ) (hΛ : IsSeparated Λ)
    (ξ : ℝ) : IsInterpolating τ (insert ξ Λ) := by
  by_cases hξ : ξ ∈ Λ
  · rwa [insert_eq_of_mem hξ]
  obtain ⟨F, hF, hFΛ, hFξ⟩ := h.exists_ne_zero hτ hΛ hξ
  intro a ha
  obtain ⟨G, hG, hGa⟩ := h a (ne_top_of_le_ne_top ha (divDiffNorm_mono (subset_insert _ _)))
  refine ⟨fun z ↦ G z + (a ξ - G ξ) / F ξ * F z, hG.add (hF.const_mul _), fun x hx ↦ ?_⟩
  rcases hx with rfl | hx
  · simp only
    rw [div_mul_cancel₀ _ hFξ]
    ring
  · simp only [hFΛ x hx, mul_zero, add_zero]
    exact hGa x hx

/-- The auxiliary function of the proof of Claim 9: it vanishes on the limit sequence `Γ`, not at
the origin, and it decays like `1 / x²`. -/
private theorem exists_decaying_function (hτ : 0 < τ) {Γ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hΓsep : IsSeparated Γ) (hΓi : InterpWith τ Γ K) (hΓd : ∀ x ∈ Γ, d ≤ |x|) :
    ∃ G : ℂ → ℂ, MemBernstein τ G ∧ G 0 ≠ 0 ∧ (∀ x ∈ Γ, G x = 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖G x‖ * (1 + x ^ 2) ≤ C := by
  -- three points outside `Γ`
  have hinf : (Ioo (1 : ℝ) 2 \ Γ).Infinite := by
    have h' : (Ioo (1 : ℝ) 2 \ (Γ ∩ Icc 1 2)).Infinite :=
      (Ioo_infinite one_lt_two).sdiff (hΓsep.finite_inter_Icc 1 2)
    refine h'.mono ?_
    rintro x ⟨hx, hx'⟩
    exact ⟨hx, fun h ↦ hx' ⟨h, Ioo_subset_Icc_self hx⟩⟩
  obtain ⟨t₁, ht₁⟩ := hinf.nonempty
  obtain ⟨t₂, ht₂, h21⟩ := hinf.exists_notMem_finset {t₁}
  obtain ⟨t₃, ht₃, h3⟩ := hinf.exists_notMem_finset {t₁, t₂}
  rw [Finset.mem_singleton] at h21
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
  have hi1 := hΓi.isInterpolating.insert hτ hΓsep t₁
  have hi2 := hi1.insert hτ (hΓsep.insert t₁) t₂
  have hi3 := hi2.insert hτ ((hΓsep.insert t₁).insert t₂) t₃
  have h0 : (0 : ℝ) ∉ insert t₃ (insert t₂ (insert t₁ Γ)) := by
    rintro (h | h | h | h)
    · linarith [ht₃.1.1]
    · linarith [ht₂.1.1]
    · linarith [ht₁.1.1]
    · have := hΓd 0 h
      rw [abs_zero] at this
      linarith
  obtain ⟨F, hF, hFΓ, hF0⟩ := hi3.exists_ne_zero hτ
    (((hΓsep.insert t₁).insert t₂).insert t₃) h0
  -- divide by the three zeros
  have hFt₁ : F t₁ = 0 := hFΓ t₁ (by simp)
  have hFt₂ : F t₂ = 0 := hFΓ t₂ (by simp)
  have hFt₃ : F t₃ = 0 := hFΓ t₃ (by simp)
  obtain ⟨hB1, hb1⟩ := hF.dslope_memBernstein hτ.le (norm_deriv_le_toReal_lipNorm hF) hFt₁
  set F₁ : ℂ → ℂ := dslope F t₁
  set M : ℝ := (lipNorm F).toReal
  have hne : ∀ {x y : ℝ}, x ≠ y → (x : ℂ) ≠ y := fun h ↦ by exact_mod_cast h
  have h12 : (t₂ : ℂ) ≠ t₁ := hne h21
  have h13 : (t₃ : ℂ) ≠ t₁ := hne h3.1
  have h23 : (t₃ : ℂ) ≠ t₂ := hne h3.2
  have hF₁t₂ : F₁ t₂ = 0 := dslope_eq_zero_of_eq_zero hFt₁ hFt₂ h12
  have hF₁t₃ : F₁ t₃ = 0 := dslope_eq_zero_of_eq_zero hFt₁ hFt₃ h13
  have hL1 := hB1.memLip hτ.le
  obtain ⟨hB2, -⟩ := hL1.dslope_memBernstein hτ.le (norm_deriv_le_toReal_lipNorm hL1) hF₁t₂
  set F₂ : ℂ → ℂ := dslope F₁ t₂ with hF₂
  have hF₂t₃ : F₂ t₃ = 0 := dslope_eq_zero_of_eq_zero hF₁t₂ hF₁t₃ h23
  have hL2 := hB2.memLip hτ.le
  obtain ⟨hB3, -⟩ := hL2.dslope_memBernstein hτ.le (norm_deriv_le_toReal_lipNorm hL2) hF₂t₃
  set G : ℂ → ℂ := dslope F₂ t₃ with hG
  have hGF : ∀ z : ℂ, (z - t₁) * ((z - t₂) * ((z - t₃) * G z)) = F z := by
    intro z
    rw [hG, sub_mul_dslope hF₂t₃, hF₂, sub_mul_dslope hF₁t₂]
    exact sub_mul_dslope hFt₁ z
  have hG0 : G 0 ≠ 0 := by
    intro h
    refine hF0 ?_
    rw [Complex.ofReal_zero, ← hGF 0, h, mul_zero, mul_zero, mul_zero]
  have hGΓ : ∀ x ∈ Γ, G x = 0 := by
    intro x hx
    have hxt : ∀ t : ℝ, t ∉ Γ → (x : ℂ) - t ≠ 0 := fun t ht ↦
      sub_ne_zero.mpr (hne fun h ↦ ht (h ▸ hx))
    have h := hGF x
    rw [hFΓ x (Or.inr (Or.inr (Or.inr hx)))] at h
    simpa [hxt t₁ ht₁.2, hxt t₂ ht₂.2, hxt t₃ ht₃.2] using h
  have hB := hB3
  obtain ⟨-, -, C₀, hC₀⟩ := hB3
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set C : ℝ := 17 * C₀ + 8 * M
  refine ⟨G, hB, hG0, hGΓ, C, by positivity, fun x ↦ ?_⟩
  rcases le_or_gt (|x|) 4 with hx | hx
  · have h1 : x ^ 2 ≤ 16 := by nlinarith [abs_nonneg x, sq_abs x]
    have := mul_le_mul (hC₀ x) (show 1 + x ^ 2 ≤ 17 by linarith) (by positivity) hC₀0
    simp only [C]
    linarith
  · have hfar : ∀ t ∈ Ioo (1 : ℝ) 2, |x| / 2 ≤ ‖(x : ℂ) - t‖ := by
      intro t ht
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub x t
      rw [abs_of_pos (by linarith [ht.1] : 0 < t)] at this
      linarith [ht.2]
    have h1 : (x - t₂ : ℂ) * ((x - t₃) * G x) = F₁ x := by
      rw [hG, sub_mul_dslope hF₂t₃, hF₂, sub_mul_dslope hF₁t₂]
    have h2 : |x| / 2 * (|x| / 2 * ‖G x‖) ≤ M := by
      refine le_trans ?_ (hb1 x)
      rw [← h1, norm_mul, norm_mul]
      exact mul_le_mul (hfar t₂ ht₂.1) (mul_le_mul_of_nonneg_right (hfar t₃ ht₃.1)
        (norm_nonneg _)) (by positivity) (norm_nonneg _)
    have h3 : 1 ≤ x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
    have h4 : ‖G x‖ * x ^ 2 ≤ 4 * M := by
      rw [← sq_abs]
      linear_combination 4 * h2
    have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (G x))
    simp only [C]
    linarith

/-- A function that is small on `L` can be matched on `L` by a small interpolating function. -/
private theorem exists_small_solution (hτ : 0 < τ) (hδ : 0 < δ) {L : Set ℝ} (hs : SepWith L δ)
    (hi : InterpWith τ L K) {G : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ y ∈ L, ‖G y‖ * (1 + |y|) ≤ ε) :
    ∃ H : ℂ → ℂ, MemLip τ H ∧ (∀ x ∈ L, H x = G x) ∧
      (∀ x : ℝ, ‖deriv H x‖ ≤ 2 * K * ε / δ) ∧ ‖H 0‖ ≤ ε * (1 + 2 * K / δ) := by
  have hK : 0 ≤ K := hi.nonneg
  rcases (L).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · refine ⟨fun _ ↦ 0, memLip_const hτ.le 0, by simp [he], fun x ↦ ?_, ?_⟩
    · rw [deriv_const, norm_zero]
      positivity
    · rw [norm_zero]
      positivity
  have hfin : (L ∩ Icc (-|z|) |z|).Finite :=
    IsSeparated.finite_inter_Icc ⟨δ, hδ, hs⟩ _ _
  obtain ⟨y, hy, hmin⟩ := hfin.exists_minimalFor (fun t : ℝ ↦ |t|) _
    ⟨z, hz, abs_le.mp le_rfl⟩
  have hmin' : ∀ x ∈ L, |y| ≤ |x| := by
    intro x hx
    rcases le_total (|x|) (|z|) with h | h
    · rcases le_total (|y|) (|x|) with h' | h'
      · exact h'
      · exact hmin ⟨hx, abs_le.mp h⟩ h'
    · exact (abs_le.mpr hy.2).trans h
  set N : ℝ := 2 * ε / ((1 + |y|) * δ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hGx : ∀ x ∈ L, ‖G x‖ ≤ ε / (1 + |y|) := by
    intro x hx
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (hsmall x hx)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmin' x hx)) (norm_nonneg _)
  have hlip : LipOn (L) (fun x ↦ G x) N := by
    intro u hu v hv
    by_cases huv : u = v
    · simp [huv]
    refine (norm_sub_le _ _).trans ((add_le_add (hGx u hu) (hGx v hv)).trans ?_)
    have e : ε / (1 + |y|) + ε / (1 + |y|) = N * δ := by
      rw [hN]
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hs u hu v hv huv) hN0
  obtain ⟨H, hH, hHG, hHd⟩ := hi _ N hN0 hlip
  have hKN : K * N ≤ 2 * K * ε / δ := by
    have e : K * N = 2 * K * ε / δ / (1 + |y|) := by
      rw [hN]
      field_simp
    rw [e]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨H, hH, hHG, fun x ↦ (hHd x).trans hKN, ?_⟩
  have h1 := hH.norm_sub_le hHd 0 y
  rw [Complex.ofReal_zero, hHG y hy.1, zero_sub, abs_neg] at h1
  have h2 : ‖G y‖ ≤ ε := (hGx y hy.1).trans
    (div_le_self hε.le (le_add_of_nonneg_right (abs_nonneg _)))
  have h3 : K * N * |y| ≤ 2 * K * ε / δ := by
    have e : K * N * |y| = 2 * K * ε / δ * (|y| / (1 + |y|)) := by
      rw [hN]
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have e : ε * (1 + 2 * K / δ) = ε + 2 * K * ε / δ := by ring
  linarith [norm_le_norm_add_norm_sub' (H 0) (G y)]

/-- **Claim 9**, uniform in the sequence: the constant `κ` depends only on `τ`, on the separation
constant, on the interpolation constant and on the distance. The paper states it for one sequence
and uses it for the sequences `Λ ∪ {ξ}`. -/
theorem exists_forall_le_norm (hτ : 0 < τ) (hδ : 0 < δ) (K : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (Λ : Set ℝ) (ξ : ℝ), SepWith Λ δ → InterpWith τ Λ K →
      (∀ x ∈ Λ, d ≤ |ξ - x|) → ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = 0) ∧
        (∀ x : ℝ, ‖deriv F x‖ ≤ 1) ∧ κ ≤ ‖F ξ‖ := by
  by_contra hc
  push Not at hc
  have hch : ∀ n : ℕ, ∃ L : Set ℝ, SepWith L δ ∧ InterpWith τ L K ∧ (∀ x ∈ L, d ≤ |x|) ∧
      ∀ F : ℂ → ℂ, MemLip τ F → (∀ x ∈ L, F x = 0) → (∀ x : ℝ, ‖deriv F x‖ ≤ 1) →
        ‖F 0‖ < 1 / (n + 1) := by
    intro n
    obtain ⟨Λ, ξ, hs, hi, hd', hF⟩ := hc (1 / (n + 1)) (by positivity)
    refine ⟨_, sepWith_translate hs (-ξ), interpWith_translate hi (-ξ), ?_, fun F hF' h0 h1 ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      change d ≤ |x + -ξ|
      rw [← sub_eq_add_neg, abs_sub_comm]
      exact hd' x hx
    · obtain ⟨hG, hGd⟩ := memLip_translate hF' (-ξ)
      have e : ∀ x : ℝ, (x : ℂ) + (-ξ : ℝ) = ((x + -ξ : ℝ) : ℂ) := fun x ↦ by push_cast; ring
      have := hF _ hG (fun x hx ↦ by rw [e]; exact h0 _ (mem_image_of_mem _ hx))
        fun x ↦ by rw [hGd, e]; exact h1 _
      simpa [e] using this
  choose L hs hi hd' hsmall using hch
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  set Γ : Set ℝ := BandLip.ultraLimit 𝒰 L
  have hΓs : SepWith Γ δ := SepWith.ultraLimit hs
  have hΓi : InterpWith τ Γ K := InterpWith.ultraLimit hτ.le hδ hs hi
  have hΓd : ∀ x ∈ Γ, d ≤ |x| := by
    intro x hx
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, y, hy, hyx⟩ := (hx ε hε).exists
    linarith [hd' n y hy, abs_sub_abs_le_abs_sub y x]
  obtain ⟨G, hGB, hG0, hGΓ, C, hC0, hdecay⟩ :=
    exists_decaying_function hτ hd ⟨δ, hδ, hΓs⟩ hΓi hΓd
  have hGL := hGB.memLip hτ.le
  -- `G` is small on `L n`
  have hsm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (𝒰 : Filter ℕ), ∀ y ∈ L n, ‖G y‖ * (1 + |y|) ≤ ε := by
    intro ε hε
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    push Not at hcon
    set R : ℝ := 2 * C / ε + 1
    have hR1 : 1 ≤ R := le_add_of_nonneg_left (by positivity)
    have hch : ∀ n, ∃ y : ℝ, y ∈ Icc (-R) R ∧
        ((∃ z ∈ L n, ε < ‖G z‖ * (1 + |z|)) → y ∈ L n ∧ ε < ‖G y‖ * (1 + |y|)) := by
      intro n
      by_cases hn : ∃ z ∈ L n, ε < ‖G z‖ * (1 + |z|)
      · obtain ⟨z, hz, hzε⟩ := hn
        refine ⟨z, abs_le.mp ?_, fun _ ↦ ⟨hz, hzε⟩⟩
        by_contra hzR
        push Not at hzR
        have h1 : (1 + |z|) * |z| ≤ 2 * (1 + z ^ 2) := by
          rw [← sq_abs]
          nlinarith [sq_nonneg (|z| - 1)]
        have h2 : ε * |z| < ‖G z‖ * (1 + |z|) * |z| :=
          mul_lt_mul_of_pos_right hzε (by linarith)
        have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (G z))
        have h4 : 2 * C < ε * |z| := by
          have : 2 * C / ε < |z| := by linarith
          rwa [div_lt_iff₀' hε] at this
        linarith [hdecay z]
      · exact ⟨0, ⟨by linarith, by linarith⟩, fun h ↦ absurd h hn⟩
    choose y hyR hy using hch
    have hmem : ((𝒰.map y : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (-R) R) :=
      le_principal_iff.mpr (Ultrafilter.mem_map.mpr (univ_mem' hyR))
    obtain ⟨y₀, -, hy₀⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmem
    have htend : Tendsto y (𝒰 : Filter ℕ) (𝓝 y₀) := hy₀
    have hy₀Γ : y₀ ∈ Γ := by
      intro e he
      filter_upwards [hcon, Metric.tendsto_nhds.mp htend e he] with n hn hne
      exact ⟨y n, (hy n hn).1, hne⟩
    have hc : Continuous fun t : ℝ ↦ ‖G t‖ * (1 + |t|) :=
      (hGL.1.continuous.comp Complex.continuous_ofReal).norm.mul (by fun_prop)
    have h1 : ε ≤ ‖G y₀‖ * (1 + |y₀|) :=
      ge_of_tendsto ((hc.tendsto y₀).comp htend) (hcon.mono fun n hn ↦ (hy n hn).2.le)
    rw [hGΓ y₀ hy₀Γ, norm_zero, zero_mul] at h1
    linarith
  set MG : ℝ := (lipNorm G).toReal
  have : 0 ≤ MG := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := hΓi.nonneg
  set C' : ℝ := MG + 1
  have hC' : 0 < C' := by positivity
  have : 0 < ‖G 0‖ := norm_pos_iff.mpr hG0
  set ε : ℝ := min (δ / (2 * K + 1)) (‖G 0‖ / (2 * (1 + 2 * K / δ)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : 2 * K * ε / δ ≤ 1 := by
    have : ε * (2 * K + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    rw [div_le_one hδ]
    linarith
  have hε2 : ε * (1 + 2 * K / δ) ≤ ‖G 0‖ / 2 := by
    have h1 : ε * (2 * (1 + 2 * K / δ)) ≤ ‖G 0‖ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  have hn : ∀ᶠ n : ℕ in (𝒰 : Filter ℕ), 1 / ((n : ℝ) + 1) < ‖G 0‖ / 2 / C' :=
    h𝒰 (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity))
  obtain ⟨n, hnG, hnC⟩ := ((hsm ε hε).and hn).exists
  obtain ⟨H, hH, hHG, hHd, hH0⟩ :=
    exists_small_solution hτ hδ (hs n) (hi n) hε hnG
  set Φ : ℂ → ℂ := fun z ↦ (C' : ℂ)⁻¹ * (G z + (-1) * H z)
  have hΦm : MemLip τ Φ := (hGL.add (hH.const_mul _)).const_mul _
  have hC'n : ‖(C' : ℂ)⁻¹‖ = C'⁻¹ := by rw [norm_inv, Complex.norm_of_nonneg hC'.le]
  have hΦd : ∀ x : ℝ, ‖deriv Φ x‖ ≤ 1 := by
    intro x
    have e : deriv Φ x = (C' : ℂ)⁻¹ * (deriv G x + (-1) * deriv H x) :=
      (((hGL.1 x).hasDerivAt.add ((hH.1 x).hasDerivAt.const_mul _)).const_mul _).deriv
    rw [e, norm_mul, hC'n, inv_mul_le_one₀ hC', neg_one_mul, ← sub_eq_add_neg]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((hHd x).trans hε1))
    exact norm_deriv_le_toReal_lipNorm hGL x
  have := hsmall n Φ hΦm (fun x hx ↦ by simp [Φ, hHG x hx]) hΦd
  have h1 : ‖G 0‖ / 2 / C' ≤ ‖Φ 0‖ := by
    simp only [Φ]
    rw [norm_mul, hC'n, div_eq_inv_mul, neg_one_mul, ← sub_eq_add_neg]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hC'.le)
    linarith [norm_sub_norm_le (G 0) (H 0)]
  linarith

/-- **Claim 9** as in the paper, (7): `ρ_Λ(ξ) > κ` if `dist(ξ, Λ) > α'`. -/
theorem IsInterpolating.exists_lt_rho (hτ : 0 < τ) (h : IsInterpolating τ Λ) (hΛ : IsSeparated Λ)
    {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ ξ : ℝ, (∀ x ∈ Λ, d < |ξ - x|) → κ < rho τ Λ ξ := by
  obtain ⟨K, -, hi⟩ := h.exists_interpWith hτ.le
  obtain ⟨δ, hδ, hs⟩ := hΛ
  obtain ⟨κ, hκ, hk⟩ := exists_forall_le_norm hτ hδ K hd
  refine ⟨ENNReal.ofReal (κ / 2), ENNReal.ofReal_pos.mpr (by positivity), fun ξ hξ ↦ ?_⟩
  obtain ⟨F, hF, h0, h1, h2⟩ := hk Λ ξ hs hi fun x hx ↦ (hξ x hx).le
  have h3 : ENNReal.ofReal (κ / 2) < ‖F ξ‖ₑ := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  refine h3.trans_le (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le h0 (le_iSup_of_le ?_
    le_rfl))))
  simpa using (lipNorm_le_ofReal_iff zero_le_one).mpr h1

/-- **Claim 7**, uniform in the sequence: `K₀(Λ ∪ {ξ})` is bounded in terms of `τ`, the separation,
`K₀(Λ)` and the distance of `ξ` to `Λ`. -/
theorem exists_interpWith_insert (hτ : 0 < τ) (hδ : 0 < δ) (K : ℝ) {d D : ℝ} (hd : 0 < d) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (Λ : Set ℝ) (ξ : ℝ), SepWith Λ δ → InterpWith τ Λ K →
      (∀ x ∈ Λ, d ≤ |ξ - x|) → (∃ x ∈ Λ, |ξ - x| ≤ D) → InterpWith τ (insert ξ Λ) K' := by
  obtain ⟨κ, hκ, hk⟩ := exists_forall_le_norm hτ hδ K hd
  refine ⟨max 0 (K + (1 + K) * D / κ), le_max_left _ _, fun Λ ξ hs hi hd' hD a M hM ha ↦ ?_⟩
  obtain ⟨F, hF, h0, h1, h2⟩ := hk Λ ξ hs hi hd'
  have hK : 0 ≤ K := hi.nonneg
  obtain ⟨l, hl, hlD⟩ := hD
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hlD
  have hFξ : F ξ ≠ 0 := norm_pos_iff.mp (hκ.trans_le h2)
  obtain ⟨G, hG, hGa, hGd⟩ := hi a M hM fun x hx y hy ↦
    ha x (mem_insert_of_mem _ hx) y (mem_insert_of_mem _ hy)
  set c : ℂ := (a ξ - G ξ) / F ξ with hc
  have hcn : ‖c‖ ≤ (1 + K) * D * M / κ := by
    rw [hc, norm_div]
    refine div_le_div₀ (by positivity) ?_ hκ h2
    have h3 : ‖a ξ - a l‖ ≤ M * D :=
      (ha ξ (mem_insert _ _) l (mem_insert_of_mem _ hl)).trans
        (mul_le_mul_of_nonneg_left hlD hM)
    have h4 : ‖a l - G ξ‖ ≤ K * M * D := by
      rw [← hGa l hl]
      refine (hG.norm_sub_le hGd l ξ).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hM))
      rwa [abs_sub_comm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (a ξ) (a l) (G ξ)]
  refine ⟨fun z ↦ G z + c * F z, hG.add (hF.const_mul _), fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rcases hx with rfl | hx
    · simp only [c]
      rw [div_mul_cancel₀ _ hFξ]
      ring
    · simp only [h0 x hx, mul_zero, add_zero]
      exact hGa x hx
  · have e : deriv (fun z ↦ G z + c * F z) x = deriv G x + c * deriv F x :=
      ((hG.1 x).hasDerivAt.add ((hF.1 x).hasDerivAt.const_mul _)).deriv
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h5 : ‖c * deriv F x‖ ≤ (1 + K) * D * M / κ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h1 x)).trans hcn
    refine (add_le_add (hGd x) h5).trans ?_
    have e2 : K * M + (1 + K) * D * M / κ = (K + (1 + K) * D / κ) * M := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM

/-- The functions `f_λ` of (4) and (5). -/
theorem IsInterpolating.exists_dual_functions (hτ : 0 < τ) (h : IsInterpolating τ Λ)
    (hΛ : IsSeparated Λ) :
    ∃ C : ℝ, ∀ l ∈ Λ, ∃ f : ℂ → ℂ, MemBernstein τ f ∧ f l = 1 ∧ (∀ x ∈ Λ, x ≠ l → f x = 0) ∧
      ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x - l| ^ 2) := by
  obtain ⟨K, -, hi⟩ := h.exists_interpWith hτ.le
  obtain ⟨δ, hδ, hsδ⟩ := hΛ
  set α : ℝ := min δ 1
  have hα0 : 0 < α := lt_min hδ one_pos
  have hα1 : α ≤ 1 := min_le_right _ _
  have hs : SepWith Λ α := fun x hx y hy hxy ↦ (min_le_left _ _).trans (hsδ x hx y hy hxy)
  have hα8 : 0 < α / 8 := by positivity
  have hs8 : SepWith Λ (α / 8) := fun x hx y hy hxy ↦ by linarith [hs x hx y hy hxy]
  obtain ⟨K₁, -, h1⟩ := exists_interpWith_insert hτ hα8 K (D := α / 4) hα8
  obtain ⟨K₂, -, h2⟩ := exists_interpWith_insert hτ hα8 K₁ (D := α / 4) hα8
  obtain ⟨K₃, hK₃, h3⟩ := exists_interpWith_insert hτ hα8 K₂ (D := α / 4) hα8
  set M : ℝ := K₃ * (8 / α)
  have hM0 : 0 ≤ M := by positivity
  set c : ℝ := α ^ 3 / 256
  have hc0 : 0 < c := by positivity
  refine ⟨c * (2 * τ ^ 2 * M + 2 * M), fun l hl ↦ ?_⟩
  set ξm : ℝ := l - α / 8 with hξm
  set ξp : ℝ := l + α / 8 with hξp
  set ξ₁ : ℝ := l + α / 4 with hξ₁
  have hfar : ∀ x ∈ Λ, x ≠ l → α ≤ |x - l| := fun x hx hne ↦ hs x hx l hl hne
  -- the distances from the three new points
  have hdist : ∀ t : ℝ, |t - l| ≤ α / 4 → α / 8 ≤ |t - l| → ∀ x ∈ Λ, α / 8 ≤ |t - x| := by
    intro t ht ht' x hx
    by_cases hxl : x = l
    · rwa [hxl]
    have h4 := hfar x hx hxl
    have h5 := abs_sub_le x t l
    rw [abs_sub_comm x t] at h5
    linarith
  have em : |ξm - l| = α / 8 := by
    rw [hξm, sub_sub_cancel_left, abs_neg, abs_of_pos hα8]
  have ep : |ξp - l| = α / 8 := by rw [hξp, add_sub_cancel_left, abs_of_pos hα8]
  have e1 : |ξ₁ - l| = α / 4 := by
    rw [hξ₁, add_sub_cancel_left, abs_of_pos (by positivity)]
  have hm : ∀ x ∈ Λ, α / 8 ≤ |ξm - x| := hdist _ (by linarith) em.ge
  set Λ₁ : Set ℝ := insert ξm Λ
  have hp : ∀ x ∈ Λ₁, α / 8 ≤ |ξp - x| := by
    rintro x (rfl | hx)
    · rw [abs_of_pos (by linarith : 0 < ξp - ξm)]
      linarith
    · exact hdist _ (by linarith) ep.ge x hx
  have hsep : ∀ (S : Set ℝ) (t : ℝ), SepWith S (α / 8) → (∀ x ∈ S, α / 8 ≤ |t - x|) →
      SepWith (insert t S) (α / 8) := by
    intro S t hS ht x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact ht y hy
    · rw [abs_sub_comm]
      exact ht x hx
    · exact hS x hx y hy hxy
  have hsΛ₁ : SepWith Λ₁ (α / 8) := hsep _ _ hs8 hm
  set Λ₂ : Set ℝ := insert ξp Λ₁
  have h1' : ∀ x ∈ Λ₂, α / 8 ≤ |ξ₁ - x| := by
    rintro x (rfl | rfl | hx)
    · rw [abs_of_pos (by linarith : 0 < ξ₁ - ξp)]
      linarith
    · rw [abs_of_pos (by linarith : 0 < ξ₁ - ξm)]
      linarith
    · exact hdist _ e1.le (by linarith) x hx
  have hsΛ₂ : SepWith Λ₂ (α / 8) := hsep _ _ hsΛ₁ hp
  set Λ₃ : Set ℝ := insert ξ₁ Λ₂
  have hsΛ₃ : SepWith Λ₃ (α / 8) := hsep _ _ hsΛ₂ h1'
  have hlΛ₁ : l ∈ Λ₁ := mem_insert_of_mem _ hl
  have hi₁ : InterpWith τ Λ₁ K₁ := h1 Λ ξm hs8 hi hm ⟨l, hl, em.le.trans (by linarith)⟩
  have hi₂ : InterpWith τ Λ₂ K₂ := h2 Λ₁ ξp hsΛ₁ hi₁ hp ⟨l, hlΛ₁, ep.le.trans (by linarith)⟩
  have hi₃ : InterpWith τ Λ₃ K₃ :=
    h3 Λ₂ ξ₁ hsΛ₂ hi₂ h1' ⟨l, mem_insert_of_mem _ hlΛ₁, e1.le⟩
  set a : ℝ → ℂ := fun x ↦ if x = l then 1 else 0
  have hal : LipOn Λ₃ a (8 / α) := by
    intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    have h4 : 1 ≤ 8 / α * |x - y| := by
      rw [div_mul_eq_mul_div, one_le_div hα0]
      linarith [hsΛ₃ x hx y hy hxy]
    refine le_trans ?_ h4
    simp only [a]
    split_ifs <;> simp
  obtain ⟨g, hg, hga, hgd⟩ := hi₃ a _ (by positivity) hal
  have hmem : ∀ x ∈ Λ, x ∈ Λ₃ := fun x hx ↦
    mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ hx))
  have hg0 : ∀ x ∈ Λ₃, x ≠ l → g x = 0 := fun x hx hne ↦ by
    rw [hga x hx]
    exact ite_eq_right hne
  have hgl : g l = 1 := by
    rw [hga l (hmem l hl)]
    exact ite_eq_left rfl
  have hgm : g ξm = 0 :=
    hg0 _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))) (by
      intro h
      linarith)
  have hgp : g ξp = 0 := hg0 _ (mem_insert_of_mem _ (mem_insert _ _)) (by
    intro h
    linarith)
  have hg1 : g ξ₁ = 0 := hg0 _ (mem_insert _ _) (by
    intro h
    linarith)
  -- divide by the three zeros
  have hne : ∀ {x y : ℝ}, x ≠ y → (x : ℂ) ≠ y := fun h ↦ by exact_mod_cast h
  have hpm : (ξp : ℂ) ≠ ξm := hne (by intro h; linarith)
  have h1m : (ξ₁ : ℂ) ≠ ξm := hne (by intro h; linarith)
  have h1p : (ξ₁ : ℂ) ≠ ξp := hne (by intro h; linarith)
  obtain ⟨hB1, hb1⟩ := hg.dslope_memBernstein hτ.le hgd hgm
  set g₁ : ℂ → ℂ := dslope g ξm
  have hg₁p : g₁ ξp = 0 := dslope_eq_zero_of_eq_zero hgm hgp hpm
  have hg₁1 : g₁ ξ₁ = 0 := dslope_eq_zero_of_eq_zero hgm hg1 h1m
  have hL1 := hB1.memLip hτ.le
  have hd1 : ∀ x : ℝ, ‖deriv g₁ x‖ ≤ τ * M := hB1.norm_deriv_le hτ.le hb1
  obtain ⟨hB2, hb2⟩ := hL1.dslope_memBernstein hτ.le hd1 hg₁p
  set g₂ : ℂ → ℂ := dslope g₁ ξp with hg₂
  have hg₂1 : g₂ ξ₁ = 0 := dslope_eq_zero_of_eq_zero hg₁p hg₁1 h1p
  have hL2 := hB2.memLip hτ.le
  have hd2 : ∀ x : ℝ, ‖deriv g₂ x‖ ≤ τ * (τ * M) := hB2.norm_deriv_le hτ.le hb2
  obtain ⟨hB3, hb3⟩ := hL2.dslope_memBernstein hτ.le hd2 hg₂1
  set g₃ : ℂ → ℂ := dslope g₂ ξ₁ with hg₃
  have hfac : ∀ z : ℂ, (z - ξm) * ((z - ξp) * ((z - ξ₁) * g₃ z)) = g z := by
    intro z
    rw [hg₃, sub_mul_dslope hg₂1, hg₂, sub_mul_dslope hg₁p]
    exact sub_mul_dslope hgm z
  have hcn : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg hc0.le
  refine ⟨fun z ↦ c * g₃ z, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hd, ht, C, hC⟩ := hB3
    refine ⟨hd.const_mul _, ht.const_smul _, c * C, fun x ↦ ?_⟩
    rw [norm_mul, hcn]
    exact mul_le_mul_of_nonneg_left (hC x) hc0.le
  · have e : ((l : ℂ) - ξm) * (((l : ℂ) - ξp) * ((l : ℂ) - ξ₁)) = c := by
      simp only [ξm, ξp, ξ₁, c]
      push_cast
      ring
    simp only
    rw [← e, mul_assoc, mul_assoc, hfac, hgl]
  · intro x hx hxl
    have h4 := hfar x hx hxl
    have hxne : ∀ t : ℝ, |t - l| ≤ α / 4 → (x : ℂ) - t ≠ 0 := by
      intro t ht
      refine sub_ne_zero.mpr (hne fun h ↦ ?_)
      rw [h] at h4
      linarith
    have h5 := hfac x
    rw [hg0 x (hmem x hx) hxl] at h5
    have h6 : g₃ x = 0 := by
      simpa [hxne ξm (by linarith), hxne ξp (by linarith), hxne ξ₁ e1.le] using h5
    simp only [h6, mul_zero]
  · intro x
    have h4 : ‖g₃ x‖ ≤ τ ^ 2 * M := (hb3 x).trans_eq (by ring)
    rw [norm_mul, hcn, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [le_div_iff₀ (by positivity)]
    rw [sq_abs]
    have hτM : 0 ≤ τ ^ 2 * M := by positivity
    rcases lt_or_ge (|x - l|) α with hx | hx
    · have h5 : (x - l) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hx.le.trans hα1)
      have := mul_le_mul h4 (show 1 + (x - l) ^ 2 ≤ 2 by linarith) (by positivity) hτM
      linarith
    · have h6 : ∀ t : ℝ, |t - l| ≤ α / 4 → 3 / 4 * |x - l| ≤ ‖(x : ℂ) - t‖ := by
        intro t ht
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_sub_le x t l]
      have h7 : (x - ξp : ℂ) * ((x - ξ₁) * g₃ x) = g₁ x := by
        rw [hg₃, sub_mul_dslope hg₂1, hg₂, sub_mul_dslope hg₁p]
      have h8 : 3 / 4 * |x - l| * (3 / 4 * |x - l| * ‖g₃ x‖) ≤ M := by
        refine le_trans ?_ (hb1 x)
        rw [← h7, norm_mul, norm_mul]
        exact mul_le_mul (h6 ξp (by linarith)) (mul_le_mul_of_nonneg_right (h6 ξ₁ e1.le)
          (norm_nonneg _)) (by positivity) (norm_nonneg _)
      have h9 : ‖g₃ x‖ * (x - l) ^ 2 ≤ 2 * M := by
        have : ‖g₃ x‖ * (x - l) ^ 2 * (9 / 16) ≤ M := by
          rw [← sq_abs]
          linear_combination h8
        linarith
      linarith

/-- p. 313: a separated interpolating sequence for `B¹_τ` is interpolating for `B_τ`. -/
theorem IsInterpolating.exists_memBernstein (hτ : 0 < τ) (h : IsInterpolating τ Λ)
    (hΛ : IsSeparated Λ) {b : ℝ → ℂ} (hb : ∃ M : ℝ, ∀ x ∈ Λ, ‖b x‖ ≤ M) :
    ∃ f, MemBernstein τ f ∧ ∀ x ∈ Λ, f x = b x := by
  obtain ⟨C, hC⟩ := h.exists_dual_functions hτ hΛ
  choose! f hf hfl hf0 hfb using hC
  obtain ⟨M₀, hM₀⟩ := hb
  set M : ℝ := max M₀ 0
  have hM : ∀ x ∈ Λ, ‖b x‖ ≤ M := fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  set C₁ : ℝ := max C 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hsep : IsSeparatedFor dist Λ := by
    obtain ⟨δ, hδ, hs⟩ := hΛ
    exact ⟨δ, hδ, fun x hx y hy hxy ↦ hs x hx y hy hxy⟩
  obtain ⟨S, hS⟩ := hsep.exists_tsum_one_add_dist_rpow_le (s := 2) (by simp)
  have hsum : ∀ (T : Finset Λ) (x : ℝ), ∑ l ∈ T, 1 / (1 + |x - l| ^ 2) ≤ 2 * (S : ℝ) := by
    intro T x
    have h1 : ∑ l ∈ T, (1 + dist x l) ^ (-2 : ℝ) ≤ (S : ℝ) := by
      have h2 := (CompleteLattice.summable.sum_le_tsum T fun _ _ ↦ zero_le).trans (hS x)
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← ENNReal.ofReal_coe_nnreal] at h2
      exact (ENNReal.ofReal_le_ofReal_iff S.coe_nonneg).mp h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 zero_le_two)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [Real.dist_eq, Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (|x - l| - 1)]
  set F : Finset Λ → ℂ → ℂ := fun T z ↦ ∑ l ∈ T, b l * f l z with hF
  have hFd : ∀ T, Differentiable ℂ (F T) := fun T ↦
    Differentiable.fun_sum fun l _ ↦ ((hf l l.property).1).const_mul _
  set B : ℝ := M * C₁ * (2 * S)
  have hFb : ∀ T, ∀ x : ℝ, ‖F T x‖ ≤ B := by
    intro T x
    have h1 : ∀ l ∈ T, ‖b l * f l x‖ ≤ M * C₁ * (1 / (1 + |x - l| ^ 2)) := by
      intro l _
      rw [norm_mul, mul_assoc, mul_one_div]
      refine mul_le_mul (hM l l.property) ((hfb l l.property x).trans ?_) (norm_nonneg _) hM0
      exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum T x) (mul_nonneg hM0 hC₁)
  have hFB : ∀ T, MemBernstein τ (F T) := by
    intro T
    refine ⟨hFd T, ?_, B, hFb T⟩
    have : ∀ U : Finset Λ, IsExpTypeLE τ (F U) := by
      intro U
      classical
      induction U using Finset.induction_on with
      | empty =>
        have := (memLip_const (τ := τ) hτ.le 0).isExpTypeLE hτ.le
        simpa [hF] using this
      | insert l U hl ih =>
        have h1 := ((hf l l.property).2.1).const_smul (b l)
        have e : F (insert l U) = fun z ↦ b l * f l z + F U z := by
          funext z
          simp only [hF, Finset.sum_insert hl]
        rw [e]
        exact h1.add ih
    exact this T
  have : 0 ≤ B := by positivity
  set 𝒰 : Ultrafilter (Finset Λ) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset Λ)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨G, hG, -, hlim, -⟩ := MemLip.exists_tendstoLocallyUniformly (M := τ * B) (A := B) 𝒰
    hτ.le (F := F) (fun T ↦ (hFB T).memLip hτ.le)
    (fun T ↦ (hFB T).norm_deriv_le hτ.le (hFb T)) (fun T ↦ by simpa using hFb T 0)
  have hl : ∀ z : ℂ, Tendsto (fun T ↦ F T z) (𝒰 : Filter (Finset Λ)) (𝓝 (G z)) := fun z ↦
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  refine ⟨G, ⟨hG.1, hG.isExpTypeLE hτ.le, B, fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
  · exact le_of_tendsto' (hl x).norm fun T ↦ hFb T x
  · refine tendsto_nhds_unique (hl x) (tendsto_const_nhds.congr' (h𝒰 ?_))
    filter_upwards [eventually_ge_atTop {(⟨x, hx⟩ : Λ)}] with T hT
    have hxT : (⟨x, hx⟩ : Λ) ∈ T := hT (Finset.mem_singleton_self _)
    simp only [F]
    rw [Finset.sum_eq_single_of_mem _ hxT, hfl x hx, mul_one]
    intro l _ hne
    rw [hf0 l l.property x hx fun h ↦ hne (Subtype.ext h.symm), mul_zero]

/-- **Theorem 1, necessity of the density condition.** -/
theorem IsInterpolating.upperDensity_lt (hτ : 0 < τ) (h : IsInterpolating τ Λ) :
    upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  obtain ⟨ε, hε, h2⟩ := h.exists_encard_le_two hτ
  set η : ℝ := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  have h2' : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2 := by
    intro x
    rw [show 2 * η = ε by rw [hη]; ring]
    exact h2 x
  obtain ⟨ε₀, hε₀, hsh⟩ := h.shiftSecond hτ hη0 h2'
  set e : ℝ := min (ε₀ / 2) (η / 2)
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  have h1 : e ≤ ε₀ / 2 := min_le_left _ _
  have h3 : e ≤ η / 2 := min_le_right _ _
  have heη : 2 * e ≤ η := by linarith
  have hi := hsh e he0 (by linarith)
  have hs := isSeparated_shiftSecond he0 heη h2'
  rw [← upperDensity_shiftSecond he0 heη h2']
  exact ((beurling_interpolation hτ).mp fun b hb ↦ hi.exists_memBernstein hτ hs hb).2

/-! ## Implementation notes

* `exists_forall_le_norm` (Claim 9) is stated uniformly in the sequence, which is what the proof of
  the dual functions needs. NOTEBOOK: the paper divides by two linear factors; three are used here,
  so that the decay `C / (1 + x²)` gives the estimate for points of `L n` far from the origin.
* `exists_dual_functions`: the bound of `f_λ` comes from Bernstein's inequality applied to the
  successive quotients, without the maximum principle.
-/

end BandLip
