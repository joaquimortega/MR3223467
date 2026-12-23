/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Sufficiency.HA
public import OrtegaCerdaSeip.Lemma4.Main
public import OrtegaCerdaSeip.Bernstein.NormalFamily
public import OrtegaCerdaSeip.Foundations.Weyl
public import OrtegaCerdaSeip.Foundations.HoloKernel
public import OrtegaCerdaSeip.Interpolation.Basic

/-!
# M14 (Sufficiency) — Theorem 1, sufficiency

See `blueprint/M14_Sufficiency.md`.  Paper, p. 407 (vertical shifts) and p. 410.

1. **Vertical shift** (p. 407): `Λ ↦ Λ + ib` with `b` chosen so that `Λ + ib` has no real point
   (`exists_im_add_ne_zero`, `Λ` is countable); separation, the Carleson condition (M03) and
   `D⁺` (`upperDensity_image_add_le`) are preserved, and interpolation transfers back
   (`IsInterpolating.of_image_add`, Phragmén–Lindelöf for translations, M02).
2. **Finite subsets** (p. 410): for `s ⊆ Λ` finite, `u = lemma4Sol ε ν σ` solves
   `∂̄u = Σ_{λ ∈ s} c_λ δ_λ`, `c_λ = π a(λ)/H'(λ)` (NOTEBOOK N-20: the factor `π`), with
   `ν = Σ |c_λ| δ_λ` (`finMeasure`) and `σ = c_λ/|c_λ|` (`finPolar`); the large-scale Carleson
   hypothesis of `lemma4_strong` holds with a constant independent of `s`
   (`exists_isCarlesonLarge_diracSum_le_mul`, `expImMeasure_diracSum`).  Then
   `f = H u` off `s`, `f = a` on `s` (`finInterp`) is entire (`differentiable_finInterp`: Weyl's
   lemma near each `λ ∈ s` and `dslope`), of type `≤ τ`, and `|f| ≤ K` on `ℝ` with `K`
   independent of `s` (`exists_finite_interp`; `|H(x)| ≤ L|x − λ|` near the zeros,
   `norm_le_mul_norm_sub_of_eq_zero`).
3. **Normal families** (p. 410): a cluster point along `atTop : Filter (Finset Λ)`
   (`MemBernstein.exists_clusterPt`, M02) interpolates on all of `Λ` (`isInterpolating_of_finite`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Measures carried by finitely many points -/

/-- `e^{−ε|Im z|} d(Σ c_λ δ_λ) = Σ c_λ e^{−ε|Im λ|} δ_λ`.  (General; belongs to M03.) -/
theorem expImMeasure_diracSum (ε : ℝ) (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) :
    expImMeasure ε (diracSum Λ c) =
      diracSum Λ fun w ↦ c w * ENNReal.ofReal (Real.exp (-ε * |w.im|)) := by
  unfold expImMeasure diracSum
  rw [withDensity_sum]
  congr 1
  funext w
  rw [withDensity_smul_measure, dirac_withDensity, smul_smul]

/-- `∫_S g d(Σ c_λ δ_λ) = Σ_{λ ∈ Λ ∩ S} c_λ g(λ)`.  (General; belongs to M03.) -/
theorem setLIntegral_diracSum (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) {S : Set ℂ} (hS : MeasurableSet S)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in S, g z ∂(diracSum Λ c) = ∑' w : ↥(Λ ∩ S), c w * g w := by
  rw [← lintegral_indicator hS, diracSum, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have h : ∀ w : ℂ, c w * S.indicator g w = S.indicator (fun w ↦ c w * g w) w := fun w ↦ by
    by_cases hw : w ∈ S <;> simp [hw]
  simp only [h]
  rw [tsum_subtype Λ (S.indicator fun w ↦ c w * g w),
    tsum_subtype (Λ ∩ S) (fun w ↦ c w * g w), indicator_indicator]

/-- Scaled form of M03 `isCarlesonLarge_diracSum`: weights `c(λ) ≤ B(1 + |Im λ|)` give the
constant `K B`, with `K` independent of `Λ' ⊆ Λ`, `B` and `c`.  (Belongs to M03.) -/
theorem exists_isCarlesonLarge_diracSum_le_mul {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ Λ' ⊆ Λ, ∀ B : ℝ≥0, ∀ c : ℂ → ℝ≥0∞,
      (∀ w ∈ Λ', c w ≤ B * ENNReal.ofReal (1 + |w.im|)) →
        IsCarlesonLarge (diracSum Λ' c) (K * B) := by
  obtain ⟨K, hK⟩ := tsum_one_add_abs_im_le hsep hC
  refine ⟨K, fun Λ' hΛ' B c hc x r hr ↦ ?_⟩
  rw [diracSum_apply _ _ measurableSet_ball]
  calc ∑' w : ↥(Λ' ∩ ball (x : ℂ) r), c w
      ≤ ∑' w : ↥(Λ' ∩ ball (x : ℂ) r), (B : ℝ≥0∞) * ENNReal.ofReal (1 + |(w : ℂ).im|) :=
        tsum_le_tsum fun w ↦ hc w w.property.1
    _ = B * ∑' w : ↥(Λ' ∩ ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|) :=
        ENNReal.tsum_mul_left
    _ ≤ B * ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|) :=
        mul_le_mul_right (tsum_mono_subtype (fun w : ℂ ↦ ENNReal.ofReal (1 + |w.im|))
          (inter_subset_inter_left _ hΛ')) _
    _ ≤ B * (K * ENNReal.ofReal r) := mul_le_mul_right (hK x r hr) _
    _ = ((K * B : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r := by push_cast; ring

/-- The finite measure `ν = Σ_{λ ∈ s} |c_λ| δ_λ`. -/
def finMeasure (s : Finset ℂ) (c : ℂ → ℂ) : Measure ℂ :=
  diracSum (s : Set ℂ) fun w ↦ ENNReal.ofReal ‖c w‖

/-- The polar part `σ(λ) = c_λ/|c_λ|` for `λ ∈ s` (`0` elsewhere and where `c_λ = 0`), so that
`μ = σ ν = Σ_{λ ∈ s} c_λ δ_λ`. -/
def finPolar (s : Finset ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w ∈ s, ({w} : Set ℂ).indicator (fun _ ↦ c w / (‖c w‖ : ℂ)) z

/-- `σ_s(z) = c_z/|c_z|` for `z ∈ s`, `0` otherwise. -/
theorem finPolar_apply (s : Finset ℂ) (c : ℂ → ℂ) (z : ℂ) [Decidable (z ∈ s)] :
    finPolar s c z = if z ∈ s then c z / (‖c z‖ : ℂ) else 0 := by
  unfold finPolar
  split_ifs with hz
  · rw [Finset.sum_eq_single z (fun w _ hw ↦ indicator_of_notMem
      (by simpa [eq_comm] using hw) _) (fun h ↦ absurd hz h)]
    exact indicator_of_mem (mem_singleton z) _
  · refine Finset.sum_eq_zero fun w hw ↦ indicator_of_notMem ?_ _
    rintro rfl
    exact hz hw

/-- `ν_s` is a finite measure.  (A theorem, not an instance; use `have`.) -/
theorem isFiniteMeasure_finMeasure (s : Finset ℂ) (c : ℂ → ℂ) :
    IsFiniteMeasure (finMeasure s c) := by
  refine ⟨?_⟩
  rw [finMeasure, diracSum_apply _ _ MeasurableSet.univ, inter_univ]
  rw [Finset.tsum_subtype' s (fun w ↦ ENNReal.ofReal ‖c w‖)]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top

theorem finMeasure_compl (s : Finset ℂ) (c : ℂ → ℂ) : finMeasure s c (s : Set ℂ)ᶜ = 0 := by
  rw [finMeasure, diracSum_apply _ _ (s.finite_toSet.measurableSet.compl)]
  simp

theorem measurable_finPolar (s : Finset ℂ) (c : ℂ → ℂ) : Measurable (finPolar s c) := by
  unfold finPolar
  exact Finset.measurable_sum _ fun w _ ↦
    measurable_const.indicator (measurableSet_singleton w)

theorem norm_finPolar_le_one (s : Finset ℂ) (c : ℂ → ℂ) (z : ℂ) : ‖finPolar s c z‖ ≤ 1 := by
  classical
  rw [finPolar_apply]
  split_ifs
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self_le_one _
  · simp

theorem finPolar_mul_norm (s : Finset ℂ) (c : ℂ → ℂ) {w : ℂ} (hw : w ∈ s) :
    finPolar s c w * ‖c w‖ = c w := by
  classical
  rw [finPolar_apply]
  simp only [hw, ↓reduceIte]
  by_cases h : c w = 0
  · simp [h]
  · exact div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 h)

/-! ## The interpolating function on a finite set -/

open scoped Classical in
/-- `f = H u` off `s` and `f = a` on `s` (the holomorphic extension of `H u` across the
removable singularities, p. 410). -/
def finInterp (H u : ℂ → ℂ) (s : Set ℂ) (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ s then a z else H z * u z

/-- Integrals against `finMeasure` are finite sums: `∫ g dν = Σ_{λ ∈ s} |c_λ| g(λ)`. -/
theorem integral_finMeasure (s : Finset ℂ) (c : ℂ → ℂ) (g : ℂ → ℂ) :
    ∫ z, g z ∂(finMeasure s c) = ∑ w ∈ s, (‖c w‖ : ℂ) * g w := by
  rw [finMeasure, diracSum, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
    Finset.tsum_subtype' s (fun w ↦ (ENNReal.ofReal ‖c w‖).toReal • g w)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ENNReal.toReal_ofReal (norm_nonneg _), Complex.real_smul]

/-- The weak equation `∂̄u = Σ_{λ ∈ s} c_λ δ_λ` tested against `α` supported near one point
`z ∈ s`: `∫ u ∂̄α = −c_z α(z)`. -/
theorem integral_mul_dbar_eq_of_finMeasure {u c α : ℂ → ℂ} {s : Finset ℂ}
    (hu : IsWeakDbarSolMeasure u (finMeasure s c) (finPolar s c)) (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    (hαc : HasCompactSupport α) {z : ℂ} (hz : z ∈ s) (hαs : ∀ w ∈ s, w ∈ tsupport α → w = z) :
    ∫ y, u y * dbar α y = -(α z * c z) := by
  rw [hu.2 α hα hαc, integral_finMeasure, Finset.sum_eq_single z]
  · rw [show (‖c z‖ : ℂ) * (α z * finPolar s c z) = α z * (finPolar s c z * ‖c z‖) by ring,
      finPolar_mul_norm s c hz]
  · intro w hw hne
    have : α w = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hne (hαs w hw h)
    simp [this]
  · exact fun h ↦ absurd hz h

/-- **`H u` is entire** (p. 410, "then `f = H_Λ u` is a holomorphic function such that
`f(λ_k) = a_k`").  Near `λ ∈ s`, `u − c_λ/(π(z − λ))` is weakly holomorphic (the weak equation and
`integral_holo_mul_dbar_div`), hence holomorphic (`weyl_dbar`), and
`H u = (c_λ/π) dslope H λ + H g` with value `c_λ H'(λ)/π = a(λ)` at `λ`. -/
theorem differentiable_finInterp {H u a c : ℂ → ℂ} {s : Finset ℂ} (hH : Differentiable ℂ H)
    (hHs : ∀ w ∈ s, H w = 0) (hc : ∀ w ∈ s, c w * deriv H w = Real.pi * a w)
    (hu : IsWeakDbarSolMeasure u (finMeasure s c) (finPolar s c))
    (hud : DifferentiableOn ℂ u (s : Set ℂ)ᶜ) :
    Differentiable ℂ (finInterp H u (s : Set ℂ) a) := by
  classical
  have hsc : IsClosed (s : Set ℂ) := s.finite_toSet.isClosed
  intro z
  by_cases hz : z ∈ s
  swap
  · -- off `s`, `f = H u` near `z`
    have hzs : (s : Set ℂ)ᶜ ∈ 𝓝 z := hsc.isOpen_compl.mem_nhds (by simpa using hz)
    have hev : finInterp H u (s : Set ℂ) a =ᶠ[𝓝 z] fun y ↦ H y * u y := by
      filter_upwards [hzs] with y hy
      have hy' : y ∉ (s : Set ℂ) := hy
      simp only [finInterp, hy', ↓reduceIte]
    exact ((hH z).mul (hud.differentiableAt hzs)).congr_of_eventuallyEq hev
  -- a disc `D(z, r)` meeting `s` only at `z`
  have hcl : IsClosed ((s.erase z : Finset ℂ) : Set ℂ) := (s.erase z).finite_toSet.isClosed
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z (by simp)
  have hball : ∀ w ∈ s, w ∈ ball z r → w = z := by
    intro w hw hwb
    by_contra hne
    exact hrs hwb (by simp [hne, hw])
  have hzΩ : ball z r ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_self hr)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  -- `v = u − c_z/(π(· − z))` is weakly holomorphic on the disc
  set k : ℂ → ℂ := fun y ↦ c z / ((Real.pi : ℂ) * (y - z)) with hk
  have hk_li : LocallyIntegrable k := by
    have : k = (c z / Real.pi) • fun y ↦ (y - z)⁻¹ := by
      funext y
      simp only [hk, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
      ring
    rw [this]
    exact (locallyIntegrable_inv_sub z).smul _
  have hweak : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α →
      tsupport α ⊆ ball z r → ∫ y, (u - k) y * dbar α y = 0 := by
    intro α hα hαc hαs
    have hα1 := contDiff_one_of_top hα
    have i1 := integrable_mul_dbar_of_locallyIntegrableOn (hu.1.locallyIntegrableOn _) hα1 hαc hαs
    have i2 := integrable_mul_dbar_of_locallyIntegrableOn (hk_li.locallyIntegrableOn _) hα1 hαc hαs
    have e1 := integral_mul_dbar_eq_of_finMeasure hu hα hαc hz
      (fun w hw hwα ↦ hball w hw (hαs hwα))
    have e2 := integral_holo_mul_dbar_div isOpen_ball (mem_ball_self hr)
      (differentiableOn_const (c z)) hα hαc hαs
    have e2' : ∫ y, k y * dbar α y = -(c z * α z) := by
      rw [← e2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [hk, div_eq_mul_inv]
      ring
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub i1 i2, e1, e2']
    ring
  obtain ⟨g, hg, hae⟩ := weyl_dbar isOpen_ball ((hu.1.sub hk_li).locallyIntegrableOn _) hweak
  -- `v = g` pointwise on the punctured disc
  have hsubO : ball z r \ {z} ⊆ (s : Set ℂ)ᶜ := by
    rintro y ⟨hyb, hyz⟩ hys
    exact hyz (hball y hys hyb)
  have hv_cont : ContinuousOn (u - k) (ball z r \ {z}) := by
    have hden : Continuous fun y : ℂ ↦ (Real.pi : ℂ) * (y - z) := by fun_prop
    refine (hud.continuousOn.mono hsubO).sub
      ((continuousOn_const (c := c z)).div hden.continuousOn ?_)
    rintro y ⟨-, hyz⟩
    exact mul_ne_zero hπ (sub_ne_zero.2 hyz)
  have heq : EqOn (u - k) g (ball z r \ {z}) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset sdiff_subset hae)
      (isOpen_ball.sdiff isClosed_singleton) hv_cont (hg.continuousOn.mono sdiff_subset)
  -- `f = H g + (c_z/π) dslope H z` on the disc
  set G : ℂ → ℂ := fun y ↦ H y * g y + (c z / Real.pi) * dslope H z y with hG
  have hGd : DifferentiableOn ℂ G (ball z r) :=
    (hH.differentiableOn.mul hg).add
      (((differentiableOn_dslope hzΩ).2 hH.differentiableOn).const_mul _)
  have hfG : EqOn (finInterp H u (s : Set ℂ) a) G (ball z r) := by
    intro y hy
    by_cases hyz : y = z
    · subst hyz
      simp only [finInterp, Finset.mem_coe, hz, ↓reduceIte, hG, dslope_same, hHs y hz,
        zero_mul, zero_add]
      have := hc y hz
      field_simp
      linear_combination -this
    · have hys : y ∉ (s : Set ℂ) := hsubO ⟨hy, hyz⟩
      have hyz' : y - z ≠ 0 := sub_ne_zero.2 hyz
      simp only [finInterp, hys, ↓reduceIte, hG]
      rw [dslope_of_ne _ hyz, slope_def_field, hHs z hz, sub_zero]
      have := heq ⟨hy, hyz⟩
      simp only [Pi.sub_apply, hk] at this
      rw [← this]
      field_simp
      ring
  exact (hGd.differentiableAt hzΩ).congr_of_eventuallyEq (eventuallyEq_of_mem hzΩ hfG)

/-- **`|H(x)| ≤ L |x − λ|` near a zero** (`|Im λ| ≤ 1`, `x ∈ ℝ`), from the Cauchy estimate
`|H'| ≤ C e^{τ'} e^{τ'|Im|}` (M02 `MemBernstein.norm_deriv_le`) on the segment `[λ, x]`. -/
theorem norm_le_mul_norm_sub_of_eq_zero {τ' C : ℝ} {H : ℂ → ℂ} (hτ' : 0 ≤ τ')
    (hH : MemBernstein τ' H) (hC : ∀ x : ℝ, ‖H x‖ ≤ C) {w : ℂ} (hw : H w = 0)
    (hwim : |w.im| ≤ 1) (x : ℝ) :
    ‖H x‖ ≤ C * Real.exp (2 * τ') * ‖(x : ℂ) - w‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hbound : ∀ p ∈ segment ℝ w (x : ℂ), ‖deriv H p‖ ≤ C * Real.exp (2 * τ') := by
    intro p hp
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    have him : |(a • w + b • (x : ℂ)).im| ≤ 1 := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_zero]
      rw [abs_mul, abs_of_nonneg ha]
      nlinarith [abs_nonneg w.im]
    refine (hH.norm_deriv_le hτ' hC _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith
  have := (convex_segment w (x : ℂ)).norm_image_sub_le_of_norm_deriv_le
    (fun p _ ↦ hH.1 p) hbound (left_mem_segment ℝ w (x : ℂ)) (right_mem_segment ℝ w (x : ℂ))
  rwa [hw, sub_zero] at this

/-- **Type of `H u`** (p. 410): if `f` is entire, `f = H u` off a compact set,
`|H(z)| ≤ C e^{(τ−ε)|Im z|}` and `|u(z)| e^{−ε|Im z|} → 0` at `∞`, then `f ∈ 𝓑_τ`. -/
theorem memBernstein_of_eq_mul_off_compact {τ ε C : ℝ} (hτ : 0 ≤ τ) {f H u : ℂ → ℂ} {L : Set ℂ}
    (hL : IsCompact L) (hfd : Differentiable ℂ f) (hfL : ∀ z ∉ L, f z = H z * u z)
    (hHle : ∀ z : ℂ, ‖H z‖ ≤ C * Real.exp ((τ - ε) * |z.im|))
    (hu : Tendsto (fun z ↦ ‖u z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)) :
    MemBernstein τ f := by
  have hC0 : 0 ≤ C := by
    have := hHle 0
    simp only [zero_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hev : ∀ᶠ z in cocompact ℂ, ‖u z‖ * Real.exp (-ε * |z.im|) ≤ 1 ∧ z ∉ L :=
    (hu.eventually (Iic_mem_nhds one_pos)).and hL.compl_mem_cocompact
  obtain ⟨K, hK, hKsub⟩ := mem_cocompact.1 hev
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hfd.continuous.continuousOn
  refine memBernstein_of_norm_le hfd hτ (M := max C B₁) fun z ↦ ?_
  have hexp : 1 ≤ Real.exp (τ * |z.im|) := Real.one_le_exp (by positivity)
  by_cases hz : z ∈ K
  · calc ‖f z‖ ≤ B₁ := hB₁ z hz
      _ ≤ max C B₁ := le_max_right _ _
      _ ≤ max C B₁ * Real.exp (τ * |z.im|) :=
          le_mul_of_one_le_right (hC0.trans (le_max_left _ _)) hexp
  · obtain ⟨h1, h2⟩ := hKsub hz
    have hu' : ‖u z‖ ≤ Real.exp (ε * |z.im|) := by
      have h3 : ‖u z‖ = ‖u z‖ * Real.exp (-ε * |z.im|) * Real.exp (ε * |z.im|) := by
        rw [mul_assoc, ← Real.exp_add, show -ε * |z.im| + ε * |z.im| = 0 by ring,
          Real.exp_zero, mul_one]
      rw [h3]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h1
    rw [hfL z h2, norm_mul]
    calc ‖H z‖ * ‖u z‖ ≤ C * Real.exp ((τ - ε) * |z.im|) * Real.exp (ε * |z.im|) :=
          mul_le_mul (hHle z) hu' (norm_nonneg _) (by positivity)
      _ = C * Real.exp (τ * |z.im|) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ max C B₁ * Real.exp (τ * |z.im|) := by gcongr; exact le_max_left _ _

/-- The weights `c_λ = π a(λ)/H'(λ)` satisfy `|c_λ| e^{−ε|Im λ|} ≤ (πM/c)(1 + |Im λ|)`. -/
theorem norm_div_deriv_mul_exp_le {τ ε c M : ℝ} (hc : 0 < c) {H a : ℂ → ℂ} {w : ℂ}
    (ha : ‖a w‖ * Real.exp (-τ * |w.im|) ≤ M)
    (hH' : c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv H w‖) :
    ‖(Real.pi : ℂ) * a w / deriv H w‖ * Real.exp (-ε * |w.im|) ≤
      Real.pi * max M 0 / c * (1 + |w.im|) := by
  set y := |w.im|
  have hy0 : 0 ≤ y := abs_nonneg _
  have hlow : 0 < c * Real.exp ((τ - ε) * y) / (1 + y) := by positivity
  have hD : 0 < ‖deriv H w‖ := hlow.trans_le hH'
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    div_mul_eq_mul_div, div_le_iff₀ hD]
  have := Real.pi_pos
  calc Real.pi * ‖a w‖ * Real.exp (-ε * y)
      = Real.pi * (‖a w‖ * Real.exp (-τ * y)) * Real.exp ((τ - ε) * y) := by
        rw [mul_assoc Real.pi, mul_assoc, mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ Real.pi * max M 0 * Real.exp ((τ - ε) * y) := by
        gcongr
        exact ha.trans (le_max_left _ _)
    _ = Real.pi * max M 0 / c * (1 + y) * (c * Real.exp ((τ - ε) * y) / (1 + y)) := by
        field_simp
    _ ≤ Real.pi * max M 0 / c * (1 + y) * ‖deriv H w‖ := by gcongr

/-- **The bound on `ℝ`** (p. 410): Lemma 4's estimate for `u`, with
`∫_{D(x,1)} dν(w)/|x − w| = Σ_{λ ∈ s ∩ D(x,1)} |c_λ|/|x − λ|` (at most `(2/δ + 1)²` terms, each
`|c_λ| ≤ 2e^{ε}B`) and `|H(x)| ≤ L|x − λ|` (`norm_le_mul_norm_sub_of_eq_zero`), gives
`|H(x)u(x)| ≤ C_L(C + (2/δ + 1)² · 2e^{ε}B L)`. -/
theorem norm_mul_le_of_lemma4_bound {τ ε C B δ : ℝ} {CL : ℝ≥0} (hε : 0 ≤ ε) (hτε : 0 ≤ τ - ε)
    (hB : 0 ≤ B) {H u cc : ℂ → ℂ} {Λ : Set ℂ} {s : Finset ℂ} (hs : (s : Set ℂ) ⊆ Λ)
    (hδ : 0 < δ) (hΛδ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hHB : MemBernstein (τ - ε) H) (hHr : ∀ x : ℝ, ‖H x‖ ≤ C)
    (hH0 : ∀ w ∈ Λ, H w = 0)
    (hcc : ∀ w ∈ Λ, ‖cc w‖ * Real.exp (-ε * |w.im|) ≤ B * (1 + |w.im|)) (x : ℝ)
    (hu : ENNReal.ofReal ‖u x‖ ≤
      CL * (1 + ∫⁻ z in ball (x : ℂ) 1, (‖(x : ℂ) - z‖₊ : ℝ≥0∞)⁻¹ ∂(finMeasure s cc))) :
    ‖H x‖ * ‖u x‖ ≤
      CL * (C + (2 / δ + 1) ^ 2 * (2 * Real.exp ε * B * (C * Real.exp (2 * (τ - ε))))) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hHr 0)
  set T := 2 * Real.exp ε * B * (C * Real.exp (2 * (τ - ε))) with hTdef
  have hT : 0 ≤ T := by positivity
  rw [finMeasure, setLIntegral_diracSum _ _ measurableSet_ball] at hu
  have hterm : ∀ w : ↥((s : Set ℂ) ∩ ball (x : ℂ) 1),
      ENNReal.ofReal ‖H x‖ * (ENNReal.ofReal ‖cc w‖ * (‖(x : ℂ) - w‖₊ : ℝ≥0∞)⁻¹) ≤
        ENNReal.ofReal T := by
    rintro ⟨w, hws, hwb⟩
    have hwΛ := hs hws
    have him : |w.im| < 1 := abs_im_lt_of_mem_ball hwb
    have hne : (x : ℂ) ≠ w := fun h ↦ hreal w hwΛ (by rw [← h]; simp)
    have hpos : 0 < ‖(x : ℂ) - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hinv : (‖(x : ℂ) - w‖₊ : ℝ≥0∞)⁻¹ = ENNReal.ofReal ‖(x : ℂ) - w‖⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ofReal_norm, eNorm_eq_nnNorm]
    have hHx := norm_le_mul_norm_sub_of_eq_zero hτε hHB hHr (hH0 w hwΛ) him.le x
    have hcw : ‖cc w‖ ≤ 2 * Real.exp ε * B := by
      have h1 := hcc w hwΛ
      have h2 : ‖cc w‖ = ‖cc w‖ * Real.exp (-ε * |w.im|) * Real.exp (ε * |w.im|) := by
        rw [mul_assoc, ← Real.exp_add, show -ε * |w.im| + ε * |w.im| = 0 by ring,
          Real.exp_zero, mul_one]
      have h3 : Real.exp (ε * |w.im|) ≤ Real.exp ε :=
        Real.exp_le_exp.2 (by nlinarith [abs_nonneg w.im])
      rw [h2]
      calc ‖cc w‖ * Real.exp (-ε * |w.im|) * Real.exp (ε * |w.im|)
          ≤ B * (1 + |w.im|) * Real.exp ε := by gcongr
        _ ≤ B * 2 * Real.exp ε := by gcongr; linarith
        _ = 2 * Real.exp ε * B := by ring
    simp only
    rw [hinv, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc ‖H x‖ * (‖cc w‖ * ‖(x : ℂ) - w‖⁻¹) = ‖H x‖ * ‖(x : ℂ) - w‖⁻¹ * ‖cc w‖ := by ring
      _ ≤ C * Real.exp (2 * (τ - ε)) * (2 * Real.exp ε * B) :=
          mul_le_mul ((mul_inv_le_iff₀ hpos).2 hHx) hcw (norm_nonneg _) (by positivity)
      _ = T := by rw [hTdef]; ring
  have hcount : (((s : Set ℂ) ∩ ball (x : ℂ) 1).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 / δ + 1) ^ 2) := by
    have h1 : ((s : Set ℂ) ∩ ball (x : ℂ) 1).encard ≤ (Λ ∩ ball (x : ℂ) 1).encard :=
      encard_le_encard (inter_subset_inter_left _ hs)
    have h2 := encard_inter_ball_le hδ hΛδ (x : ℂ) 1
    rw [mul_one] at h2
    exact (by exact_mod_cast h1 : (((s : Set ℂ) ∩ ball (x : ℂ) 1).encard : ℝ≥0∞) ≤
      ((Λ ∩ ball (x : ℂ) 1).encard : ℝ≥0∞)).trans h2
  have key : ENNReal.ofReal (‖H x‖ * ‖u x‖) ≤ ENNReal.ofReal (CL * (C + (2 / δ + 1) ^ 2 * T)) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    calc ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ‖u x‖
        ≤ ENNReal.ofReal ‖H x‖ * (CL * (1 + ∑' w : ↥((s : Set ℂ) ∩ ball (x : ℂ) 1),
            ENNReal.ofReal ‖cc w‖ * (‖(x : ℂ) - w‖₊ : ℝ≥0∞)⁻¹)) := mul_le_mul_right hu _
      _ = CL * (ENNReal.ofReal ‖H x‖ + ∑' w : ↥((s : Set ℂ) ∩ ball (x : ℂ) 1),
            ENNReal.ofReal ‖H x‖ * (ENNReal.ofReal ‖cc w‖ * (‖(x : ℂ) - w‖₊ : ℝ≥0∞)⁻¹)) := by
          rw [ENNReal.tsum_mul_left]
          ring
      _ ≤ CL * (ENNReal.ofReal C +
            ∑' _ : ↥((s : Set ℂ) ∩ ball (x : ℂ) 1), ENNReal.ofReal T) := by
          gcongr with w
          · exact hHr x
          · exact hterm w
      _ = CL * (ENNReal.ofReal C +
            (((s : Set ℂ) ∩ ball (x : ℂ) 1).encard : ℝ≥0∞) * ENNReal.ofReal T) := by
          rw [ENNReal.tsum_set_const]
      _ ≤ CL * (ENNReal.ofReal C + ENNReal.ofReal ((2 / δ + 1) ^ 2) * ENNReal.ofReal T) := by
          gcongr
      _ = ENNReal.ofReal (CL * (C + (2 / δ + 1) ^ 2 * T)) := by
          rw [ENNReal.ofReal_mul CL.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_add hC0 (by positivity),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ (2 / δ + 1) ^ 2 by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- **Interpolation on finite subsets with uniform bounds** (p. 410).  Given `H` as in
`exists_HA` and a bound `M` for the data, there is `K` such that every datum `a` with
`|a(λ)| e^{−τ|Im λ|} ≤ M` on `Λ` is interpolated on every finite `s ⊆ Λ` by some `f ∈ 𝓑_τ` with
`|f| ≤ K` on `ℝ`. -/
theorem exists_finite_interp {τ ε C c : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hετ : ε < τ) (hc : 0 < c)
    {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH0 : ∀ w ∈ Λ, H w = 0)
    (hHle : ∀ z : ℂ, ‖H z‖ ≤ C * Real.exp ((τ - ε) * |z.im|))
    (hH' : ∀ w ∈ Λ, c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv H w‖) (M : ℝ) :
    ∃ K : ℝ, ∀ a : ℂ → ℂ, (∀ w ∈ Λ, ‖a w‖ * Real.exp (-τ * |w.im|) ≤ M) →
      ∀ s : Finset ℂ, (s : Set ℂ) ⊆ Λ →
        ∃ f : ℂ → ℂ, MemBernstein τ f ∧ (∀ w ∈ s, f w = a w) ∧ ∀ x : ℝ, ‖f x‖ ≤ K := by
  classical
  -- constants independent of `a` and `s`
  have hτε : 0 ≤ τ - ε := by linarith
  have hHB : MemBernstein (τ - ε) H := memBernstein_of_norm_le hHd hτε hHle
  have hHr : ∀ x : ℝ, ‖H x‖ ≤ C := fun x ↦ by simpa using hHle x
  obtain ⟨δ, hδ, hΛδ⟩ := hsep.exists_pos_le_norm_sub
  obtain ⟨KΛ, hKΛ⟩ := exists_isCarlesonLarge_diracSum_le_mul hsep hC
  set B : ℝ := Real.pi * max M 0 / c
  have hB : 0 ≤ B := by positivity
  obtain ⟨CL, hCL⟩ := lemma4_strong hε (KΛ * B.toNNReal)
  refine ⟨CL * (C + (2 / δ + 1) ^ 2 * (2 * Real.exp ε * B * (C * Real.exp (2 * (τ - ε))))),
    fun a ha s hs ↦ ?_⟩
  -- the weights `c_λ = π a(λ)/H'(λ)`
  have hH'ne : ∀ w ∈ Λ, deriv H w ≠ 0 := by
    intro w hw h
    have h1 := hH' w hw
    rw [h, norm_zero] at h1
    have h2 : 0 < c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) := by positivity
    linarith
  set cc : ℂ → ℂ := fun w ↦ (Real.pi : ℂ) * a w / deriv H w
  have hcc_eq : ∀ w ∈ s, cc w * deriv H w = Real.pi * a w := fun w hw ↦
    div_mul_cancel₀ _ (hH'ne w (hs hw))
  have hcc_le : ∀ w ∈ Λ, ‖cc w‖ * Real.exp (-ε * |w.im|) ≤ B * (1 + |w.im|) := fun w hw ↦
    norm_div_deriv_mul_exp_le hc (ha w hw) (hH' w hw)
  -- Lemma 4 for `ν = Σ |c_λ| δ_λ`, `σ = c_λ/|c_λ|`
  have hνfin := isFiniteMeasure_finMeasure s cc
  have hCar : IsCarlesonLarge (expImMeasure ε (finMeasure s cc)) (KΛ * B.toNNReal) := by
    rw [finMeasure, expImMeasure_diracSum]
    refine hKΛ _ hs _ _ fun w hw ↦ ?_
    change _ ≤ ENNReal.ofReal B * _
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (hcc_le w (hs hw))
  obtain ⟨hweak, hdiff, htend, hbound⟩ := hCL (finMeasure s cc) (finPolar s cc) s hνfin
    s.finite_toSet.isCompact (finMeasure_compl s cc) (measurable_finPolar s cc)
    (norm_finPolar_le_one s cc) hCar
  -- `f = H u` off `s`, `f = a` on `s`
  set u := lemma4Sol ε (finMeasure s cc) (finPolar s cc)
  have hfd : Differentiable ℂ (finInterp H u (s : Set ℂ) a) :=
    differentiable_finInterp hHd (fun w hw ↦ hH0 w (hs hw)) hcc_eq hweak hdiff
  have hfoff : ∀ z ∉ (s : Set ℂ), finInterp H u (s : Set ℂ) a z = H z * u z := fun z hz ↦ by
    simp only [finInterp, hz, ↓reduceIte]
  refine ⟨finInterp H u (s : Set ℂ) a,
    memBernstein_of_eq_mul_off_compact hτ.le s.finite_toSet.isCompact hfd hfoff hHle htend,
    fun w hw ↦ ?_, fun x ↦ ?_⟩
  · have hw' : w ∈ (s : Set ℂ) := hw
    simp only [finInterp, hw', ↓reduceIte]
  · have hxs : (x : ℂ) ∉ (s : Set ℂ) := fun h ↦ hreal _ (hs h) (by simp)
    rw [hfoff _ hxs, norm_mul]
    exact norm_mul_le_of_lemma4_bound hε.le hτε hB hs hδ hΛδ hreal hHB hHr hH0 hcc_le x
      (hbound x)

/-- **From finite to infinite interpolation** (p. 410, "by using a normal family argument"):
cluster points along `atTop : Filter (Finset Λ)` (M02 `MemBernstein.exists_clusterPt`). -/
theorem isInterpolating_of_finite {τ : ℝ} (hτ : 0 ≤ τ) {Λ : Set ℂ}
    (h : ∀ M : ℝ, ∃ K : ℝ, ∀ a : ℂ → ℂ, (∀ w ∈ Λ, ‖a w‖ * Real.exp (-τ * |w.im|) ≤ M) →
      ∀ s : Finset ℂ, (s : Set ℂ) ⊆ Λ →
        ∃ f : ℂ → ℂ, MemBernstein τ f ∧ (∀ w ∈ s, f w = a w) ∧ ∀ x : ℝ, ‖f x‖ ≤ K) :
    IsInterpolating τ Λ := by
  intro a ⟨M, hM⟩
  obtain ⟨K, hK⟩ := h M
  have hsub : ∀ i : Finset Λ, ((i.map (Function.Embedding.subtype _) : Finset ℂ) : Set ℂ) ⊆ Λ := by
    intro i z hz
    simp only [Finset.coe_map, Function.Embedding.subtype_apply, mem_image,
      Finset.mem_coe] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact w.property
  choose F hF hFa hFK using fun i : Finset Λ ↦ hK a hM _ (hsub i)
  obtain ⟨f, hf, -, hfr⟩ :=
    MemBernstein.exists_clusterPt (l := (atTop : Filter (Finset Λ))) hτ hF hFK
  refine ⟨f, hf, fun w hw ↦ ?_⟩
  by_contra hne
  have hpos : 0 < ‖a w - f w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨i, hi, hwi⟩ := ((hfr w _ hpos).and_eventually
    (eventually_ge_atTop ({⟨w, hw⟩} : Finset Λ))).exists
  have hmem : w ∈ i.map (Function.Embedding.subtype _) := by
    rw [Finset.mem_map]
    exact ⟨⟨w, hw⟩, hwi (Finset.mem_singleton_self _), rfl⟩
  rw [hFa i w hmem] at hi
  exact lt_irrefl _ hi

/-! ## Vertical shifts (p. 407) -/

/-- A countable `Λ` can be shifted vertically off the real axis. -/
theorem exists_im_add_ne_zero {Λ : Set ℂ} (hΛ : Λ.Countable) :
    ∃ b : ℝ, ∀ w ∈ (fun v ↦ v + (b : ℂ) * I) '' Λ, w.im ≠ 0 := by
  have hT : ((fun v : ℂ ↦ -v.im) '' Λ).Countable := hΛ.image _
  have hne : (fun v : ℂ ↦ -v.im) '' Λ ≠ univ := fun h ↦ Cardinal.not_countable_real (h ▸ hT)
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).1 hne
  refine ⟨b, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ h0
  apply hb
  refine ⟨v, hv, ?_⟩
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at h0
  linarith

/-- `D⁺(Λ + ib) ≤ D⁺(Λ)` (`n⁺_A(r)(Λ + ib) ≤ n⁺_{A+|b|}(r)(Λ)`).  (Belongs to M03/M09.) -/
theorem upperDensity_image_add_le (b : ℝ) (Λ : Set ℂ) :
    upperDensity ((fun v ↦ v + (b : ℂ) * I) '' Λ) ≤ upperDensity Λ := by
  set e : ℂ → ℂ := fun v ↦ v + (b : ℂ) * I with he
  have he_inj : Function.Injective e := add_left_injective _
  have hn : ∀ A r, nPlus (e '' Λ) A r ≤ nPlus Λ (A + |b|) r := by
    intro A r
    refine iSup_le fun t ↦ le_iSup_of_le t ?_
    rw [← image_inter_preimage, he_inj.encard_image]
    gcongr
    rintro v ⟨h1, h2, h3⟩
    have him : (e v).im = v.im + b := by simp [he]
    have hre : (e v).re = v.re := by simp [he]
    rw [hre] at h1 h2
    rw [him] at h3
    refine ⟨h1, h2, ?_⟩
    calc |v.im| = |(v.im + b) + (-b)| := by ring_nf
      _ ≤ |v.im + b| + |-b| := abs_add_le _ _
      _ < A + |b| := by rw [abs_neg]; linarith
  refine iSup_le fun A ↦ le_iSup_of_le (A + |b|) ?_
  refine limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)
  gcongr
  exact hn A r

/-- If `Λ + ib` is interpolating, so is `Λ` (`f(z) = g(z + ib)`, M02 `MemBernstein.comp_sub`).
(Belongs to M09: it is M09's `isInterpolating_image_add_ofReal_mul_I_iff`.) -/
theorem IsInterpolating.of_image_add {τ : ℝ} (hτ : 0 ≤ τ) {Λ : Set ℂ} (b : ℝ)
    (h : IsInterpolating τ ((fun v ↦ v + (b : ℂ) * I) '' Λ)) : IsInterpolating τ Λ :=
  (isInterpolating_image_add_ofReal_mul_I_iff hτ b).1 h

/-! ## Theorem 1, sufficiency -/

/-- Sufficiency for `Λ ∩ ℝ = ∅`
(`exists_HA`, `exists_finite_interp`, `isInterpolating_of_finite`). -/
theorem theorem1_sufficiency_of_im_ne_zero {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    IsInterpolating τ Λ := by
  obtain ⟨H, ε, C, c, hε, hετ, hc, hHd, hH0, hHle, hH'⟩ := exists_HA hτ hsep hC hD hreal
  exact isInterpolating_of_finite hτ.le fun M ↦
    exists_finite_interp hτ hε hετ hc hsep hC hreal hHd hH0 hHle hH' M

/-- **Theorem 1, sufficiency** (§§3–4), with no external hypothesis. -/
theorem theorem1_sufficiency {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    IsInterpolating τ Λ := by
  obtain ⟨b, hb⟩ := exists_im_add_ne_zero hsep.countable
  exact IsInterpolating.of_image_add hτ.le b <|
    theorem1_sufficiency_of_im_ne_zero hτ (hsep.image_add _)
      (hC.image_add_ofReal_mul_I hsep b) ((upperDensity_image_add_le b Λ).trans_lt hD) hb

end OCS
