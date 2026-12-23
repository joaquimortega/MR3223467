/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Sampling.Lemma5
public import OrtegaCerdaSeip.Bernstein.Sinc

/-!
# M08 (Sampling) — `D⁻(Λ) ≥ τ/π` for sampling sequences, and the necessity in Theorem 2

See `blueprint/M08_Sampling.md`, §1.4–§1.9.

Paper, pp. 413–414.  For a rectangle `rect t R r` (width `R`, height `2r`) let
`G(z) = ∏_{λ ∈ Λ ∩ rect t R r} sin(π(z - λ)/(R - 2r))`, `x₀` a maximum of `|G|` on
`[t + r, t + R - r]` (a global maximum on `ℝ`, by periodicity), and
`f(z) = G(z)/G(x₀) · sinc(δ(z - x₀))`.  If the type `π N/(R - 2r) + δ` of `f` is `≤ τ` then
`f ∈ 𝓑_τ`, `f(x₀) = 1`, `f = 0` on `Λ ∩ rect t R r`, and `|f(λ)| e^{-τ|Im λ|} ≤ 1/(δ r)`
elsewhere on `Λ`; so a sampling constant `C` satisfies `δ r ≤ C`.  Hence every rectangle of
height `2A` with `δA > C` and width `R > 2A` contains at least `(τ - δ)(R - 2A)/π` points of `Λ`,
and `D⁻(Λ) ≥ τ/π`.

The paper writes `D⁻(Λ) ≥ τ` and `D⁻(Λ) = τ - ε`; with its own definition of `D⁻` these must be
`τ/π` and `(τ - ε)/π` (README §4).  Separation of `Λ` is not used in this part.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ### The test function of p. 414 -/

/-- `f(z) = G(z)/G(x₀) · sinc(δ(z - x₀))`, with `G = sineProduct s P`. -/
def samplingTestFn (s : Finset ℂ) (P δ x₀ : ℝ) (z : ℂ) : ℂ :=
  sineProduct s P z / sineProduct s P x₀ * csinc (δ * (z - x₀))

theorem samplingTestFn_self (s : Finset ℂ) (P δ x₀ : ℝ) (h : sineProduct s P x₀ ≠ 0) :
    samplingTestFn s P δ x₀ x₀ = 1 := by
  rw [samplingTestFn, div_self h, csinc_mul_sub_self, one_mul]

theorem samplingTestFn_eq_zero (s : Finset ℂ) (P δ x₀ : ℝ) {w : ℂ} (hw : w ∈ s) :
    samplingTestFn s P δ x₀ w = 0 := by
  rw [samplingTestFn, sineProduct_eq_zero s P hw, zero_div, zero_mul]

theorem memBernstein_samplingTestFn (s : Finset ℂ) {P δ : ℝ} (hP : 0 < P) (hδ : 0 ≤ δ) (x₀ : ℝ) :
    MemBernstein (Real.pi * s.card / P + δ) (samplingTestFn s P δ x₀) := by
  have h := ((memBernstein_sineProduct s hP).const_mul (sineProduct s P x₀)⁻¹).mul
    (memBernstein_csinc hδ x₀)
  convert h using 1
  funext z
  simp only [samplingTestFn, Pi.mul_apply]
  ring

/-- `|f(z)| ≤ e^{(π N/P + δ)|Im z|} / (δ |z - x₀|)` (Phragmén–Lindelöf for `G` and the `sinc`
bound). -/
theorem norm_samplingTestFn_le (s : Finset ℂ) {P δ x₀ : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hmax : ∀ x : ℝ, ‖sineProduct s P x‖ ≤ ‖sineProduct s P x₀‖)
    (hne : sineProduct s P x₀ ≠ 0) {z : ℂ} (hz : z ≠ x₀) :
    ‖samplingTestFn s P δ x₀ z‖
      ≤ Real.exp ((Real.pi * s.card / P + δ) * |z.im|) / (δ * ‖z - x₀‖) := by
  have hG := norm_le_mul_exp_abs_im (differentiable_sineProduct s P)
    (isExpTypeLE_sineProduct s hP) (by positivity) hmax z
  have hS := norm_csinc_mul_sub_le hδ x₀ hz
  have hpos : 0 < ‖sineProduct s P x₀‖ := norm_pos_iff.2 hne
  have hG' : ‖sineProduct s P z‖ / ‖sineProduct s P x₀‖ ≤
      Real.exp (Real.pi * s.card / P * |z.im|) := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [samplingTestFn, norm_mul, norm_div]
  calc ‖sineProduct s P z‖ / ‖sineProduct s P x₀‖ * ‖csinc (δ * (z - x₀))‖
      ≤ Real.exp (Real.pi * s.card / P * |z.im|) * (Real.exp (δ * |z.im|) / (δ * ‖z - x₀‖)) := by
        gcongr
    _ = Real.exp ((Real.pi * s.card / P + δ) * |z.im|) / (δ * ‖z - x₀‖) := by
        rw [add_mul, Real.exp_add]
        ring

/-- Points outside `rect t R r` are at distance `≥ r` from any `x₀ ∈ [t + r, t + R - r]`. -/
theorem le_norm_sub_of_notMem_rect {t R r x₀ : ℝ} (hx₀ : x₀ ∈ Icc (t + r) (t + R - r)) {w : ℂ}
    (hw : w ∉ rect t R r) : r ≤ ‖w - x₀‖ := by
  simp only [rect, mem_ofPred_eq, not_and_or, not_lt] at hw
  obtain ⟨h1, h2⟩ := hx₀
  have hre : |w.re - x₀| ≤ ‖w - x₀‖ := by
    simpa using Complex.abs_re_le_norm (w - x₀)
  have him : |w.im| ≤ ‖w - x₀‖ := by
    simpa using Complex.abs_im_le_norm (w - x₀)
  rcases hw with h | h | h
  · have := le_abs_self (x₀ - w.re); rw [abs_sub_comm] at this; linarith
  · have := le_abs_self (w.re - x₀); linarith
  · linarith

/-! ### The counting estimate -/

/-- **The key estimate of p. 414.** If `Λ` is sampling with constant `C` and the rectangle
`rect t R r` contains only `N` points of `Λ`, with `π N/(R - 2r) + δ ≤ τ`, then `δ r ≤ C`. -/
theorem IsSamplingConst.mul_le_of_rect {τ δ r R t : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (hδ : 0 < δ) (hR : 2 * r < R) (hfin : (Λ ∩ rect t R r).Finite)
    (htype : Real.pi * hfin.toFinset.card / (R - 2 * r) + δ ≤ τ) : δ * r ≤ C := by
  rcases le_or_gt r 0 with hr | hr
  · nlinarith [C.property]
  set s := hfin.toFinset
  set P := R - 2 * r with hPdef
  have hP : 0 < P := by rw [hPdef]; linarith
  obtain ⟨x₀, hx₀, hne, hmax⟩ := exists_max_sineProduct s hP (t + r)
  have hx₀' : x₀ ∈ Icc (t + r) (t + R - r) := by
    refine ⟨hx₀.1, ?_⟩; have := hx₀.2; rw [hPdef] at this; linarith
  set f := samplingTestFn s P δ x₀
  have hf : MemBernstein τ f := (memBernstein_samplingTestFn s hP hδ.le x₀).mono htype
  have hB0 : 0 ≤ 1 / (δ * r) := by positivity
  have hbound : ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ 1 / (δ * r) := by
    intro w hw
    by_cases hwr : w ∈ rect t R r
    · have : w ∈ s := hfin.mem_toFinset.2 ⟨hw, hwr⟩
      rw [show f w = 0 from samplingTestFn_eq_zero s P δ x₀ this, norm_zero, zero_mul]
      exact hB0
    · have hd := le_norm_sub_of_notMem_rect hx₀' hwr
      have hwne : w ≠ x₀ := by
        intro h; rw [h, sub_self, norm_zero] at hd; linarith
      have h1 := norm_samplingTestFn_le s hP hδ hmax hne hwne
      have h2 : Real.exp ((Real.pi * s.card / P + δ) * |w.im|) * Real.exp (-τ * |w.im|) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have := abs_nonneg w.im
        nlinarith
      calc ‖f w‖ * Real.exp (-τ * |w.im|)
          ≤ Real.exp ((Real.pi * s.card / P + δ) * |w.im|) / (δ * ‖w - x₀‖) *
              Real.exp (-τ * |w.im|) := by gcongr
        _ = (Real.exp ((Real.pi * s.card / P + δ) * |w.im|) * Real.exp (-τ * |w.im|)) /
              (δ * ‖w - x₀‖) := by ring
        _ ≤ 1 / (δ * ‖w - x₀‖) := by gcongr
        _ ≤ 1 / (δ * r) := by gcongr
  have := hC.norm_mul_exp_le hf hB0 hbound x₀
  rw [show f x₀ = 1 from samplingTestFn_self s P δ x₀ hne] at this
  simp only [norm_one, ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at this
  rw [mul_one_div, le_div_iff₀ (by positivity), one_mul] at this
  exact this

/-- Every rectangle of width `R > 2A` and height `2A`, with `δ A > C`, contains at least
`(τ - δ)(R - 2A)/π` points of a sampling sequence with constant `C`. -/
theorem IsSamplingConst.ofReal_le_nMinus {τ δ A R : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (hδ : 0 < δ) (hA : (C : ℝ) < δ * A) (hR : 2 * A < R) :
    ENNReal.ofReal ((τ - δ) * (R - 2 * A) / Real.pi) ≤ nMinus Λ A R := by
  unfold nMinus
  refine le_iInf fun t ↦ ?_
  by_cases hfin : (Λ ∩ rect t R A).Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    set N := hfin.toFinset.card
    by_contra hlt
    rw [not_le] at hlt
    have hN : (N : ℝ) < (τ - δ) * (R - 2 * A) / Real.pi := by
      have : ((N : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
      rw [this, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hlt
      exact hlt
    have hP : 0 < R - 2 * A := by linarith
    have htype : Real.pi * hfin.toFinset.card / (R - 2 * A) + δ ≤ τ := by
      rw [lt_div_iff₀ Real.pi_pos] at hN
      rw [div_add' _ _ _ hP.ne', div_le_iff₀ hP]
      nlinarith
    have := hC.mul_le_of_rect hδ hR hfin htype
    linarith
  · rw [Set.encard_eq_top_iff.2 hfin]
    simp

/-- **`D⁻(Λ) ≥ τ/π` for every sampling sequence** (pp. 413–414, with the normalisation corrected;
separation is not needed). -/
theorem ofReal_div_pi_le_lowerDensity {τ : ℝ} {Λ : Set ℂ} (h : IsSampling τ Λ) :
    ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ := by
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hτ Real.pi_pos.le)]
    exact zero_le
  obtain ⟨C, hC⟩ := h
  have hC' : IsSamplingConst τ Λ C := hC
  have key : ∀ δ : ℝ, 0 < δ → δ < τ →
      ENNReal.ofReal ((τ - 2 * δ) / Real.pi) ≤ lowerDensity Λ := by
    intro δ hδ _
    set A : ℝ := ((C : ℝ) + 1) / δ with hAdef
    have hA0 : 0 < A := by positivity
    have hA : (C : ℝ) < δ * A := by rw [hAdef]; field_simp; linarith
    refine le_trans ?_ (le_iSup _ A)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (2 * A), eventually_ge_atTop (2 * A * (τ - δ) / δ)]
      with R hR hR'
    have hRpos : 0 < R := by linarith
    have h1 := hC'.ofReal_le_nMinus hδ hA hR
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hRpos)) (Or.inl ENNReal.ofReal_ne_top)]
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_mul' hRpos.le]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]
    have : 2 * A * (τ - δ) ≤ δ * R := by
      rwa [div_le_iff₀ hδ, mul_comm R] at hR'
    nlinarith
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((τ - 2 * δ) / Real.pi)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (τ / Real.pi))) := by
    have : Tendsto (fun δ : ℝ ↦ (τ - 2 * δ) / Real.pi) (𝓝 0) (𝓝 (τ / Real.pi)) := by
      have hc : Continuous (fun δ : ℝ ↦ (τ - 2 * δ) / Real.pi) := by fun_prop
      simpa using hc.tendsto 0
    exact (ENNReal.continuous_ofReal.tendsto _).comp (this.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hτ] with δ hδ
  exact key δ hδ.1 hδ.2

/-! ### Theorem 2, necessity -/

/-- **Theorem 2, necessity, non-strict form** (§6, pp. 413–414), with no external hypothesis:
a sampling sequence contains a separated subsequence with `D⁻(Λ') ≥ τ/π`. -/
theorem theorem2_necessity_le {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ' := by
  obtain ⟨Λ', hsub, hsep, hs⟩ := lemma5 hτ Λ h
  exact ⟨Λ', hsub, hsep, ofReal_div_pi_le_lowerDensity hs⟩

/-- **Theorem 2, necessity** (§6), as printed (`D⁻(Λ') > τ/π`), assuming Beurling's stability
theorem [B, Thm 4], which the paper quotes. -/
theorem theorem2_necessity_of_beurlingStability (hB : BeurlingStability) {τ : ℝ} (hτ : 0 < τ)
    (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' := by
  obtain ⟨Λ', hsub, hsep, hs⟩ := lemma5 hτ Λ h
  obtain ⟨δ, hδ, hs'⟩ := hB τ hτ Λ' hsep hs
  refine ⟨Λ', hsub, hsep, lt_of_lt_of_le ?_ (ofReal_div_pi_le_lowerDensity hs')⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact div_lt_div_of_pos_right (by linarith) Real.pi_pos

end OCS
