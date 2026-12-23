/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Products.Blaschke
public import OrtegaCerdaSeip.Products.Canonical
public import OrtegaCerdaSeip.Products.BlaschkeAux

/-!
# M06 (Products) — Blaschke products of Carleson sequences

See `blueprint/M06_Products.md`, §1.8–§1.9.

For `Λ ⊆ ℂ⁺` satisfying the two-sided Carleson condition of the paper:
* `sum_poisson_le_of_carleson`: `∑_{w} Im z Im w/|z − w̄|² ≤ 5C` (Poisson bound, dyadic shells);
* `isBlaschkeSeq_of_carleson`: separation + Carleson ⇒ `∑ |Im w|/|w|² < ∞`;
* `isGenusOneData_re_inv_of_carleson`: the paper's `F_A = ∏ (1 − z/λ) e^{z Re(1/λ)}` converges
  (`∑ |λ|⁻² < ∞`, `∑ |Im(1/λ)| < ∞`) for separated Carleson `Λ ∌ 0`;
* `exists_norm_blaschkeProd_ge`: `|B(z)| ≥ c(δ) > 0` when `ρ(z, Λ) ≥ δ`
  (`log(1/ρ) ≤ (1 − ρ²)/(2δ²)` and `1 − ρ² = 4 Im z Im w/|z − w̄|²`);
* with **pseudo-hyperbolic separation** (`IsHypSeparated`) in addition: uniform separation
  `∏_{μ ≠ w} ρ(w, μ) ≥ δ` (`exists_uniformSep`), `2 Im w |B'(w)| ≥ δ`, and
  `|B(z)| ≥ c · inf_w ρ(z, w)`.

The extra hypothesis `IsHypSeparated` follows from the hypotheses of Theorem 1.
`IsSeparated.isHypSeparated` derives it from the paper's separation, with the same `δ`, since
`σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)` (p. 401).  `IsHypSeparated.mono` then restricts it to `Λ ∩ ℂ^±`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-- Pseudo-hyperbolic separation: `ρ(w, w') ≥ δ` for distinct points of `Λ` in the same open
half-plane.  (Points in opposite half-planes have `ρ ≥ 1` anyway, except for the Lean junk value
`ρ(w, w̄) = 0`, which is why they are excluded.) -/
def IsHypSeparated (Λ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, ∀ w' ∈ Λ, w ≠ w' → 0 < w.im * w'.im → δ ≤ pseudoHyp w w'

theorem IsHypSeparated.mono {Λ Λ' : Set ℂ} (h : IsHypSeparated Λ) (hΛ' : Λ' ⊆ Λ) :
    IsHypSeparated Λ' := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun w hw w' hw' hne him ↦ h w (hΛ' hw) w' (hΛ' hw') hne him⟩

/-- `σ`-separation (with `σ(z, w) = |z − w|/(1 + |z − w̄|)`, p. 401) implies pseudo-hyperbolic
separation: `σ(z, w) ≥ δ` gives `|z − w| ≥ δ(1 + |z − w̄|) ≥ δ |z − w̄|`. -/
theorem IsSeparated.isHypSeparated {Λ : Set ℂ} (h : IsSeparated Λ) : IsHypSeparated Λ := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun a ha b hb hab him ↦ ?_⟩
  have h1 := h a ha b hb hab
  have hne : a - conj b ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp only [sub_im, conj_im, zero_im, sub_neg_eq_add] at this
    have hb' : b.im = -a.im := by linarith
    rw [hb'] at him
    nlinarith [sq_nonneg a.im]
  have hD : 0 < ‖a - conj b‖ := norm_pos_iff.2 hne
  unfold sigmaDist at h1
  unfold pseudoHyp
  rw [le_div_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ hD]
  nlinarith

/-- Separation implies pseudo-hyperbolic separation in a horizontal strip.  Now a trivial corollary
of
`IsSeparated.isHypSeparated` (`hA` is unused); prove it as `hsep.isHypSeparated`. -/
theorem isHypSeparated_of_isSeparated_of_abs_im_le {Λ : Set ℂ} (hsep : IsSeparated Λ) :
    IsHypSeparated Λ :=
  hsep.isHypSeparated

/-- `ρ` is invariant under reflection of both arguments. -/
theorem pseudoHyp_conj_conj (a b : ℂ) : pseudoHyp (conj a) (conj b) = pseudoHyp a b := by
  unfold pseudoHyp
  rw [← map_sub, Complex.norm_conj, ← map_sub, Complex.norm_conj]

/-- `|Re z − z| = |Im z|`. -/
theorem norm_ofReal_re_sub (z : ℂ) : ‖(z.re : ℂ) - z‖ = |z.im| := by
  have e : (z.re : ℂ) - z = ((-z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg]

/-- The Carleson condition (in the form of `IsTwoSidedCarlesonSeq`, with a fixed constant) passes
to subsets. -/
theorem carleson_mono {Λ Λ' : Set ℂ} {C : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r)
    (hΛ' : Λ' ⊆ Λ) :
    ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ' ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r :=
  fun x r hr ↦ (tsum_mono_subtype (fun w : ℂ ↦ ENNReal.ofReal |w.im|)
    (inter_subset_inter_left _ hΛ')).trans (hC x r hr)

/-! ## Reflection invariance -/

theorem isSeparated_image_conj {Λ : Set ℂ} (h : IsSeparated Λ) : IsSeparated (conj '' Λ) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hab' : a ≠ b := fun e ↦ hab (e ▸ rfl)
  have h1 := h a ha b hb hab'
  have e1 : ‖conj a - conj b‖ = ‖a - b‖ := by rw [← map_sub, Complex.norm_conj]
  have e2 : ‖conj a - conj (conj b)‖ = ‖a - conj b‖ := by rw [← map_sub, Complex.norm_conj]
  simp only [sigmaDist, e1, e2] at h1 ⊢
  exact h1

theorem isTwoSidedCarlesonSeq_image_conj {Λ : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) :
    IsTwoSidedCarlesonSeq (conj '' Λ) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun x r hr ↦ ?_⟩
  have e : conj '' Λ ∩ ball (x : ℂ) r = conj '' (Λ ∩ ball (x : ℂ) r) := by
    rw [← Set.image_inter_preimage, preimage_conj_ball_ofReal]
  rw [e, tsum_image (fun w : ℂ ↦ ENNReal.ofReal |w.im|) (starRingEnd ℂ).injective.injOn]
  simp only [conj_im, abs_neg]
  exact hC x r hr

theorem isHypSeparated_image_conj {Λ : Set ℂ} (h : IsHypSeparated Λ) :
    IsHypSeparated (conj '' Λ) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab him
  have hab' : a ≠ b := fun e ↦ hab (e ▸ rfl)
  simp only [conj_im, neg_mul_neg] at him
  rw [pseudoHyp_conj_conj]
  exact h a ha b hb hab' him

theorem isTwoSidedCarlesonSeq_mono {Λ Λ' : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) (hΛ' : Λ' ⊆ Λ) :
    IsTwoSidedCarlesonSeq Λ' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun x r hr ↦ (tsum_mono_subtype (fun w : ℂ ↦ ENNReal.ofReal |w.im|)
    (inter_subset_inter_left _ hΛ')).trans (hC x r hr)⟩

/-! ## The Poisson bound and the Blaschke condition -/

/-- **Poisson bound for Carleson sequences.**  If `∑_{w ∈ Λ ∩ D(x,r)} |Im w| ≤ C r` for all discs
centred on `ℝ`, then `∑_{w ∈ Λ} Im z · Im w / |z − w̄|² ≤ 5C` for every `z ∈ ℂ⁺`. -/
theorem sum_poisson_le_of_carleson {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) {C : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r)
    {z : ℂ} (hz : 0 < z.im) :
    ∑' w : Λ, ENNReal.ofReal (z.im * (w : ℂ).im / ‖z - conj (w : ℂ)‖ ^ 2) ≤ 5 * C := by
  have h := tsum_abs_im_mul_poisson_le hC z.re hz
  refine le_trans (tsum_le_tsum fun w ↦ ?_) (h.trans ?_)
  · have hw := hup w w.property
    rw [abs_of_pos hw, ← ENNReal.ofReal_mul hw.le]
    apply ENNReal.ofReal_le_ofReal
    have : 0 < ‖z - conj (w : ℂ)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (sub_conj_ne_zero_of_im_pos hz hw.le)) 2
    have hD' : 0 < ‖(w : ℂ) - (z.re : ℂ)‖ ^ 2 + z.im ^ 2 := by positivity
    have hcmp : ‖(w : ℂ) - (z.re : ℂ)‖ ^ 2 + z.im ^ 2 ≤ ‖z - conj (w : ℂ)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, conj_re, conj_im,
        ofReal_re, ofReal_im]
      nlinarith
    rw [mul_div_assoc', mul_comm (w : ℂ).im z.im]
    exact div_le_div_of_nonneg_left (by positivity) hD' hcmp
  · gcongr
    norm_num

/-- Separation and the two-sided Carleson condition give the convergence condition of
`blaschkeProd` (for `Λ ∩ ℝ = ∅`). -/
theorem isBlaschkeSeq_of_carleson {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hreal : ∀ w ∈ Λ, w.im ≠ 0) : IsBlaschkeSeq Λ := by
  refine ⟨hreal, summable_of_norm_le_of_one_le_norm hsep hC fun w hw ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc |(w : ℂ).im| / ‖(w : ℂ)‖ ^ 2 ≤ (1 + |(w : ℂ).im|) / ‖(w : ℂ)‖ ^ 2 := by
        gcongr
        linarith
    _ ≤ 2 * ((1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1)) :=
        div_sq_le_two_mul_div (by positivity) hw

/-- Separation and the two-sided Carleson condition make `F_A = ∏_{λ ∈ Λ} (1 − z/λ) e^{z Re(1/λ)}`
(p. 407) a convergent genus-one product: `∑ |λ|⁻² < ∞` and `∑ |Re(1/λ) − 1/λ| = ∑ |Im λ|/|λ|² < ∞`.
-/
theorem isGenusOneData_re_inv_of_carleson {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (h0 : (0 : ℂ) ∉ Λ) :
    IsGenusOneData Λ (fun w ↦ ((w⁻¹).re : ℂ)) := by
  refine ⟨h0, summable_of_norm_le_of_one_le_norm hsep hC fun w hw ↦ ?_,
    summable_of_norm_le_of_one_le_norm hsep hC fun w hw ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, ← one_div]
    calc 1 / ‖(w : ℂ)‖ ^ 2 ≤ (1 + |(w : ℂ).im|) / ‖(w : ℂ)‖ ^ 2 := by
          gcongr
          linarith [abs_nonneg (w : ℂ).im]
      _ ≤ 2 * ((1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1)) :=
          div_sq_le_two_mul_div (by positivity) hw
  · rw [norm_norm, norm_ofReal_re_sub, inv_im, abs_div, abs_neg, abs_of_nonneg (normSq_nonneg _),
      ← Complex.sq_norm]
    calc |(w : ℂ).im| / ‖(w : ℂ)‖ ^ 2 ≤ (1 + |(w : ℂ).im|) / ‖(w : ℂ)‖ ^ 2 := by
          gcongr
          linarith
      _ ≤ 2 * ((1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1)) :=
          div_sq_le_two_mul_div (by positivity) hw

/-! ## Lower bounds for `|B|` -/

/-- **Lower bound for `|B|`, explicit constant.**  If `Λ ⊆ ℂ⁺` is Carleson with constant `C` and
`ρ(z, w) ≥ δ` for all `w ∈ Λ`, then `|B(z)| ≥ exp(−10C/δ²)`. -/
theorem norm_blaschkeProd_ge_of_carleson {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {C : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) (hzΛ : ∀ w ∈ Λ, δ ≤ pseudoHyp z w) :
    Real.exp (-(10 * C / δ ^ 2)) ≤ ‖blaschkeProd Λ z‖ := by
  have hnot : z ∉ Λ := by
    intro h
    have := hzΛ z h
    simp [pseudoHyp] at this
    linarith
  set P : Λ → ℝ := fun w ↦ z.im * (w : ℂ).im / ‖z - conj (w : ℂ)‖ ^ 2 with hPdef
  have hP0 : ∀ w, 0 ≤ P w := fun w ↦ by
    have := hup w w.property
    positivity
  have hpois := sum_poisson_le_of_carleson hup hC hz
  have hfin : ∑' w : Λ, ENNReal.ofReal (P w) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top).ne hpois
  have hPs : Summable P :=
    (ENNReal.summable_toReal hfin).congr fun w ↦ ENNReal.toReal_ofReal (hP0 w)
  have hPle : ∑' w, P w ≤ 5 * C := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hP0 hPs] at hpois
    have : (5 : ℝ≥0∞) * C = ENNReal.ofReal (5 * C) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
      norm_num
    rw [this] at hpois
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hpois
  have hlog := hasSum_log_pseudoHyp hup hB hz hnot
  have hterm : ∀ w : Λ, -Real.log (pseudoHyp z w) ≤ 2 / δ ^ 2 * P w := by
    intro w
    have h1 := neg_log_le_one_sub_sq_div hδ (hzΛ w w.property)
      (pseudoHyp_lt_one hz (hup w w.property)).le
    rw [one_sub_pseudoHyp_sq hz (hup w w.property)] at h1
    calc -Real.log (pseudoHyp z w) ≤ 4 * z.im * (w : ℂ).im / ‖z - conj (w : ℂ)‖ ^ 2 /
          (2 * δ ^ 2) := h1
      _ = 2 / δ ^ 2 * P w := by
          simp only [hPdef]
          field_simp
          ring
  have hle := hasSum_le hterm hlog.neg (hPs.mul_left (2 / δ ^ 2)).hasSum
  rw [tsum_mul_left] at hle
  have hB0 : 0 < ‖blaschkeProd Λ z‖ :=
    norm_pos_iff.2 fun h ↦ hnot ((blaschkeProd_eq_zero_iff hup hB hz).1 h)
  rw [← Real.exp_log hB0]
  apply Real.exp_le_exp.2
  have : 2 / δ ^ 2 * ∑' w, P w ≤ 2 / δ ^ 2 * (5 * C) :=
    mul_le_mul_of_nonneg_left hPle (by positivity)
  have e : 2 / δ ^ 2 * (5 * (C : ℝ)) = 10 * C / δ ^ 2 := by ring
  linarith

/-- **`|B|` is bounded below away from its zeros.**  For `Λ ⊆ ℂ⁺` Carleson and `δ > 0` there is
`c > 0` with `|B(z)| ≥ c` whenever `ρ(z, w) ≥ δ` for all `w ∈ Λ`. -/
theorem exists_norm_blaschkeProd_ge {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 < z.im → (∀ w ∈ Λ, δ ≤ pseudoHyp z w) →
      c ≤ ‖blaschkeProd Λ z‖ := by
  obtain ⟨C, hC'⟩ := hC
  exact ⟨Real.exp (-(10 * C / δ ^ 2)), Real.exp_pos _,
    fun z hz h ↦ norm_blaschkeProd_ge_of_carleson hup hB hC' hδ hz h⟩

/-- **Uniform separation** (Carleson): `∏_{μ ∈ Λ, μ ≠ w} ρ(w, μ) ≥ δ` for all `w ∈ Λ`. -/
theorem exists_uniformSep {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, δ ≤ ‖blaschkeProd (Λ \ {w}) w‖ := by
  obtain ⟨C, hC'⟩ := hC
  obtain ⟨δ, hδ, hsep⟩ := hhyp
  refine ⟨Real.exp (-(10 * C / δ ^ 2)), Real.exp_pos _, fun w hw ↦ ?_⟩
  exact norm_blaschkeProd_ge_of_carleson (fun v hv ↦ hup v (mem_of_mem_sdiff hv))
    (hB.mono sdiff_subset)
    (carleson_mono hC' sdiff_subset) hδ (hup w hw) fun μ hμ ↦
      hsep w hw μ hμ.1 (fun e ↦ hμ.2 e.symm) (mul_pos (hup w hw) (hup μ hμ.1))

/-- `2 Im w |B'(w)| ≥ δ` on `Λ`. -/
theorem exists_two_mul_im_mul_norm_deriv_ge {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, δ ≤ 2 * w.im * ‖deriv (blaschkeProd Λ) w‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_uniformSep hup hB hC hhyp
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  rw [two_mul_im_mul_norm_deriv_blaschkeProd hup hB hw]
  exact h w hw

/-- `|B(z)| ≥ c · inf_{w ∈ Λ} ρ(z, w)` in `ℂ⁺` (the infimum is `0` for empty `Λ`). -/
theorem exists_norm_blaschkeProd_ge_mul_iInf {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 < z.im → c * (⨅ w : Λ, pseudoHyp z w) ≤ ‖blaschkeProd Λ z‖ := by
  obtain ⟨C, hC'⟩ := hC
  obtain ⟨δ, hδ, hsep⟩ := hhyp
  have hδ3 : 0 < δ / 3 := by positivity
  refine ⟨Real.exp (-(10 * C / (δ / 3) ^ 2)), Real.exp_pos _, fun z hz ↦ ?_⟩
  set c := Real.exp (-(10 * C / (δ / 3) ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hbdd : BddBelow (Set.range fun w : Λ ↦ pseudoHyp z w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact pseudoHyp_nonneg _ _⟩
  by_cases hall : ∀ w ∈ Λ, δ / 3 ≤ pseudoHyp z w
  · have h1 := norm_blaschkeProd_ge_of_carleson hup hB hC' hδ3 hz hall
    have h2 : (⨅ w : Λ, pseudoHyp z w) ≤ 1 := by
      rcases isEmpty_or_nonempty Λ with hΛ | hne
      · rw [Real.iInf_of_isEmpty]
        exact zero_le_one
      · obtain ⟨w⟩ := hne
        exact (ciInf_le hbdd w).trans (pseudoHyp_lt_one hz (hup w w.property)).le
    calc c * (⨅ w : Λ, pseudoHyp z w) ≤ c * 1 := mul_le_mul_of_nonneg_left h2 hc0.le
      _ = c := mul_one c
      _ ≤ _ := h1
  · push Not at hall
    obtain ⟨w, hw, hzw⟩ := hall
    have hrest : ∀ μ ∈ Λ \ {w}, δ / 3 ≤ pseudoHyp z μ := by
      intro μ hμ
      have h1 := hsep w hw μ hμ.1 (fun e ↦ hμ.2 e.symm) (mul_pos (hup w hw) (hup μ hμ.1))
      have h2 := pseudoHyp_triangle (hup w hw) hz (hup μ hμ.1)
      rw [pseudoHyp_comm w z] at h2
      linarith
    have h1 := norm_blaschkeProd_ge_of_carleson (fun v hv ↦ hup v (mem_of_mem_sdiff hv))
      (hB.mono sdiff_subset)
      (carleson_mono hC' sdiff_subset) hδ3 hz hrest
    rw [blaschkeProd_eq_mul hup hB hw hz, norm_mul,
      norm_blaschkeFactor (ne_zero_of_im_pos (hup w hw))]
    calc c * (⨅ w : Λ, pseudoHyp z w) ≤ c * pseudoHyp z w :=
          mul_le_mul_of_nonneg_left (ciInf_le hbdd ⟨w, hw⟩) hc0.le
      _ ≤ ‖blaschkeProd (Λ \ {w}) z‖ * pseudoHyp z w :=
          mul_le_mul_of_nonneg_right h1 (pseudoHyp_nonneg _ _)
      _ = _ := mul_comm _ _

end OCS
