/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Defs

/-!
# M06 (Products) — Blaschke products in a half-plane

See `blueprint/M06_Products.md`, §1.5–§1.7.

* `pseudoHyp z w = |z − w|/|z − w̄|`, the pseudo-hyperbolic distance `ρ` of `ℂ⁺` (and of `ℂ⁻`).
* `blaschkeFactor w z = (w̄/w)·(z − w)/(z − w̄)`, normalised by `b_w(0) = 1` as on p. 411 of the
  paper.  The same formula serves both half-planes: `|b_w| < 1` on the side of `w`.
* `blaschkeProd Λ = ∏_{w ∈ Λ} b_w` (unconditional `tprod`), under the convergence condition
  `IsBlaschkeSeq Λ`: `Λ ∩ ℝ = ∅` and `∑ |Im w|/|w|² < ∞`.  For `Λ ⊆ ℂ⁺` it is holomorphic in
  `ℂ⁺`, `|B| ≤ 1`, `|B| = 1` on `ℝ`, zeros exactly `Λ` (simple), `|B(z)| = ∏ ρ(z, w)`.
  The lower half-plane is obtained by reflection (`blaschkeProd_image_conj`).
* `finBlaschke s` for a `Finset`, and the division lemma `norm_le_mul_norm_finBlaschke`
  (`|f| ≤ ‖f‖_∞ |B_s|` if `f ∈ H^∞(ℂ⁺)` vanishes on `s`), used by the necessity part (M10).

The estimates that need the Carleson condition are in `Products/BlaschkeCarleson.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-- `|w|² = (Re w)² + (Im w)²`. -/
theorem norm_sq_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `|z − w|² = (Re z − Re w)² + (Im z − Im w)²`. -/
theorem norm_sub_sq_eq (z w : ℂ) : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [norm_sq_eq_re_im]
  simp

/-! ## The pseudo-hyperbolic distance -/

/-- The pseudo-hyperbolic distance `ρ(z, w) = |z − w|/|z − w̄|` (`= 0` at `z = w̄` by the Lean
convention `x/0 = 0`). -/
def pseudoHyp (z w : ℂ) : ℝ :=
  ‖z - w‖ / ‖z - conj w‖

/-- `|z − w̄|² − |z − w|² = 4 Im z Im w`. -/
theorem sq_norm_sub_conj_sub_sq_norm_sub (z w : ℂ) :
    ‖z - conj w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * z.im * w.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, conj_re, sub_im, conj_im]
  ring

/-- `z − w̄ ≠ 0` if `Im z > 0` and `Im w ≥ 0`. -/
theorem sub_conj_ne_zero_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) : z - conj w ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, conj_im, zero_im] at this
  linarith

/-- `z − w̄ ≠ 0` if `Im z ≥ 0` and `Im w > 0`. -/
theorem sub_conj_ne_zero_of_im_pos' {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 < w.im) : z - conj w ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, conj_im, zero_im] at this
  linarith

/-- `1 − ρ(z,w)² = 4 Im z Im w / |z − w̄|²` (auxiliary form, `Im w ≥ 0`). -/
theorem one_sub_pseudoHyp_sq_aux {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    1 - pseudoHyp z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
  have hne : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw
  have : 0 < ‖z - conj w‖ := norm_pos_iff.2 hne
  have hid := sq_norm_sub_conj_sub_sq_norm_sub z w
  unfold pseudoHyp
  rw [div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

theorem pseudoHyp_comm (z w : ℂ) : pseudoHyp z w = pseudoHyp w z := by
  unfold pseudoHyp
  rw [norm_sub_rev z w, ← Complex.norm_conj (z - conj w), map_sub, Complex.conj_conj,
    norm_sub_rev (conj z) w]

theorem pseudoHyp_nonneg (z w : ℂ) : 0 ≤ pseudoHyp z w := by
  unfold pseudoHyp
  positivity

/-- `ρ < 1` for two points of the upper half-plane. -/
theorem pseudoHyp_lt_one {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : pseudoHyp z w < 1 := by
  have h := one_sub_pseudoHyp_sq_aux hz hw.le
  have hpos : 0 < 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
    have : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw.le
    positivity
  nlinarith [pseudoHyp_nonneg z w]

/-- `ρ ≥ 1` for points in opposite closed half-planes (`z ≠ w`, `z ≠ w̄`). -/
theorem one_le_pseudoHyp {z w : ℂ} (hzw : z.im * w.im ≤ 0) (hne' : z ≠ conj w) :
    1 ≤ pseudoHyp z w := by
  have hd : 0 < ‖z - conj w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
  have hid := sq_norm_sub_conj_sub_sq_norm_sub z w
  have hle : ‖z - conj w‖ ≤ ‖z - w‖ := by
    have : ‖z - conj w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hd.le (norm_nonneg _) two_ne_zero).1 this
  exact (one_le_div hd).2 hle

/-- `1 − ρ(z,w)² = 4 Im z Im w / |z − w̄|²` in the upper half-plane. -/
theorem one_sub_pseudoHyp_sq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    1 - pseudoHyp z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
  exact one_sub_pseudoHyp_sq_aux hz hw.le

/-- The disc inequality behind the triangle inequality for `ρ`: for `|α|, |γ| ≤ 1`,
`|α − γ| ≤ (|α| + |γ|) |1 − γ̄α|` (from `|1 − γ̄α|² − |α − γ|² = (1 − |α|²)(1 − |γ|²)`). -/
theorem norm_sub_le_mul_norm_one_sub {α γ : ℂ} (hα : ‖α‖ ≤ 1) (hγ : ‖γ‖ ≤ 1) :
    ‖α - γ‖ ≤ (‖α‖ + ‖γ‖) * ‖1 - conj γ * α‖ := by
  have hDN : ‖1 - conj γ * α‖ ^ 2 - ‖α - γ‖ ^ 2 = (1 - ‖α‖ ^ 2) * (1 - ‖γ‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
      conj_im, one_re, one_im]
    ring
  set N := ‖α - γ‖ ^ 2 with hNdef
  set D := ‖1 - conj γ * α‖ ^ 2
  set a := ‖α‖
  set b := ‖γ‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hN0 : 0 ≤ N := by positivity
  have hN : N ≤ (a + b) ^ 2 := by
    have := norm_sub_le α γ
    have h0 := norm_nonneg (α - γ)
    rw [hNdef]
    nlinarith
  have h1 : 0 ≤ (D - N) * ((a + b) ^ 2 - N) := by
    apply mul_nonneg
    · rw [hDN]
      apply mul_nonneg <;> nlinarith
    · linarith
  have h2 : 0 ≤ N * ((1 + a * b) ^ 2 - 1) := by
    apply mul_nonneg hN0
    nlinarith [mul_nonneg ha0 hb0]
  have key : N ≤ (a + b) ^ 2 * D := by nlinarith
  have : ‖α - γ‖ ^ 2 ≤ ((a + b) * ‖1 - conj γ * α‖) ^ 2 := by rw [mul_pow]; exact key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-- The triangle inequality for `ρ` in the upper half-plane. -/
theorem pseudoHyp_triangle {z w v : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hv : 0 < v.im) :
    pseudoHyp z v ≤ pseudoHyp z w + pseudoHyp w v := by
  have hzw : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw.le
  have hvw : v - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hv hw.le
  have hzv : z - conj v ≠ 0 := sub_conj_ne_zero_of_im_pos hz hv.le
  have hww : w - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hw hw.le
  have hvw' : conj v - w ≠ 0 := by
    intro h; apply hvw; rw [← map_eq_zero (starRingEnd ℂ)]; simpa using h
  have hvz' : conj v - z ≠ 0 := by
    intro h; apply hzv; rw [← neg_eq_zero, neg_sub]; exact h
  set α := (z - w) / (z - conj w)
  set γ := (v - w) / (v - conj w)
  have hα : ‖α‖ = pseudoHyp z w := by simp only [α, pseudoHyp, norm_div]
  have hγ : ‖γ‖ = pseudoHyp w v := by
    rw [pseudoHyp_comm]; simp only [γ, pseudoHyp, norm_div]
  have e1 : α - γ = (z - v) * (w - conj w) / ((z - conj w) * (v - conj w)) := by
    simp only [α, γ]; field_simp; ring
  have e2 : 1 - conj γ * α = (conj v - z) * (w - conj w) / ((conj v - w) * (z - conj w)) := by
    simp only [α, γ, map_div₀, map_sub, conj_conj]; field_simp; ring
  have n1 : ‖conj v - w‖ = ‖v - conj w‖ := by
    rw [← Complex.norm_conj]; simp
  have n2 : ‖conj v - z‖ = ‖z - conj v‖ := norm_sub_rev _ _
  have hpos : 0 < ‖1 - conj γ * α‖ := by
    rw [e2]
    exact norm_pos_iff.2 (div_ne_zero (mul_ne_zero hvz' hww) (mul_ne_zero hvw' hzw))
  have hρ : pseudoHyp z v = ‖α - γ‖ / ‖1 - conj γ * α‖ := by
    rw [e1, e2, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, n1, n2]
    unfold pseudoHyp
    have : ‖w - conj w‖ ≠ 0 := norm_ne_zero_iff.2 hww
    have : ‖z - conj w‖ ≠ 0 := norm_ne_zero_iff.2 hzw
    have : ‖v - conj w‖ ≠ 0 := norm_ne_zero_iff.2 hvw
    have : ‖z - conj v‖ ≠ 0 := norm_ne_zero_iff.2 hzv
    field_simp
  have hle := norm_sub_le_mul_norm_one_sub (α := α) (γ := γ)
    (by rw [hα]; exact (pseudoHyp_lt_one hz hw).le)
    (by rw [hγ]; exact (pseudoHyp_lt_one hw hv).le)
  rw [hρ, div_le_iff₀ hpos, ← hα, ← hγ]
  exact hle

/-- `log(1/ρ) ≤ (1 − ρ²)/(2δ²)` for `δ ≤ ρ ≤ 1`. -/
theorem neg_log_le_one_sub_sq_div {ρ δ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) :
    -Real.log ρ ≤ (1 - ρ ^ 2) / (2 * δ ^ 2) := by
  have hρ0 : 0 < ρ := hδ.trans_le hρ
  have h1 := Real.one_sub_inv_le_log_of_pos (pow_pos hρ0 2)
  rw [Real.log_pow] at h1
  push_cast at h1
  have : 0 < ρ ^ 2 := by positivity
  calc -Real.log ρ ≤ ((ρ ^ 2)⁻¹ - 1) / 2 := by linarith
    _ = (1 - ρ ^ 2) / (2 * ρ ^ 2) := by field_simp
    _ ≤ (1 - ρ ^ 2) / (2 * δ ^ 2) := by
        apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
        nlinarith

/-- Euclidean separation gives `ρ`-separation in a horizontal strip. -/
theorem pseudoHyp_ge_of_norm_sub_ge {z w : ℂ} {d A : ℝ} (hd : 0 < d) (hzw : d ≤ ‖z - w‖)
    (hne : z ≠ conj w) (hA : |w.im| ≤ A) (hA0 : 0 ≤ A) : d / (d + 2 * A) ≤ pseudoHyp z w := by
  have hD : 0 < ‖z - conj w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hconj : ‖w - conj w‖ = 2 * |w.im| := by
    rw [sub_conj, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_mul, abs_two]
  have htri : ‖z - conj w‖ ≤ ‖z - w‖ + 2 * A := by
    calc ‖z - conj w‖ = ‖(z - w) + (w - conj w)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - conj w‖ := norm_add_le _ _
      _ ≤ ‖z - w‖ + 2 * A := by rw [hconj]; linarith
  unfold pseudoHyp
  rw [div_le_div_iff₀ (by positivity) hD]
  nlinarith

/-! ## Blaschke factors -/

/-- The Blaschke factor `b_w(z) = (w̄/w)·(z − w)/(z − w̄)`, with `b_w(0) = 1` (p. 411). -/
def blaschkeFactor (w z : ℂ) : ℂ :=
  conj w / w * ((z - w) / (z - conj w))

theorem norm_blaschkeFactor {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    ‖blaschkeFactor w z‖ = pseudoHyp z w := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [blaschkeFactor, pseudoHyp, norm_mul, norm_div, Complex.norm_conj, div_self hw',
    one_mul]

theorem blaschkeFactor_eq_zero_iff {w z : ℂ} (hw : w.im ≠ 0) (hz : z ≠ conj w) :
    blaschkeFactor w z = 0 ↔ z = w := by
  have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
  have hcw : conj w ≠ 0 := (map_ne_zero _).2 hw0
  have hz' : z - conj w ≠ 0 := sub_ne_zero.2 hz
  simp only [blaschkeFactor, mul_eq_zero, div_eq_zero_iff, hcw, hw0, hz', sub_eq_zero,
    false_or, or_false]

/-- `|1 − b_w(z)| = 2|Im w||z| / (|w||z − w̄|)`: the convergence estimate. -/
theorem norm_one_sub_blaschkeFactor {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ conj w) :
    ‖1 - blaschkeFactor w z‖ = 2 * |w.im| * ‖z‖ / (‖w‖ * ‖z - conj w‖) := by
  have hz' : z - conj w ≠ 0 := sub_ne_zero.2 hz
  have e : 1 - blaschkeFactor w z = z * (w - conj w) / (w * (z - conj w)) := by
    unfold blaschkeFactor
    field_simp
    ring
  have hconj : ‖w - conj w‖ = 2 * |w.im| := by
    rw [sub_conj, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_mul, abs_two]
  rw [e, norm_div, norm_mul, norm_mul, hconj]
  ring

theorem hasDerivAt_blaschkeFactor_self {w : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt (blaschkeFactor w) (conj w / w / (w - conj w)) w := by
  have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
  have hd : w - conj w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [sub_im, conj_im, zero_im, sub_neg_eq_add] at this
    exact hw (by linarith)
  have h1 : HasDerivAt (fun z ↦ z - w) 1 w := (hasDerivAt_id w).sub_const w
  have h2 : HasDerivAt (fun z ↦ z - conj w) 1 w := (hasDerivAt_id w).sub_const _
  have h3 := (h1.div h2 hd).const_mul (conj w / w)
  have e : (conj w / w * ((1 * (w - conj w) - (w - w) * 1) / (w - conj w) ^ 2)) =
      conj w / w / (w - conj w) := by
    field_simp
    ring
  rw [e] at h3
  exact h3

/-- Reflection: `b_{w̄}(z) = conj (b_w(z̄))` (for all `w, z`, junk values included). -/
theorem blaschkeFactor_conj (w z : ℂ) :
    blaschkeFactor (conj w) z = conj (blaschkeFactor w (conj z)) := by
  simp only [blaschkeFactor, map_mul, map_div₀, map_sub, conj_conj]

theorem differentiableAt_blaschkeFactor {w z : ℂ} (hz : z ≠ conj w) :
    DifferentiableAt ℂ (blaschkeFactor w) z := by
  change DifferentiableAt ℂ (fun z ↦ conj w / w * ((z - w) / (z - conj w))) z
  exact ((differentiableAt_id.sub_const w).div (differentiableAt_id.sub_const _)
    (sub_ne_zero.2 hz)).const_mul _

theorem ne_conj_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) : z ≠ conj w :=
  sub_ne_zero.1 (sub_conj_ne_zero_of_im_pos hz hw)

theorem ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := fun h ↦ by simp [h] at hw

theorem isOpen_upperHalf : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

/-- The uniform estimate behind the convergence of Blaschke products: for `Im z ≥ η > 0` and
`|z| ≤ R`, `|1 − b_w(z)| ≤ 2R(R + η)/η · Im w/|w|²`. -/
theorem norm_one_sub_blaschkeFactor_le {w z : ℂ} (hw : 0 < w.im) {η R : ℝ} (hη : 0 < η)
    (hz : η ≤ z.im) (hR : ‖z‖ ≤ R) :
    ‖1 - blaschkeFactor w z‖ ≤ 2 * R * (R + η) / η * (w.im / ‖w‖ ^ 2) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hzw : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos (hη.trans_le hz) hw.le
  have : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have : 0 < ‖z - conj w‖ := norm_pos_iff.2 hzw
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hR
  have hD1 : η ≤ ‖z - conj w‖ := by
    calc η ≤ z.im + w.im := by linarith
      _ = (z - conj w).im := by simp
      _ ≤ |(z - conj w).im| := le_abs_self _
      _ ≤ ‖z - conj w‖ := Complex.abs_im_le_norm _
  have hD2 : ‖w‖ - R ≤ ‖z - conj w‖ := by
    have := norm_sub_norm_le (conj w) z
    rw [Complex.norm_conj, norm_sub_rev] at this
    linarith
  have hkey : η * ‖w‖ ≤ ‖z - conj w‖ * (R + η) := by
    nlinarith [mul_le_mul_of_nonneg_right hD1 hR0, mul_le_mul_of_nonneg_right hD2 hη.le]
  rw [norm_one_sub_blaschkeFactor hw0 (sub_ne_zero.1 hzw), abs_of_pos hw,
    div_le_iff₀ (by positivity)]
  have e : 2 * R * (R + η) / η * (w.im / ‖w‖ ^ 2) * (‖w‖ * ‖z - conj w‖) =
      2 * R * w.im * (‖z - conj w‖ * (R + η)) / (η * ‖w‖) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  calc 2 * w.im * ‖z‖ * (η * ‖w‖) ≤ 2 * w.im * R * (η * ‖w‖) := by gcongr
    _ ≤ 2 * R * w.im * (‖z - conj w‖ * (R + η)) := by
        nlinarith [mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 2 * R * w.im)]

/-! ## Infinite Blaschke products -/

/-- The convergence condition: no real points, and `∑_{w ∈ Λ} |Im w|/|w|² < ∞`.  (For `Λ`
without accumulation at `0`, e.g. separated `Λ`, this is the Blaschke condition
`∑ |Im w|/(1 + |w|²) < ∞`.) -/
def IsBlaschkeSeq (Λ : Set ℂ) : Prop :=
  (∀ w ∈ Λ, w.im ≠ 0) ∧ Summable fun w : Λ ↦ |(w : ℂ).im| / ‖(w : ℂ)‖ ^ 2

theorem IsBlaschkeSeq.mono {Λ Λ' : Set ℂ} (h : IsBlaschkeSeq Λ) (hΛ' : Λ' ⊆ Λ) :
    IsBlaschkeSeq Λ' := by
  refine ⟨fun w hw ↦ h.1 w (hΛ' hw), ?_⟩
  have := h.2.comp_injective (Set.inclusion_injective hΛ')
  exact this

/-- `conj` commutes with unconditional products (junk value `1` included). -/
theorem tprod_conj {ι : Type*} (f : ι → ℂ) : ∏' i, conj (f i) = conj (∏' i, f i) := by
  by_cases hf : Multipliable f
  · have := hf.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
    exact this.tprod_eq
  · have h : ¬ Multipliable fun i ↦ conj (f i) := by
      intro h
      apply hf
      have := h.map (starRingEnd ℂ) Complex.continuous_conj
      simpa [Function.comp_def] using this
    rw [tprod_eq_one_of_not_multipliable hf, tprod_eq_one_of_not_multipliable h, map_one]

theorem image_conj_image_conj (Λ : Set ℂ) : conj '' (conj '' Λ) = Λ := by
  rw [Set.image_image]
  simp

theorem IsBlaschkeSeq.image_conj {Λ : Set ℂ} (h : IsBlaschkeSeq Λ) :
    IsBlaschkeSeq (conj '' Λ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    simpa using h.1 w hw
  · let e : Λ ≃ (conj '' Λ : Set ℂ) :=
      Equiv.Set.image (starRingEnd ℂ) Λ (starRingEnd ℂ).injective
    rw [← e.summable_iff]
    refine h.2.congr fun w ↦ ?_
    change |(w : ℂ).im| / ‖(w : ℂ)‖ ^ 2 = |(conj (w : ℂ)).im| / ‖conj (w : ℂ)‖ ^ 2
    rw [conj_im, abs_neg, Complex.norm_conj]

/-- Pointwise summability of `|b_w(z) − 1|` in the upper half-plane. -/
theorem summable_norm_blaschkeFactor_sub_one {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun w : Λ ↦ ‖blaschkeFactor w z - 1‖ := by
  have hsum : Summable fun w : Λ ↦
      2 * ‖z‖ * (‖z‖ + z.im) / z.im * ((w : ℂ).im / ‖(w : ℂ)‖ ^ 2) := by
    refine (hB.2.mul_left (2 * ‖z‖ * (‖z‖ + z.im) / z.im)).congr fun w ↦ ?_
    rw [abs_of_pos (hup w w.property)]
  refine hsum.of_nonneg_of_le (fun w ↦ norm_nonneg _) fun w ↦ ?_
  rw [norm_sub_rev]
  exact norm_one_sub_blaschkeFactor_le (hup w w.property) hz le_rfl le_rfl

/-- The Blaschke product `B_Λ(z) = ∏_{w ∈ Λ} b_w(z)`. -/
def blaschkeProd (Λ : Set ℂ) (z : ℂ) : ℂ :=
  ∏' w : Λ, blaschkeFactor w z

/-- Reflection: `B_{Λ̄}(z) = conj B_Λ(z̄)`.  This transfers every statement below to the lower
half-plane. -/
theorem blaschkeProd_image_conj (Λ : Set ℂ) (z : ℂ) :
    blaschkeProd (conj '' Λ) z = conj (blaschkeProd Λ (conj z)) := by
  unfold blaschkeProd
  let e : Λ ≃ (conj '' Λ : Set ℂ) :=
    Equiv.Set.image (starRingEnd ℂ) Λ (starRingEnd ℂ).injective
  rw [← e.tprod_eq]
  have h1 : ∀ c : Λ, blaschkeFactor ((e c : ℂ)) z = conj (blaschkeFactor c (conj z)) := by
    intro c
    change blaschkeFactor (conj (c : ℂ)) z = _
    exact blaschkeFactor_conj _ _
  simp_rw [h1]
  exact tprod_conj _

/-- Locally uniform convergence in the upper half-plane. -/
theorem hasProdLocallyUniformlyOn_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) :
    HasProdLocallyUniformlyOn (fun (w : Λ) (z : ℂ) ↦ blaschkeFactor w z) (blaschkeProd Λ)
      {z | 0 < z.im} := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_upperHalf fun K hK hKc ↦ ?_
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ z ∈ K, η ≤ z.im := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne Complex.continuous_im.continuousOn
    exact ⟨z₀.im, hK hz₀, fun z hz ↦ hmin hz⟩
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  have hsum : Summable fun w : Λ ↦ 2 * R * (R + η) / η * ((w : ℂ).im / ‖(w : ℂ)‖ ^ 2) := by
    refine (hB.2.mul_left (2 * R * (R + η) / η)).congr fun w ↦ ?_
    rw [abs_of_pos (hup w w.property)]
  have h := hsum.hasProdUniformlyOn_one_add (f := fun (w : Λ) z ↦ blaschkeFactor w z - 1) hKc
    (Eventually.of_forall fun w z hz ↦ by
      rw [norm_sub_rev]
      exact norm_one_sub_blaschkeFactor_le (hup w w.property) hη (hηK z hz) (hR z hz))
    (fun w ↦ ContinuousOn.sub (fun z hz ↦ (differentiableAt_blaschkeFactor
      (ne_conj_of_im_pos (hK hz) (hup w w.property).le)).continuousAt.continuousWithinAt)
      continuousOn_const)
  simp only [add_sub_cancel] at h
  exact h

theorem multipliable_blaschkeFactor {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : Multipliable fun w : Λ ↦ blaschkeFactor w z := by
  exact ((hasProdLocallyUniformlyOn_blaschkeProd hup hB).hasProd hz).multipliable

theorem differentiableOn_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) : DifferentiableOn ℂ (blaschkeProd Λ) {z | 0 < z.im} := by
  refine (hasProdLocallyUniformlyOn_blaschkeProd hup hB).differentiableOn
    (Eventually.of_forall fun u ↦ ?_) isOpen_upperHalf
  intro z hz
  exact (DifferentiableAt.fun_finsetProd fun (w : Λ) _ ↦ differentiableAt_blaschkeFactor
    (ne_conj_of_im_pos hz (hup w w.property).le)).differentiableWithinAt

/-- `|B(z)| = ∏_{w ∈ Λ} ρ(z, w)` in the upper half-plane. -/
theorem hasProd_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ) {z : ℂ}
    (hz : 0 < z.im) : HasProd (fun w : Λ ↦ pseudoHyp z w) ‖blaschkeProd Λ z‖ := by
  have h := ((hasProdLocallyUniformlyOn_blaschkeProd hup hB).hasProd hz).norm
  convert h using 1
  funext w
  exact (norm_blaschkeFactor (ne_zero_of_im_pos (hup w w.property)) z).symm

theorem norm_blaschkeProd_le_one {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : ‖blaschkeProd Λ z‖ ≤ 1 := by
  exact hasProd_le_of_prod_le (hasProd_pseudoHyp hup hB hz) fun u ↦
    Finset.prod_le_one₀ (fun w _ ↦ pseudoHyp_nonneg _ _)
      fun w _ ↦ (pseudoHyp_lt_one hz (hup w w.property)).le

/-- `|B| = 1` on `ℝ`.  (If `Λ` accumulates at a real point `x`, the product need not converge at
`x`; then `tprod = 1` by convention and the statement still holds.) -/
theorem norm_blaschkeProd_ofReal {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (x : ℝ) :
    ‖blaschkeProd Λ x‖ = 1 := by
  have h1 : ∀ w : Λ, ‖blaschkeFactor w (x : ℂ)‖ = 1 := by
    intro w
    have hw := hup w w.property
    rw [norm_blaschkeFactor (ne_zero_of_im_pos hw), pseudoHyp]
    have e : ‖(x : ℂ) - conj (w : ℂ)‖ = ‖(x : ℂ) - w‖ := by
      rw [← Complex.norm_conj]; simp
    have hne : (x : ℂ) - w ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp only [sub_im, ofReal_im, zero_im] at this
      linarith
    rw [e, div_self (norm_ne_zero_iff.2 hne)]
  unfold blaschkeProd
  by_cases hm : Multipliable fun w : Λ ↦ blaschkeFactor w (x : ℂ)
  · rw [hm.norm_tprod]
    simp [h1]
  · rw [tprod_eq_one_of_not_multipliable hm, norm_one]

theorem blaschkeProd_eq_zero_iff {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : blaschkeProd Λ z = 0 ↔ z ∈ Λ := by
  constructor
  · intro h
    by_contra hzΛ
    have hne : ∀ w : Λ, 1 + (blaschkeFactor w z - 1) ≠ 0 := by
      intro w
      rw [add_sub_cancel, Ne, blaschkeFactor_eq_zero_iff (hup w w.property).ne'
        (ne_conj_of_im_pos hz (hup w w.property).le)]
      rintro rfl
      exact hzΛ w.property
    have := tprod_one_add_ne_zero_of_summable hne (summable_norm_blaschkeFactor_sub_one hup hB hz)
    simp only [add_sub_cancel] at this
    exact this h
  · intro hzΛ
    exact tprod_of_exists_eq_zero ⟨⟨z, hzΛ⟩, by simp [blaschkeFactor]⟩

/-- `log|B(z)| = ∑ log ρ(z, w)` off the zeros. -/
theorem hasSum_log_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) (hzΛ : z ∉ Λ) :
    HasSum (fun w : Λ ↦ Real.log (pseudoHyp z w)) (Real.log ‖blaschkeProd Λ z‖) := by
  have hlog := (summable_norm_blaschkeFactor_sub_one hup hB hz).summable_log_norm_one_add
  simp only [add_sub_cancel] at hlog
  have hpos : ∀ w : Λ, 0 < pseudoHyp z w := by
    intro w
    have hzw : z - w ≠ 0 := sub_ne_zero.2 (fun h ↦ hzΛ (h ▸ w.property))
    exact div_pos (norm_pos_iff.2 hzw)
      (norm_pos_iff.2 (sub_conj_ne_zero_of_im_pos hz (hup w w.property).le))
  have hlog' : Summable fun w : Λ ↦ Real.log (pseudoHyp z w) := by
    refine hlog.congr fun w ↦ ?_
    rw [norm_blaschkeFactor (ne_zero_of_im_pos (hup w w.property))]
  have h1 := Real.hasProd_of_hasSum_log hpos hlog'.hasSum
  have h2 := hasProd_pseudoHyp hup hB hz
  rw [← h1.unique h2, Real.log_exp]
  exact hlog'.hasSum

/-- Splitting off one factor. -/
theorem blaschkeProd_eq_mul {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {w z : ℂ} (hw : w ∈ Λ) (hz : 0 < z.im) :
    blaschkeProd Λ z = blaschkeFactor w z * blaschkeProd (Λ \ {w}) z := by
  have hm : Multipliable fun v : (Λ \ {w} : Set ℂ) ↦ blaschkeFactor v z :=
    multipliable_blaschkeFactor (fun v hv ↦ hup v (mem_of_mem_sdiff hv)) (hB.mono sdiff_subset) hz
  have hΛ : {w} ∪ (Λ \ {w}) = Λ := Set.union_sdiff_cancel (singleton_subset_iff.2 hw)
  have h := Multipliable.tprod_union_of_disjoint (f := fun v ↦ blaschkeFactor v z)
    (s := {w}) (t := Λ \ {w}) disjoint_sdiff_right Multipliable.of_finite hm
  have hs : ∏' x : ({w} : Set ℂ), blaschkeFactor (x : ℂ) z = blaschkeFactor w z :=
    tprod_singleton w (fun v ↦ blaschkeFactor v z)
  rw [hs, hΛ] at h
  exact h

/-- `|B(z)| ≤ ρ(z, w)` for each zero `w`. -/
theorem norm_blaschkeProd_le_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {z w : ℂ} (hz : 0 < z.im) (hw : w ∈ Λ) :
    ‖blaschkeProd Λ z‖ ≤ pseudoHyp z w := by
  rw [blaschkeProd_eq_mul hup hB hw hz, norm_mul,
    norm_blaschkeFactor (ne_zero_of_im_pos (hup w hw)) z]
  have := norm_blaschkeProd_le_one (Λ := Λ \ {w}) (fun v hv ↦ hup v (mem_of_mem_sdiff hv))
    (hB.mono sdiff_subset) hz
  calc pseudoHyp z w * ‖blaschkeProd (Λ \ {w}) z‖ ≤ pseudoHyp z w * 1 :=
        mul_le_mul_of_nonneg_left this (pseudoHyp_nonneg _ _)
    _ = pseudoHyp z w := mul_one _

/-- The derivative at a zero: `B'(w) = (w̄/w)/(w − w̄) · B_{Λ∖{w}}(w)`. -/
theorem hasDerivAt_blaschkeProd_of_mem {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {w : ℂ} (hw : w ∈ Λ) :
    HasDerivAt (blaschkeProd Λ) (conj w / w / (w - conj w) * blaschkeProd (Λ \ {w}) w) w := by
  have hw0 := hup w hw
  have hdiff : DifferentiableAt ℂ (blaschkeProd (Λ \ {w})) w :=
    (differentiableOn_blaschkeProd (fun v hv ↦ hup v (mem_of_mem_sdiff hv))
      (hB.mono sdiff_subset)).differentiableAt
      (isOpen_upperHalf.mem_nhds hw0)
  have h1 := (hasDerivAt_blaschkeFactor_self hw0.ne').mul hdiff.hasDerivAt
  have hbw : blaschkeFactor w w = 0 := by simp [blaschkeFactor]
  rw [hbw, zero_mul, add_zero] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalf.mem_nhds hw0] with z hz
  exact blaschkeProd_eq_mul hup hB hw hz

/-- `2 Im w |B'(w)| = |B_{Λ∖{w}}(w)| = ∏_{μ ≠ w} ρ(w, μ)`. -/
theorem two_mul_im_mul_norm_deriv_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {w : ℂ} (hw : w ∈ Λ) :
    2 * w.im * ‖deriv (blaschkeProd Λ) w‖ = ‖blaschkeProd (Λ \ {w}) w‖ := by
  have hw0 := hup w hw
  have hconj : ‖w - conj w‖ = 2 * w.im := by
    rw [sub_conj, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_im_pos hw0)
  rw [(hasDerivAt_blaschkeProd_of_mem hup hB hw).deriv, norm_mul, norm_div, norm_div,
    Complex.norm_conj, hconj, div_self hwn]
  field_simp

/-- The lower half-plane version of holomorphy (by `blaschkeProd_image_conj`). -/
theorem differentiableOn_blaschkeProd_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) : DifferentiableOn ℂ (blaschkeProd Λ) {z | z.im < 0} := by
  have hup' : ∀ w ∈ conj '' Λ, 0 < w.im := by
    rintro _ ⟨w, hw, rfl⟩
    simpa using hlow w hw
  have hd := differentiableOn_blaschkeProd hup' hB.image_conj
  intro z hz
  have hz' : 0 < (conj z).im := by simpa using hz
  have h := (hd.differentiableAt (isOpen_upperHalf.mem_nhds hz')).conj_conj
  rw [conj_conj] at h
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).differentiableWithinAt
  simp only [Function.comp_apply]
  rw [← blaschkeProd_image_conj, image_conj_image_conj]

theorem norm_blaschkeProd_le_one_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) {z : ℂ} (hz : z.im < 0) : ‖blaschkeProd Λ z‖ ≤ 1 := by
  have hup' : ∀ w ∈ conj '' Λ, 0 < w.im := by
    rintro _ ⟨w, hw, rfl⟩
    simpa using hlow w hw
  rw [← image_conj_image_conj Λ, blaschkeProd_image_conj, Complex.norm_conj]
  exact norm_blaschkeProd_le_one hup' hB.image_conj (by simpa using hz)

theorem blaschkeProd_eq_zero_iff_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) {z : ℂ} (hz : z.im < 0) : blaschkeProd Λ z = 0 ↔ z ∈ Λ := by
  have hup' : ∀ w ∈ conj '' Λ, 0 < w.im := by
    rintro _ ⟨w, hw, rfl⟩
    simpa using hlow w hw
  rw [← image_conj_image_conj Λ, blaschkeProd_image_conj, map_eq_zero,
    blaschkeProd_eq_zero_iff hup' hB.image_conj (by simpa using hz), image_conj_image_conj]
  constructor
  · rintro ⟨v, hv, hvz⟩
    rw [← conj_conj z, ← hvz, conj_conj]
    exact hv
  · intro h
    exact ⟨z, h, rfl⟩

/-- `ρ ≤ 1` on the closed upper half-plane. -/
theorem pseudoHyp_le_one {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 < w.im) : pseudoHyp z w ≤ 1 := by
  have hD : 0 < ‖z - conj w‖ := norm_pos_iff.2 (sub_conj_ne_zero_of_im_pos' hz hw)
  have hid := sq_norm_sub_conj_sub_sq_norm_sub z w
  have hle : ‖z - w‖ ≤ ‖z - conj w‖ := by
    have : ‖z - w‖ ^ 2 ≤ ‖z - conj w‖ ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hD.le two_ne_zero).1 this
  exact (div_le_one hD).2 hle

/-- The Möbius map `φ_w(ζ) = (w − w̄ζ)/(1 − ζ)` from the unit disc onto `ℂ⁺`, inverse of
`z ↦ (z − w)/(z − w̄)`. -/
def moebiusUpper (w ζ : ℂ) : ℂ :=
  (w - conj w * ζ) / (1 - ζ)

theorem im_moebiusUpper (w ζ : ℂ) :
    (moebiusUpper w ζ).im = w.im * (1 - normSq ζ) / normSq (1 - ζ) := by
  simp only [moebiusUpper, div_im, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
    conj_im, one_re, one_im]
  ring

theorem moebiusUpper_pos {w ζ : ℂ} (hw : 0 < w.im) (hζ : ‖ζ‖ < 1) :
    0 < (moebiusUpper w ζ).im := by
  have h1 : 1 - ζ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hζ
    exact lt_irrefl _ hζ
  rw [im_moebiusUpper]
  have : normSq ζ < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg ζ]
  have : 0 < normSq (1 - ζ) := normSq_pos.2 h1
  apply div_pos _ this
  apply mul_pos hw
  linarith

theorem moebiusUpper_inv {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) :
    moebiusUpper w ((z - w) / (z - conj w)) = z := by
  have hzw : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw.le
  have hww : w - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hw hw.le
  have e : 1 - (z - w) / (z - conj w) = (w - conj w) / (z - conj w) := by
    field_simp
    ring
  rw [moebiusUpper, e]
  field_simp
  ring

/-- **Schwarz lemma in `ℂ⁺`.**  If `f` is holomorphic and bounded by `M` in `ℂ⁺` and `f(w) = 0`,
then `|f(z)| ≤ M ρ(z, w)`. -/
theorem norm_le_mul_pseudoHyp_of_eq_zero {f : ℂ → ℂ} {M : ℝ} {w : ℂ} (hw : 0 < w.im)
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (hM : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M)
    (h0 : f w = 0) {z : ℂ} (hz : 0 < z.im) : ‖f z‖ ≤ M * pseudoHyp z w := by
  set h : ℂ → ℂ := fun ζ ↦ f (moebiusUpper w ζ) with hh
  have h00 : h 0 = 0 := by simp [hh, moebiusUpper, h0]
  have hd : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have h1 : 1 - ζ ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at hζ
      exact lt_irrefl _ hζ
    have hφ : DifferentiableAt ℂ (moebiusUpper w) ζ := by
      unfold moebiusUpper
      fun_prop (disch := exact h1)
    have hfφ : DifferentiableAt ℂ f (moebiusUpper w ζ) :=
      hf.differentiableAt (isOpen_upperHalf.mem_nhds (moebiusUpper_pos hw hζ))
    exact (hfφ.comp ζ hφ).differentiableWithinAt
  have hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall (h 0) M) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    rw [Metric.mem_closedBall, h00, dist_zero_right]
    exact hM _ (moebiusUpper_pos hw hζ)
  set ζ := (z - w) / (z - conj w)
  have hζn : ‖ζ‖ = pseudoHyp z w := by simp only [ζ, pseudoHyp, norm_div]
  have hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hζn]
    exact pseudoHyp_lt_one hz hw
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hζ1
  rw [h00, dist_zero_right, dist_zero_right, div_one, hζn] at this
  have e : h ζ = f z := by simp only [hh, ζ, moebiusUpper_inv hw hz]
  rwa [e] at this

/-- **Division by one Blaschke factor.**  If `f` is holomorphic and bounded by `M` in `ℂ⁺` and
`f(w) = 0`, then `f = b_w g` with `g` holomorphic and bounded by `M` in `ℂ⁺`. -/
theorem exists_eq_blaschkeFactor_mul {f : ℂ → ℂ} {M : ℝ} {w : ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (hM : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M)
    (hw : 0 < w.im) (h0 : f w = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z | 0 < z.im} ∧ (∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ M) ∧
      ∀ z : ℂ, 0 < z.im → f z = blaschkeFactor w z * g z := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hcw : conj w ≠ 0 := (map_ne_zero _).2 hw0
  set g : ℂ → ℂ := fun z ↦ w / conj w * (z - conj w) * dslope f w z with hgdef
  have hdslope : DifferentiableOn ℂ (dslope f w) {z | 0 < z.im} :=
    (Complex.differentiableOn_dslope (isOpen_upperHalf.mem_nhds hw)).2 hf
  have hg : DifferentiableOn ℂ g {z | 0 < z.im} :=
    (((differentiableOn_id.sub_const _).const_mul _).mul hdslope)
  have hfg : ∀ z : ℂ, 0 < z.im → f z = blaschkeFactor w z * g z := by
    intro z hz
    have hzw : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw.le
    rcases eq_or_ne z w with rfl | hne
    · simp [blaschkeFactor, h0]
    · have hzw' : z - w ≠ 0 := sub_ne_zero.2 hne
      simp only [hgdef, blaschkeFactor, dslope_of_ne _ hne, slope_def_field, h0, sub_zero]
      field_simp
  have hgM' : ∀ z : ℂ, 0 < z.im → z ≠ w → ‖g z‖ ≤ M := by
    intro z hz hne
    have hρ : 0 < pseudoHyp z w :=
      div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
        (norm_pos_iff.2 (sub_conj_ne_zero_of_im_pos hz hw.le))
    have h1 := norm_le_mul_pseudoHyp_of_eq_zero hw hf hM h0 hz
    rw [hfg z hz, norm_mul, norm_blaschkeFactor hw0] at h1
    rw [mul_comm M] at h1
    exact le_of_mul_le_mul_left h1 hρ
  refine ⟨g, hg, fun z hz ↦ ?_, hfg⟩
  rcases eq_or_ne z w with rfl | hne
  · have hcont : ContinuousAt g z :=
      (hg.differentiableAt (isOpen_upperHalf.mem_nhds hz)).continuousAt
    have ht : Tendsto (fun v ↦ ‖g v‖) (𝓝[≠] z) (𝓝 ‖g z‖) :=
      (hcont.norm).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_upperHalf.mem_nhds hz)]
      with v hv hv'
    exact hgM' v hv' hv
  · exact hgM' z hz hne

/-! ## Finite Blaschke products (for M10) -/

/-- The finite Blaschke product `∏_{w ∈ s} b_w`. -/
def finBlaschke (s : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ w ∈ s, blaschkeFactor w z

theorem differentiableOn_finBlaschke {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) :
    DifferentiableOn ℂ (finBlaschke s) {z | 0 ≤ z.im} := by
  intro z hz
  change DifferentiableWithinAt ℂ (fun z ↦ ∏ w ∈ s, blaschkeFactor w z) _ z
  exact (DifferentiableAt.fun_finsetProd fun w hw ↦ differentiableAt_blaschkeFactor
    (sub_ne_zero.1 (sub_conj_ne_zero_of_im_pos' hz (hs w hw)))).differentiableWithinAt

theorem norm_finBlaschke {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) (z : ℂ) :
    ‖finBlaschke s z‖ = ∏ w ∈ s, pseudoHyp z w := by
  simp only [finBlaschke, norm_prod]
  exact Finset.prod_congr rfl fun w hw ↦ norm_blaschkeFactor (ne_zero_of_im_pos (hs w hw)) z

theorem norm_finBlaschke_le_one {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖finBlaschke s z‖ ≤ 1 := by
  rw [norm_finBlaschke hs]
  exact Finset.prod_le_one₀ (fun w _ ↦ pseudoHyp_nonneg _ _)
    fun w hw ↦ pseudoHyp_le_one hz (hs w hw)

theorem finBlaschke_eq_zero_iff {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) {z : ℂ}
    (hz : 0 ≤ z.im) : finBlaschke s z = 0 ↔ z ∈ s := by
  simp only [finBlaschke, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [blaschkeFactor_eq_zero_iff (hs w hw).ne'
      (sub_ne_zero.1 (sub_conj_ne_zero_of_im_pos' hz (hs w hw)))] at h
    exact h ▸ hw
  · intro h
    exact ⟨z, h, by simp [blaschkeFactor]⟩

/-- **Division by a finite Blaschke product.**  If `f` is holomorphic and bounded by `M` in `ℂ⁺`
and vanishes on the finite set `s ⊆ ℂ⁺`, then `|f(z)| ≤ M |B_s(z)|` in `ℂ⁺`. -/
theorem norm_le_mul_norm_finBlaschke {f : ℂ → ℂ} {M : ℝ} {s : Finset ℂ}
    (hs : ∀ w ∈ s, 0 < w.im) (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M) (h0 : ∀ w ∈ s, f w = 0) {z : ℂ} (hz : 0 < z.im) :
    ‖f z‖ ≤ M * ‖finBlaschke s z‖ := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [finBlaschke, hM z hz]
  | insert w t hwt ih =>
    have hw : 0 < w.im := hs w (Finset.mem_insert_self w t)
    obtain ⟨g, hg, hgM, hfg⟩ :=
      exists_eq_blaschkeFactor_mul hf hM hw (h0 w (Finset.mem_insert_self w t))
    have hg0 : ∀ v ∈ t, g v = 0 := by
      intro v hv
      have hvw : v ≠ w := fun h ↦ hwt (h ▸ hv)
      have hv' : 0 < v.im := hs v (Finset.mem_insert_of_mem hv)
      have h1 := hfg v hv'
      rw [h0 v (Finset.mem_insert_of_mem hv)] at h1
      have hb : blaschkeFactor w v ≠ 0 := by
        rw [Ne, blaschkeFactor_eq_zero_iff hw.ne' (ne_conj_of_im_pos hv' hw.le)]
        exact hvw
      exact (mul_eq_zero.1 h1.symm).resolve_left hb
    have ih' := ih (fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)) hg hgM hg0
    rw [hfg z hz, norm_mul]
    have hfin : finBlaschke (insert w t) z = blaschkeFactor w z * finBlaschke t z := by
      simp only [finBlaschke, Finset.prod_insert hwt]
    rw [hfin, norm_mul]
    calc ‖blaschkeFactor w z‖ * ‖g z‖ ≤ ‖blaschkeFactor w z‖ * (M * ‖finBlaschke t z‖) :=
          mul_le_mul_of_nonneg_left ih' (norm_nonneg _)
      _ = M * (‖blaschkeFactor w z‖ * ‖finBlaschke t z‖) := by ring

end OCS
