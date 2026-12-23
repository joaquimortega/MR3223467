/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Interpolation.OpenMapping
public import OrtegaCerdaSeip.Products.Blaschke
public import OrtegaCerdaSeip.Sampling.Lemma5

/-!
# M10 (Necessity) — An interpolating sequence is separated and two-sided Carleson

See `blueprint/M10_NecessityCarleson.md`.

Paper, §2, p. 403: `Λ ∩ ℂ^±_a` is interpolating for `H^∞(ℂ^±_a)`, and Carleson's interpolation
theorem [G, p. 287] gives hyperbolic separation and the one-sided Carleson condition in every
`ℂ^±_a`, "equivalent to the separation and two-sided Carleson condition of Theorem 1".

We prove the needed (easy) half of Carleson's theorem instead.
* **Uniform separation** (`IsInterpolatingWithConst.one_le_mul_prod_pseudoHyp`): with `g ∈
  H^∞(ℂ⁺_a)`,
  `g(w) = 1`, `g = 0` on a finite `s`, the division by the finite Blaschke product `B_s` (M06,
  `norm_le_mul_norm_finBlaschke`) gives `1 ≤ K e^{2τ|a|} ∏_{μ∈s} ρ_a(w, μ)`.
* **Separation** for the paper's `σ(z,ζ) = |z−ζ|/(1+|z−ζ̄|)`: `s = {w'}` in the half-planes
  `ℂ⁺_{-1}`
  (both points with `Im > −1`) and its reflection; points far apart are trivially separated.
* **Uniform separation ⇒ Carleson** (`IsUniformlySeparated.tsum_im_le`): from
  `Σ_μ (1 − ρ(w,μ)²) ≤ 2 log(1/δ)` and `1 − ρ² = 4 Im z Im w/|z − w̄|²`, a box whose top half
  contains a point of `Λ` carries `Σ Im ≤ (5/2)(1 + 2 log(1/δ)) ℓ`; otherwise split the box into
  its two halves (stopping time, by induction on the number of dyadic levels of a finite set).
* `theorem1_necessity_separated_carleson`, exactly as in `comparator/statements.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Helpers -/

/-- `σ` is invariant under the reflection `z ↦ z̄`. -/
theorem sigmaDist_conj_conj (z w : ℂ) : sigmaDist (conj z) (conj w) = sigmaDist z w := by
  unfold sigmaDist
  rw [← map_sub, Complex.norm_conj, Complex.conj_conj, ← Complex.norm_conj (conj z - w), map_sub,
    Complex.conj_conj]

/-- The Carleson box `Q(t, ℓ) = {t ≤ Re z < t + ℓ, 0 < Im z ≤ ℓ}` over `[t, t + ℓ)`.  Its top half
is
`ℓ/2 < Im z ≤ ℓ`; its two halves are `Q(t, ℓ/2)` and `Q(t + ℓ/2, ℓ/2)`. -/
def carlesonBox (t ℓ : ℝ) : Set ℂ :=
  {z : ℂ | t ≤ z.re ∧ z.re < t + ℓ ∧ 0 < z.im ∧ z.im ≤ ℓ}

/-- A point of `ℂ⁺` in the disc `D(x, r)` lies in the box `Q(x − r, 2r)`. -/
theorem mem_carlesonBox_of_mem_ball {x r : ℝ} {z : ℂ} (hz : 0 < z.im) (hzb : z ∈ ball (x : ℂ) r) :
    z ∈ carlesonBox (x - r) (2 * r) := by
  rw [mem_ball, Complex.dist_eq] at hzb
  have h1 := (Complex.abs_re_le_norm (z - x)).trans_lt hzb
  have h2 := (Complex.abs_im_le_norm (z - x)).trans_lt hzb
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    at h1 h2
  obtain ⟨h1, h1'⟩ := abs_lt.1 h1
  obtain ⟨-, h2'⟩ := abs_lt.1 h2
  exact ⟨by linarith, by linarith, hz, by linarith⟩

private theorem pseudoHyp_self_aux (w : ℂ) : pseudoHyp w w = 0 := by
  simp [pseudoHyp]

private theorem norm_sub_conj_pos_aux {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    0 < ‖z - conj w‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at this
  linarith

private theorem pseudoHyp_pos_aux {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    0 < pseudoHyp z w :=
  div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) (norm_sub_conj_pos_aux hz hw)

private theorem sq_norm_sub_conj_aux (z w : ℂ) :
    ‖z - conj w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im + w.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.conj_re, Complex.sub_im, Complex.conj_im]
  ring

/-- Finite partial sums bound the `ℝ≥0∞`-valued sum over a set. -/
private theorem tsum_ofReal_le_of_sum_le_aux {S : Set ℂ} {g : ℂ → ℝ} (hg : ∀ z ∈ S, 0 ≤ g z) {A : ℝ}
    (h : ∀ F : Finset ℂ, (∀ z ∈ F, z ∈ S) → ∑ z ∈ F, g z ≤ A) :
    ∑' w : ↥S, ENNReal.ofReal (g w) ≤ ENNReal.ofReal A := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun (w : ↥S) _ ↦ hg w w.property)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := h (s.map (Function.Embedding.subtype _)) fun z hz ↦ by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
    exact w.property
  rwa [Finset.sum_map] at this

/-- `Λ` is *uniformly separated with constant `δ`* (in `ℂ⁺`): `∏_{μ ∈ s} ρ(w, μ) ≥ δ` for every
`w ∈ Λ` and every finite `s ⊆ Λ ∖ {w}`. -/
def IsUniformlySeparated (Λ : Set ℂ) (δ : ℝ) : Prop :=
  ∀ w ∈ Λ, ∀ s : Finset ℂ, (∀ μ ∈ s, μ ∈ Λ ∧ μ ≠ w) → δ ≤ ∏ μ ∈ s, pseudoHyp w μ

/-! ## Uniform separation from interpolation (finite Blaschke products) -/

section Interp

variable {τ K : ℝ} {Λ : Set ℂ}

/-- **Uniform separation in `ℂ⁺_a`.**  If `Λ` is interpolating for `𝓑_τ` with constant `K`, then
for `w ∈ Λ ∩ ℂ⁺_a` and every finite `s ⊆ (Λ ∩ ℂ⁺_a) ∖ {w}`,
`1 ≤ K e^{2τ|a|} ∏_{μ∈s} ρ(w − ia, μ − ia)`. -/
theorem IsInterpolatingWithConst.one_le_mul_prod_pseudoHyp (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) {w : ℂ} (hw : w ∈ Λ) (hwa : a < w.im)
    (s : Finset ℂ) (hs : ∀ μ ∈ s, μ ∈ Λ ∧ a < μ.im ∧ μ ≠ w) :
    1 ≤ K * Real.exp (2 * τ * |a|) * ∏ μ ∈ s, pseudoHyp (w - a * I) (μ - a * I) := by
  classical
  obtain ⟨g, hg, hgb, hgc⟩ := h.exists_hInf_upper hτ a (fun z ↦ if z = w then 1 else 0)
    zero_le_one (fun z _ _ ↦ by split_ifs <;> simp)
  have hs' : ∀ μ' ∈ s.image (fun μ ↦ μ - a * I), 0 < μ'.im := by
    intro μ' hμ'
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hμ'
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    linarith [(hs μ hμ).2.1]
  have hdiff : DifferentiableOn ℂ (fun z ↦ g (z + a * I)) {z | 0 < z.im} :=
    (hg.comp (differentiable_id.add_const _)).differentiableOn
  have key := norm_le_mul_norm_finBlaschke (f := fun z ↦ g (z + a * I))
    (M := K * Real.exp (2 * τ * |a|) * 1) hs' hdiff
    (fun z hz ↦ hgb _ (by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
      linarith))
    (fun μ' hμ' ↦ by
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hμ'
      simp only [sub_add_cancel]
      rw [hgc μ (hs μ hμ).1 (hs μ hμ).2.1]
      simp [(hs μ hμ).2.2])
    (z := w - a * I) (by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
      linarith)
  simp only [sub_add_cancel, hgc w hw hwa, ↓reduceIte, norm_one, mul_one] at key
  rw [norm_finBlaschke hs', Finset.prod_image fun x _ y _ hxy ↦ sub_left_injective hxy] at key
  exact key

/-- The upper half `Λ ∩ ℂ⁺` of an interpolating sequence is uniformly separated, with constant
`1/max(K, 1)`. -/
theorem IsInterpolatingWithConst.isUniformlySeparated (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) :
    IsUniformlySeparated (Λ ∩ {z : ℂ | 0 < z.im}) (max K 1)⁻¹ := by
  intro w hw s hs
  have key := h.one_le_mul_prod_pseudoHyp hτ 0 hw.1 hw.2 s
    (fun μ hμ ↦ ⟨(hs μ hμ).1.1, (hs μ hμ).1.2, (hs μ hμ).2⟩)
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, abs_zero, mul_zero, Real.exp_zero,
    mul_one] at key
  have hP : 0 ≤ ∏ μ ∈ s, pseudoHyp w μ := Finset.prod_nonneg fun μ _ ↦ pseudoHyp_nonneg w μ
  have hK : 0 < K := by
    by_contra hK
    nlinarith [not_lt.1 hK]
  calc (max K 1)⁻¹ ≤ K⁻¹ := inv_anti₀ hK (le_max_left _ _)
    _ ≤ ∏ μ ∈ s, pseudoHyp w μ := (inv_le_iff_one_le_mul₀' hK).2 key

/-! ## Separation -/

/-- Separation, for a point `w` of the closed upper half-plane: the half-plane `ℂ⁺_{-1}` and
`s = {w'}` if `Im w' > −1`; `|w − w'| ≥ 1` and `|w − w'| ≥ |w − w̄'|` otherwise. -/
theorem IsInterpolatingWithConst.le_sigmaDist_of_im_nonneg (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) {w w' : ℂ} (hw : w ∈ Λ) (hw' : w' ∈ Λ) (hne : w ≠ w')
    (him : 0 ≤ w.im) : 1 / (4 * K * Real.exp (2 * τ)) ≤ sigmaDist w w' := by
  have hK : 1 ≤ K := h.one_le hτ ⟨w, hw⟩
  have hE : 1 ≤ Real.exp (2 * τ) := Real.one_le_exp (by positivity)
  have hL1 : 1 ≤ K * Real.exp (2 * τ) := one_le_mul_of_one_le_of_one_le hK hE
  have hpos : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have htL : ‖w - w'‖ ≤ ‖w - w'‖ * (K * Real.exp (2 * τ)) := by nlinarith
  unfold sigmaDist
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rcases lt_or_ge (-1) w'.im with hw'1 | hw'1
  · -- both points in `ℂ⁺_{-1}`: two-point uniform separation there
    have key := h.one_le_mul_prod_pseudoHyp hτ (-1) hw (by linarith) {w'}
      (by simpa using ⟨hw', hw'1, hne.symm⟩)
    rw [Finset.prod_singleton] at key
    have hρ : pseudoHyp (w - ((-1 : ℝ) : ℂ) * I) (w' - ((-1 : ℝ) : ℂ) * I) =
        ‖w - w'‖ / ‖w - conj w' + 2 * I‖ := by
      unfold pseudoHyp
      congr 2
      · ring
      · simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
    rw [hρ, abs_neg, abs_one, mul_one] at key
    set D := ‖w - conj w' + 2 * I‖ with hD
    have hD1 : 1 ≤ D := by
      have := Complex.abs_im_le_norm (w - conj w' + 2 * I)
      simp only [Complex.add_im, Complex.sub_im, Complex.conj_im, Complex.mul_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] at this
      norm_num at this
      have h3 := le_abs_self (w.im + w'.im + 2)
      linarith
    have hDpos : 0 < D := by linarith
    have hDL : D ≤ K * Real.exp (2 * τ) * ‖w - w'‖ := by
      rw [mul_div_assoc', le_div_iff₀ hDpos, one_mul] at key
      exact key
    have hconj : ‖w - conj w'‖ ≤ D + 2 := by
      have := norm_sub_le (w - conj w' + 2 * I) (2 * I)
      rw [add_sub_cancel_right] at this
      simpa using this
    nlinarith
  · -- `Im w' ≤ −1`: the points are far apart and `|w − w̄'| ≤ |w − w'|`
    have h1 : 1 ≤ ‖w - w'‖ := by
      have := Complex.abs_im_le_norm (w - w')
      rw [Complex.sub_im] at this
      have h3 := le_abs_self (w.im - w'.im)
      linarith
    have h2 : ‖w - conj w'‖ ≤ ‖w - w'‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [sq_norm_sub_conj_aux, norm_sub_sq_eq]
      nlinarith
    nlinarith

/-- **Separation** with an explicit constant. -/
theorem IsInterpolatingWithConst.le_sigmaDist (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K) :
    ∀ w ∈ Λ, ∀ w' ∈ Λ, w ≠ w' → 1 / (4 * K * Real.exp (2 * τ)) ≤ sigmaDist w w' := by
  intro w hw w' hw' hne
  rcases le_or_gt 0 w.im with him | him
  · exact h.le_sigmaDist_of_im_nonneg hτ hw hw' hne him
  rcases le_or_gt 0 w'.im with him' | _
  · rw [sigmaDist_comm]
    exact h.le_sigmaDist_of_im_nonneg hτ hw' hw hne.symm him'
  · rw [← sigmaDist_conj_conj]
    refine h.image_conj.le_sigmaDist_of_im_nonneg hτ (mem_image_of_mem _ hw)
      (mem_image_of_mem _ hw') (fun heq ↦ hne (star_injective heq)) ?_
    rw [Complex.conj_im]
    linarith

theorem IsInterpolatingWithConst.isSeparated (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K) :
    IsSeparated Λ := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun a ha ↦ ha.elim⟩
  have hK : 1 ≤ K := h.one_le hτ hne
  exact ⟨1 / (4 * K * Real.exp (2 * τ)),
    div_pos one_pos (mul_pos (mul_pos four_pos (by linarith)) (Real.exp_pos _)),
    h.le_sigmaDist hτ⟩

end Interp

/-! ## Carleson's theorem, easy half: uniform separation ⇒ Carleson -/

section UniformSep

variable {Λ : Set ℂ} {δ : ℝ}

/-- `Σ_{μ ∈ s} (1 − ρ(w, μ)²) ≤ 2 log(1/δ)`, from `−log x ≥ 1 − x` (`x = ρ²`). -/
theorem IsUniformlySeparated.sum_one_sub_sq_le (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) {w : ℂ} (hw : w ∈ Λ) (s : Finset ℂ)
    (hs : ∀ μ ∈ s, μ ∈ Λ ∧ μ ≠ w) :
    ∑ μ ∈ s, (1 - pseudoHyp w μ ^ 2) ≤ 2 * Real.log δ⁻¹ := by
  have hpos : ∀ μ ∈ s, 0 < pseudoHyp w μ := fun μ hμ ↦
    pseudoHyp_pos_aux (hup w hw) (hup μ (hs μ hμ).1) (hs μ hμ).2.symm
  have h1 : ∀ μ ∈ s, 1 - pseudoHyp w μ ^ 2 ≤ -(2 * Real.log (pseudoHyp w μ)) := by
    intro μ hμ
    have := Real.log_le_sub_one_of_pos (pow_pos (hpos μ hμ) 2)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  calc ∑ μ ∈ s, (1 - pseudoHyp w μ ^ 2) ≤ ∑ μ ∈ s, -(2 * Real.log (pseudoHyp w μ)) :=
        Finset.sum_le_sum h1
    _ = -(2 * Real.log (∏ μ ∈ s, pseudoHyp w μ)) := by
        rw [Real.log_prod fun μ hμ ↦ (hpos μ hμ).ne', Finset.sum_neg_distrib, Finset.mul_sum]
    _ ≤ 2 * Real.log δ⁻¹ := by
        rw [Real.log_inv]
        have := Real.log_le_log hδ (hU w hw s hs)
        linarith

/-- **A box whose top half contains a point of `Λ`.**  If `w ∈ Λ ∩ Q(t, ℓ)` has `Im w > ℓ/2`, then
every finite `F ⊆ Λ ∩ Q(t, ℓ)` has `Σ_F Im z ≤ (5/2)(1 + 2 log(1/δ)) ℓ`
(`1 − ρ(z, w)² = 4 Im z Im w/|z − w̄|² ≥ 2 Im z/(5ℓ)` on `Q(t, ℓ)`). -/
theorem IsUniformlySeparated.sum_im_le_of_mem_top (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) {t ℓ : ℝ} (hℓ : 0 < ℓ) {w : ℂ} (hw : w ∈ Λ)
    (hwQ : w ∈ carlesonBox t ℓ) (hwT : ℓ / 2 < w.im) (F : Finset ℂ)
    (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  classical
  have hwim : 0 < w.im := hup w hw
  have : δ ≤ 1 := by simpa using hU w hw ∅ (by simp)
  have hpt : ∀ z ∈ F, z.im ≤ 5 / 2 * ℓ * (1 - pseudoHyp w z ^ 2) := by
    intro z hz
    obtain ⟨hzΛ, h1, h2, h3, h4⟩ := hF z hz
    obtain ⟨h1', h2', _, h4'⟩ := hwQ
    have hzim : 0 < z.im := hup z hzΛ
    rw [one_sub_pseudoHyp_sq hwim hzim, sq_norm_sub_conj_aux]
    have hN : 0 < (w.re - z.re) ^ 2 + (w.im + z.im) ^ 2 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hN]
    have hre : (w.re - z.re) ^ 2 ≤ ℓ ^ 2 := by nlinarith
    have him : (w.im + z.im) ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hre him) hzim.le,
      mul_lt_mul_of_pos_left hwT (mul_pos hℓ hzim)]
  calc ∑ z ∈ F, z.im ≤ ∑ z ∈ F, 5 / 2 * ℓ * (1 - pseudoHyp w z ^ 2) := Finset.sum_le_sum hpt
    _ = 5 / 2 * ℓ * ∑ z ∈ F, (1 - pseudoHyp w z ^ 2) := by rw [Finset.mul_sum]
    _ ≤ 5 / 2 * ℓ * (1 + 2 * Real.log δ⁻¹) := by
        gcongr
        rw [← Finset.sum_filter_add_sum_filter_not F (· ≠ w)]
        have hA := hU.sum_one_sub_sq_le hup hδ hw (F.filter (· ≠ w)) fun μ hμ ↦ by
          rw [Finset.mem_filter] at hμ
          exact ⟨(hF μ hμ.1).1, hμ.2⟩
        have hB : ∑ z ∈ F.filter (fun z ↦ ¬z ≠ w), (1 - pseudoHyp w z ^ 2) ≤ 1 := by
          simp only [not_not]
          rw [Finset.filter_eq']
          split_ifs <;> simp [pseudoHyp_self_aux]
        linarith
    _ = 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by ring

/-- **Stopping time**, by induction on `k`: finite sets of points of `Λ ∩ Q(t, ℓ)` with
`Im z > ℓ/2^k`. -/
theorem IsUniformlySeparated.sum_im_le_aux (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) {t ℓ : ℝ} (hℓ : 0 < ℓ)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ ∧ ℓ / 2 ^ k < z.im) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  classical
  have hlog : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ).2 hδ1)
  induction k generalizing t ℓ F with
  | zero =>
    rw [Finset.sum_eq_zero]
    · exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hℓ.le
    · intro z hz
      obtain ⟨-, ⟨-, -, -, h4⟩, h5⟩ := hF z hz
      rw [pow_zero, div_one] at h5
      exact absurd h4 (not_le.2 h5)
  | succ k ih =>
    by_cases hex : ∃ w ∈ Λ, w ∈ carlesonBox t ℓ ∧ ℓ / 2 < w.im
    · obtain ⟨w, hw, hwQ, hwT⟩ := hex
      exact hU.sum_im_le_of_mem_top hup hδ hℓ hw hwQ hwT F fun z hz ↦ ⟨(hF z hz).1, (hF z hz).2.1⟩
    · have hlow : ∀ z ∈ F, z.im ≤ ℓ / 2 := fun z hz ↦
        not_lt.1 fun hlt ↦ hex ⟨z, (hF z hz).1, (hF z hz).2.1, hlt⟩
      have hℓ2 : 0 < ℓ / 2 := by positivity
      have hk : ℓ / 2 ^ (k + 1) = ℓ / 2 / 2 ^ k := by rw [pow_succ', div_div]
      rw [← Finset.sum_filter_add_sum_filter_not F (fun z ↦ z.re < t + ℓ / 2)]
      have hL := ih (t := t) hℓ2 (F.filter (fun z ↦ z.re < t + ℓ / 2)) fun z hz ↦ by
        rw [Finset.mem_filter] at hz
        obtain ⟨hzΛ, ⟨h1, -, h3, -⟩, h5⟩ := hF z hz.1
        exact ⟨hzΛ, ⟨h1, hz.2, h3, hlow z hz.1⟩, by rw [← hk]; exact h5⟩
      have hR := ih (t := t + ℓ / 2) hℓ2 (F.filter (fun z ↦ ¬z.re < t + ℓ / 2)) fun z hz ↦ by
        rw [Finset.mem_filter] at hz
        obtain ⟨hzΛ, ⟨-, h2, h3, -⟩, h5⟩ := hF z hz.1
        exact ⟨hzΛ, ⟨not_lt.1 hz.2, by linarith, h3, hlow z hz.1⟩, by rw [← hk]; exact h5⟩
      linarith

/-- **Carleson boxes**: `Σ_{z ∈ F} Im z ≤ (5/2)(1 + 2 log(1/δ)) ℓ` for finite `F ⊆ Λ ∩ Q(t, ℓ)`. -/
theorem IsUniformlySeparated.sum_im_le (hup : ∀ w ∈ Λ, 0 < w.im) (hU : IsUniformlySeparated Λ δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {t ℓ : ℝ} (hℓ : 0 < ℓ) (F : Finset ℂ)
    (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    have := Real.log_nonneg ((one_le_inv₀ hδ).2 hδ1)
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hℓ.le
  obtain ⟨z₀, hz₀, hmin⟩ := F.exists_min_image Complex.im hne
  have hm : 0 < z₀.im := hup z₀ (hF z₀ hz₀).1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hm hℓ) (by norm_num : (1 / 2 : ℝ) < 1)
  refine hU.sum_im_le_aux hup hδ hδ1 k hℓ F fun z hz ↦ ⟨(hF z hz).1, (hF z hz).2, ?_⟩
  calc ℓ / 2 ^ k = ℓ * (1 / 2) ^ k := by rw [one_div_pow, mul_one_div]
    _ < ℓ * (z₀.im / ℓ) := mul_lt_mul_of_pos_left hk hℓ
    _ = z₀.im := by field_simp
    _ ≤ z.im := hmin z hz

/-- **Uniform separation ⇒ Carleson** (discs centred on `ℝ`; `D(x, r) ∩ ℂ⁺ ⊆ Q(x − r, 2r)`). -/
theorem IsUniformlySeparated.tsum_im_le (hup : ∀ w ∈ Λ, 0 < w.im) (hU : IsUniformlySeparated Λ δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (w : ℂ).im ≤
      ENNReal.ofReal (5 * (1 + 2 * Real.log δ⁻¹) * r) := by
  refine tsum_ofReal_le_of_sum_le_aux (fun z (hz : z ∈ Λ ∩ ball (x : ℂ) r) ↦ (hup z hz.1).le)
    fun F hF ↦ ?_
  have := hU.sum_im_le hup hδ hδ1 (t := x - r) (ℓ := 2 * r) (by positivity) F fun z hz ↦
    ⟨(hF z hz).1, mem_carlesonBox_of_mem_ball (hup z (hF z hz).1) (hF z hz).2⟩
  linarith

end UniformSep

/-! ## The Carleson condition for interpolating sequences -/

section Carleson

variable {τ K : ℝ} {Λ : Set ℂ}

/-- Finite form of the one-sided Carleson condition for the upper half of an interpolating
sequence. -/
theorem IsInterpolatingWithConst.sum_im_le_of_mem_ball (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (x : ℝ) {r : ℝ} (hr : 0 < r) (F : Finset ℂ)
    (hF : ∀ z ∈ F, z ∈ Λ ∧ 0 < z.im ∧ z ∈ ball (x : ℂ) r) :
    ∑ z ∈ F, z.im ≤ 5 * (1 + 2 * Real.log (max K 1)) * r := by
  have hδ : 0 < (max K 1)⁻¹ := inv_pos.2 (lt_max_of_lt_right one_pos)
  have hδ1 : (max K 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
  have := (h.isUniformlySeparated hτ).sum_im_le (fun w hw ↦ mem_of_mem_inter_right hw) hδ hδ1
    (t := x - r)
    (ℓ := 2 * r) (by positivity) F fun z hz ↦
      ⟨⟨(hF z hz).1, (hF z hz).2.1⟩, mem_carlesonBox_of_mem_ball (hF z hz).2.1 (hF z hz).2.2⟩
  rw [inv_inv] at this
  linarith

/-- The upper half of an interpolating sequence satisfies the one-sided Carleson condition. -/
theorem IsInterpolatingWithConst.tsum_im_le (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K)
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑' w : ↥(Λ ∩ {z : ℂ | 0 < z.im} ∩ ball (x : ℂ) r), ENNReal.ofReal (w : ℂ).im ≤
      ENNReal.ofReal (5 * (1 + 2 * Real.log (max K 1)) * r) := by
  refine tsum_ofReal_le_of_sum_le_aux
    (fun z (hz : z ∈ Λ ∩ {z : ℂ | 0 < z.im} ∩ ball (x : ℂ) r) ↦ hz.1.2.le) fun F hF ↦ ?_
  exact h.sum_im_le_of_mem_ball hτ x hr F fun z hz ↦ ⟨(hF z hz).1.1, (hF z hz).1.2, (hF z hz).2⟩

/-- **Two-sided Carleson condition**: the upper half directly, the lower half by reflection
(`IsInterpolatingWithConst.image_conj`); real points contribute `0`.  Constant
`10(1 + 2 log max(K, 1))`. -/
theorem IsInterpolatingWithConst.isTwoSidedCarlesonSeq (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) : IsTwoSidedCarlesonSeq Λ := by
  classical
  have hB0 : 0 ≤ 1 + 2 * Real.log (max K 1) := by
    have := Real.log_nonneg (le_max_right K 1)
    linarith
  refine ⟨(10 * (1 + 2 * Real.log (max K 1))).toNNReal, fun x r hr ↦ ?_⟩
  have hconv : ((10 * (1 + 2 * Real.log (max K 1))).toNNReal : ℝ≥0∞) * ENNReal.ofReal r =
      ENNReal.ofReal (10 * (1 + 2 * Real.log (max K 1)) * r) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [hconv]
  refine tsum_ofReal_le_of_sum_le_aux (fun _ _ ↦ abs_nonneg _) fun F hF ↦ ?_
  have hinj : ∀ x ∈ F.filter (fun z ↦ z.im < 0), ∀ y ∈ F.filter (fun z ↦ z.im < 0),
      conj x = conj y → x = y := fun x _ y _ hxy ↦ star_injective hxy
  have hsplit : ∑ z ∈ F, |z.im| = ∑ z ∈ F.filter (fun z ↦ 0 < z.im), z.im +
      ∑ z ∈ (F.filter (fun z ↦ z.im < 0)).image conj, z.im := by
    rw [Finset.sum_image hinj, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · simp [hz, hz.not_gt, abs_of_neg hz]
    · simp [hz]
    · simp [hz, hz.not_gt, abs_of_pos hz]
  rw [hsplit]
  have h1 := h.sum_im_le_of_mem_ball hτ x hr (F.filter (fun z ↦ 0 < z.im)) fun z hz ↦ by
    rw [Finset.mem_filter] at hz
    exact ⟨(hF z hz.1).1, hz.2, (hF z hz.1).2⟩
  have h2 := h.image_conj.sum_im_le_of_mem_ball hτ x hr
    ((F.filter (fun z ↦ z.im < 0)).image conj) fun z' hz' ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
      rw [Finset.mem_filter] at hz
      refine ⟨mem_image_of_mem _ (hF z hz.1).1, by rw [Complex.conj_im]; linarith, ?_⟩
      have := (hF z hz.1).2
      rw [mem_ball] at this ⊢
      rwa [← Complex.conj_ofReal, Complex.dist_conj_conj]
  linarith

end Carleson

/-- **Theorem 1, necessity of separation and of the Carleson condition** (§2, p. 403). -/
theorem theorem1_necessity_separated_carleson {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsInterpolating τ Λ) : IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ := by
  obtain ⟨K, -, hK⟩ := exists_isInterpolatingWithConst hτ.le h
  exact ⟨hK.isSeparated hτ.le, hK.isTwoSidedCarlesonSeq hτ.le⟩

end OCS
