/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Bernstein.Sinc
public import OrtegaCerdaSeip.Foundations.Basic
public import OrtegaCerdaSeip.Interpolation.Basic
public import OrtegaCerdaSeip.Sampling.Lemma5

/-!
# M17 (Stability) — Decaying approximants and the representation of point evaluations

See `blueprint/M17_Stability.md`, §§1–2.

Source: A. Beurling, *Collected Works* vol. 2, Ch. IV §1 (pp. 341–345): Lemma 1 (representing
measures) and Lemma 2 (sampling ⟺ balayage).  Beurling's duality goes through balayage of
Fourier–Stieltjes transforms.  Here **Hahn–Banach on `ℓ^∞(Λ)` replaces balayage**: a sampling
sequence with constant `C` represents the point evaluation `f ↦ f(x₀)` on the *decaying*
functions of `𝓑_τ` by an `ℓ¹(Λ)` vector of norm `≤ C`.

* §1. `f` is *decaying* (`IsDecaying`) if `|f(z)| e^{-τ|Im z|} → 0` as `z → ∞`.  The approximants
  `f_j(z) = f((1 − 1/(j+1)) z) csinc(τ z/(2(j+1)))²` (`decayApprox`) lie in `𝓑_τ`, satisfy
  `|f_j(z)| e^{-τ|Im z|} ≤ sup_ℝ |f|`, are decaying, and converge to `f` pointwise.
* §2. `exists_clm_comp_eq_of_norm_le`: a linear functional dominated by `C ‖T x‖` factors through
  `T` via a continuous functional of norm `≤ C` (Hahn–Banach on `range T`).  Applied to
  `T f = (f(λ) e^{-τ|Im λ|})_{λ ∈ Λ} ∈ ℓ^∞(Λ)` (`lp (fun _ : Λ ↦ ℂ) ∞`) and `φ f = f(x₀)` on
  a submodule `D ⊆ 𝓑_τ` on which the sampling inequality at `x₀` holds, it gives coefficients
  `a(λ) = ψ(e_λ)` with `∑_F |a| ≤ C` and the truncation estimate
  `|f(x₀) − ∑_{λ ∈ F} a(λ) f(λ) e^{-τ|Im λ|}| ≤ C sup_{Λ ∖ F} |f| e^{-τ|Im|}` for **every**
  `f ∈ D` (`exists_coeff_of_submodule`; for `D = 𝓑_τ`, `IsSamplingConst.exists_coeff`).  For
  decaying `f` and locally finite `Λ` the right side tends to `0` (`hasSum_of_truncation`),
  which is the `HasSum` of `IsSamplingConst.exists_representation`.  (M17 §3 uses
  `D` = the decaying functions of `𝓑_τ`, see `Beurling/Stability.lean`.)
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

variable {f : ℂ → ℂ} {τ : ℝ}

/-! ## §1. Decaying functions and approximants -/

/-- `f` is *decaying*: `|f(z)| e^{-τ|Im z|} → 0` as `z → ∞`. -/
def IsDecaying (τ : ℝ) (f : ℂ → ℂ) : Prop :=
  Tendsto (fun z ↦ ‖f z‖ * Real.exp (-τ * |z.im|)) (cocompact ℂ) (𝓝 0)

/-- A decaying function is uniformly small off a large ball. -/
theorem IsDecaying.exists_norm_mul_exp_le (h : IsDecaying τ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ z : ℂ, R < ‖z‖ → ‖f z‖ * Real.exp (-τ * |z.im|) ≤ ε := by
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (h (Iic_mem_nhds hε))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨R, fun z hz ↦ hKs fun hzK ↦ ?_⟩
  have := mem_closedBall_zero_iff.1 (hR hzK)
  linarith

/-- The approximants `f_j(z) = f((1 − 1/(j+1)) z) · csinc(τ z/(2(j+1)))²` (indexed by `j + 1`
to avoid division by zero).  Type `(1 − 1/(j+1)) τ + 2 τ/(2(j+1)) = τ`. -/
def decayApprox (τ : ℝ) (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  f ((1 - 1 / ((j : ℝ) + 1) : ℝ) * z) * csinc ((τ / (2 * ((j : ℝ) + 1)) : ℝ) * z) ^ 2

theorem differentiable_decayApprox (hf : Differentiable ℂ f) (j : ℕ) :
    Differentiable ℂ (decayApprox τ f j) :=
  (hf.comp (differentiable_id.const_mul _)).mul
    ((differentiable_csinc.comp (differentiable_id.const_mul _)).pow 2)

/-- `|csinc w| |w| = |sin w| ≤ e^{|Im w|}`. -/
theorem norm_csinc_mul_norm_le (w : ℂ) : ‖csinc w‖ * ‖w‖ ≤ Real.exp |w.im| := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [← le_div_iff₀ (norm_pos_iff.2 hw)]
    exact norm_csinc_le_div hw

private theorem decayApprox_type (τ : ℝ) (j : ℕ) :
    (1 - 1 / ((j : ℝ) + 1)) * τ + 2 * (τ / (2 * ((j : ℝ) + 1))) = τ := by
  field_simp
  ring

/-- Phragmén–Lindelöf form of the bound: `|f_j(z)| ≤ M e^{τ|Im z|}`. -/
theorem norm_decayApprox_le (hτ : 0 ≤ τ) (hf : MemBernstein τ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (j : ℕ) (z : ℂ) :
    ‖decayApprox τ f j z‖ ≤ M * Real.exp (τ * |z.im|) := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hc0 : 0 ≤ 1 - 1 / ((j : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hj]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hd0 : 0 ≤ τ / (2 * ((j : ℝ) + 1)) := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 := hf.norm_le hτ hM (((1 - 1 / ((j : ℝ) + 1) : ℝ) : ℂ) * z)
  rw [abs_im_ofReal_mul hc0] at h1
  have h2 := norm_csinc_le_exp_abs_im (((τ / (2 * ((j : ℝ) + 1)) : ℝ) : ℂ) * z)
  rw [abs_im_ofReal_mul hd0] at h2
  rw [decayApprox, norm_mul, norm_pow]
  calc _ ≤ M * Real.exp (τ * ((1 - 1 / ((j : ℝ) + 1)) * |z.im|)) *
        Real.exp (τ / (2 * ((j : ℝ) + 1)) * |z.im|) ^ 2 := by gcongr
    _ = M * Real.exp (τ * |z.im|) := by
        rw [mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
        congr 2
        linear_combination |z.im| * decayApprox_type τ j

/-- Lemma 1.1 (2): `|f_j(z)| e^{-τ|Im z|} ≤ M` if `|f| ≤ M` on `ℝ`. -/
theorem norm_decayApprox_mul_exp_le (hτ : 0 ≤ τ) (hf : MemBernstein τ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (j : ℕ) (z : ℂ) :
    ‖decayApprox τ f j z‖ * Real.exp (-τ * |z.im|) ≤ M := by
  calc _ ≤ M * Real.exp (τ * |z.im|) * Real.exp (-τ * |z.im|) := by
        gcongr
        exact norm_decayApprox_le hτ hf hM j z
    _ = M := by rw [mul_assoc, ← Real.exp_add]; simp

/-- Lemma 1.1 (1): `f_j ∈ 𝓑_τ`. -/
theorem memBernstein_decayApprox (hτ : 0 ≤ τ) (hf : MemBernstein τ f) (j : ℕ) :
    MemBernstein τ (decayApprox τ f j) := by
  obtain ⟨M, -, hM⟩ := hf.exists_bound
  exact memBernstein_of_norm_le (differentiable_decayApprox hf.1 j) hτ
    (norm_decayApprox_le hτ hf hM j)

/-- Lemma 1.1 (3): `f_j` is decaying, with `|f_j(z)| e^{-τ|Im z|} ≤ M (2(j+1)/(τ|z|))²`. -/
theorem isDecaying_decayApprox (hτ : 0 < τ) (hf : MemBernstein τ f) (j : ℕ) :
    IsDecaying τ (decayApprox τ f j) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_bound
  set d : ℝ := τ / (2 * ((j : ℝ) + 1))
  have hd : 0 < d := by positivity
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hc0 : 0 ≤ 1 - 1 / ((j : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hj]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- `|f_j(z)| (d |z|)² ≤ M e^{τ|Im z|}`
  have key : ∀ z : ℂ, ‖decayApprox τ f j z‖ * (d * ‖z‖) ^ 2 ≤ M * Real.exp (τ * |z.im|) := by
    intro z
    have h1 := hf.norm_le hτ.le hM (((1 - 1 / ((j : ℝ) + 1) : ℝ) : ℂ) * z)
    rw [abs_im_ofReal_mul hc0] at h1
    have h2 := norm_csinc_mul_norm_le ((d : ℂ) * z)
    rw [abs_im_ofReal_mul hd.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le] at h2
    rw [decayApprox, norm_mul, norm_pow, mul_assoc, ← mul_pow]
    calc _ ≤ M * Real.exp (τ * ((1 - 1 / ((j : ℝ) + 1)) * |z.im|)) *
          Real.exp (d * |z.im|) ^ 2 := by gcongr
      _ = M * Real.exp (τ * |z.im|) := by
          rw [mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
          congr 2
          linear_combination |z.im| * decayApprox_type τ j
  have hbound : ∀ z : ℂ, z ≠ 0 →
      ‖decayApprox τ f j z‖ * Real.exp (-τ * |z.im|) ≤ M / d ^ 2 * (‖z‖ ^ 2)⁻¹ := by
    intro z hz
    have : 0 < d * ‖z‖ := mul_pos hd (norm_pos_iff.2 hz)
    have e : M / d ^ 2 * (‖z‖ ^ 2)⁻¹ = M / (d * ‖z‖) ^ 2 := by
      rw [mul_pow, ← div_div, div_eq_mul_inv (M / d ^ 2)]
    rw [e, le_div_iff₀ (by positivity)]
    calc ‖decayApprox τ f j z‖ * Real.exp (-τ * |z.im|) * (d * ‖z‖) ^ 2
        = ‖decayApprox τ f j z‖ * (d * ‖z‖) ^ 2 * Real.exp (-τ * |z.im|) := by ring
      _ ≤ M * Real.exp (τ * |z.im|) * Real.exp (-τ * |z.im|) :=
          mul_le_mul_of_nonneg_right (key z) (Real.exp_pos _).le
      _ = M := by rw [mul_assoc, ← Real.exp_add]; simp
  have hlim : Tendsto (fun z : ℂ ↦ M / d ^ 2 * (‖z‖ ^ 2)⁻¹) (cocompact ℂ) (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℂ)))).const_mul
      (M / d ^ 2)
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun z ↦ by positivity) ?_ hlim
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  exact hbound z hz

/-- Lemma 1.1 (4): `f_j → f` pointwise. -/
theorem tendsto_decayApprox (hf : MemBernstein τ f) (z : ℂ) :
    Tendsto (fun j ↦ decayApprox τ f j z) atTop (𝓝 (f z)) := by
  have h0 : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto (fun j : ℕ ↦ (((1 - 1 / ((j : ℝ) + 1) : ℝ) : ℂ) * z)) atTop (𝓝 z) := by
    have := ((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)).mul_const z
    simpa using this
  have hd : Tendsto (fun j : ℕ ↦ (((τ / (2 * ((j : ℝ) + 1)) : ℝ) : ℂ) * z)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ τ / 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h0.const_mul (τ / 2)
    have := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const z
    refine (by simpa using this : Tendsto _ _ _).congr fun j ↦ ?_
    congr 1
    push_cast
    field_simp
  have := ((hf.1.continuous.tendsto z).comp hc).mul
    (((differentiable_csinc.continuous.tendsto 0).comp hd).pow 2)
  simpa [decayApprox] using this

/-! ## §2. Representation of point evaluations (Hahn–Banach) -/

/-- **Hahn–Banach, factored form.** If a linear functional `φ` on `X` satisfies
`|φ x| ≤ C ‖T x‖` for a linear map `T : X → E` into a normed space, then `φ = ψ ∘ T` for some
continuous functional `ψ` on `E` with `‖ψ‖ ≤ C`.  (`φ` descends to `range T` through
`X ⧸ ker T`; then `exists_extension_norm_eq`.) -/
theorem exists_clm_comp_eq_of_norm_le {𝕜 X E : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : X →ₗ[𝕜] E) (φ : X →ₗ[𝕜] 𝕜) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, ‖φ x‖ ≤ C * ‖T x‖) :
    ∃ ψ : E →L[𝕜] 𝕜, ‖ψ‖ ≤ C ∧ ∀ x, ψ (T x) = φ x := by
  have hker : LinearMap.ker T ≤ LinearMap.ker φ := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    have := h x
    rwa [hx, norm_zero, mul_zero, norm_le_zero_iff] at this
  let L : LinearMap.range T →ₗ[𝕜] 𝕜 :=
    (LinearMap.ker T).liftQ φ hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ x, L ⟨T x, LinearMap.mem_range_self T x⟩ = φ x := by
    intro x
    have : T.quotKerEquivRange.symm ⟨T x, LinearMap.mem_range_self T x⟩ =
        Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk T x).symm
    simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, this,
      Submodule.liftQ_apply]
  have hLb : ∀ v, ‖L v‖ ≤ C * ‖v‖ := by
    rintro ⟨_, x, rfl⟩
    rw [hL]
    exact h x
  obtain ⟨ψ, hψ, hψn⟩ := exists_extension_norm_eq (LinearMap.range T) (L.mkContinuous C hLb)
  refine ⟨ψ, hψn ▸ LinearMap.mkContinuous_norm_le _ hC _, fun x ↦ ?_⟩
  have := hψ ⟨T x, LinearMap.mem_range_self T x⟩
  rw [LinearMap.mkContinuous_apply, hL] at this
  exact this

/-- `𝓑_τ` as a `ℂ`-submodule of `ℂ → ℂ`. -/
def bernsteinSubmodule (τ : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | MemBernstein τ f}
  add_mem' hf hg := hf.add hg
  zero_mem' := memBernstein_zero τ
  smul_mem' c _ hf := hf.const_mul c

/-- Norm of a value times a real exponential weight cast to `ℂ` (`simp` would turn the cast
into `cexp`). -/
theorem norm_mul_ofReal_exp (z : ℂ) (t : ℝ) :
    ‖z * (Real.exp t : ℂ)‖ = ‖z‖ * Real.exp t := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The weighted restriction `R f = (f(λ) e^{-τ|Im λ|})_{λ ∈ Λ}`, as an element of `ℓ^∞(Λ)`, on a
submodule `D ⊆ 𝓑_τ`. -/
private def samplingOp (hτ : 0 ≤ τ) (Λ : Set ℂ) (D : Submodule ℂ (ℂ → ℂ))
    (hD : ∀ f ∈ D, MemBernstein τ f) : D →ₗ[ℂ] lp (fun _ : Λ ↦ ℂ) ∞ where
  toFun f := ⟨fun w ↦ (f : ℂ → ℂ) w * Real.exp (-τ * |(w : ℂ).im|), memℓp_infty <| by
    obtain ⟨M, -, hM⟩ := (hD f f.property).exists_bound
    refine ⟨M, ?_⟩
    rintro _ ⟨w, rfl⟩
    dsimp only
    rw [norm_mul_ofReal_exp]
    exact (hD f f.property).norm_mul_exp_le hτ hM w⟩
  map_add' f g := lp.ext <| funext fun w ↦ by
    change ((f + g : D) : ℂ → ℂ) w * _ = (f : ℂ → ℂ) w * _ + (g : ℂ → ℂ) w * _
    rw [Submodule.coe_add, Pi.add_apply, add_mul]
  map_smul' c f := lp.ext <| funext fun w ↦ by
    change ((c • f : D) : ℂ → ℂ) w * _ = c * ((f : ℂ → ℂ) w * _)
    rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem samplingOp_apply (hτ : 0 ≤ τ) (Λ : Set ℂ) (D : Submodule ℂ (ℂ → ℂ))
    (hD : ∀ f ∈ D, MemBernstein τ f) (f : D) (w : Λ) :
    samplingOp hτ Λ D hD f w = (f : ℂ → ℂ) w * Real.exp (-τ * |(w : ℂ).im|) :=
  rfl

/-- **Lemma 2.1, coefficients and truncation estimate, on a submodule `D ⊆ 𝓑_τ`.** If every
`f ∈ D` satisfies the sampling inequality at `x₀` (`|f(x₀)| ≤ C B` whenever `|f| e^{-τ|Im|} ≤ B` on
`Λ`), there are coefficients `a : Λ → ℂ` with `∑_{λ ∈ F} |a(λ)| ≤ C` for every finite `F`, such
that for every `f ∈ D`, every finite `F ⊆ Λ` and every `ε ≥ 0` bounding `|f| e^{-τ|Im|}` on
`Λ ∖ F`: `|f(x₀) − ∑_{λ ∈ F} a(λ) f(λ) e^{-τ|Im λ|}| ≤ C ε`.  (Hahn–Banach on `ℓ^∞(Λ)`;
`a(λ) = ψ(e_λ)`.)  `D = bernsteinSubmodule τ` gives `IsSamplingConst.exists_coeff`; M17 §3 uses
the decaying functions. -/
theorem exists_coeff_of_submodule (hτ : 0 ≤ τ) {Λ : Set ℂ} {C : ℝ≥0}
    (D : Submodule ℂ (ℂ → ℂ)) (hD : ∀ f ∈ D, MemBernstein τ f) (x₀ : ℝ)
    (hC : ∀ f ∈ D, ∀ B : ℝ, 0 ≤ B → (∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) →
      ‖f x₀‖ ≤ C * B) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      ∀ f ∈ D, ∀ (F : Finset Λ) {ε : ℝ}, 0 ≤ ε →
        (∀ w : Λ, w ∉ F → ‖f w‖ * Real.exp (-τ * |(w : ℂ).im|) ≤ ε) →
        ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖ ≤ C * ε := by
  classical
  let T := samplingOp hτ Λ D hD
  let φ : D →ₗ[ℂ] ℂ := LinearMap.proj (R := ℂ) (φ := fun _ : ℂ ↦ ℂ) (x₀ : ℂ) ∘ₗ D.subtype
  have hφ : ∀ f, ‖φ f‖ ≤ C * ‖T f‖ := fun f ↦
    hC f f.property _ (norm_nonneg (T f)) fun w hw ↦ by
      have := lp.norm_apply_le_norm ENNReal.top_ne_zero (T f) ⟨w, hw⟩
      rwa [samplingOp_apply, norm_mul_ofReal_exp] at this
  obtain ⟨ψ, hψC, hψ⟩ := exists_clm_comp_eq_of_norm_le T φ C.coe_nonneg hφ
  set a : Λ → ℂ := fun w ↦ ψ (lp.single ∞ w 1)
  -- `ψ (∑_F c_λ e_λ) = ∑_F c_λ a_λ`, and the coordinates of `∑_F c_λ e_λ`
  have hψsum : ∀ (F : Finset Λ) (c : Λ → ℂ),
      ψ (∑ w ∈ F, lp.single ∞ w (c w)) = ∑ w ∈ F, c w * a w := by
    intro F c
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hs : (lp.single ∞ w (c w) : lp (fun _ : Λ ↦ ℂ) ∞) = c w • lp.single ∞ w (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul]
  have hcoord : ∀ (F : Finset Λ) (c : Λ → ℂ) (i : Λ),
      (∑ w ∈ F, lp.single ∞ w (c w)) i = if i ∈ F then c i else 0 := by
    intro F c i
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp [lp.single_apply, Pi.single_apply]
  refine ⟨a, fun F ↦ ?_, fun f hf F ε hε hF ↦ ?_⟩
  · -- (i) test against `v = ∑_F (|a_λ|/a_λ) e_λ`, `‖v‖ ≤ 1`
    set c : Λ → ℂ := fun w ↦ if a w = 0 then 0 else (‖a w‖ : ℂ) / a w with hc
    have hc1 : ∀ w, ‖c w‖ ≤ 1 := fun w ↦ by by_cases h : a w = 0 <;> simp [hc, h]
    have hca : ∀ w, c w * a w = (‖a w‖ : ℂ) := fun w ↦ by
      by_cases h : a w = 0 <;> simp [hc, h]
    have hv : ‖∑ w ∈ F, lp.single ∞ w (c w)‖ ≤ 1 :=
      lp.norm_le_of_forall_le zero_le_one fun i ↦ by
        rw [hcoord]
        split_ifs
        · exact hc1 i
        · simp
    have h1 := ψ.le_opNorm (∑ w ∈ F, lp.single ∞ w (c w))
    rw [hψsum] at h1
    simp_rw [hca] at h1
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
    calc ∑ w ∈ F, ‖a w‖ ≤ ‖ψ‖ * ‖∑ w ∈ F, lp.single ∞ w (c w)‖ := h1
      _ ≤ C * 1 := mul_le_mul hψC hv (norm_nonneg _) C.coe_nonneg
      _ = C := mul_one _
  · -- (ii) `|f(x₀) − ∑_F a R f| = |ψ (R f − ∑_F (R f)_λ e_λ)| ≤ C ε`
    set g : D := ⟨f, hf⟩
    set v := ∑ w ∈ F, lp.single ∞ w (T g w)
    have hTg : ψ (T g) = f x₀ := hψ g
    have hv : ψ v = ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|)) := by
      rw [hψsum]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl
    have hdiff : ‖T g - v‖ ≤ ε := lp.norm_le_of_forall_le hε fun i ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, hcoord]
      split_ifs with hi
      · simpa using hε
      · rw [samplingOp_apply, sub_zero, norm_mul_ofReal_exp]
        exact hF i hi
    calc ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖
        = ‖ψ (T g - v)‖ := by rw [map_sub, hTg, hv]
      _ ≤ ‖ψ‖ * ‖T g - v‖ := ψ.le_opNorm _
      _ ≤ C * ε := mul_le_mul hψC hdiff (norm_nonneg _) C.coe_nonneg

/-- **Lemma 2.1, coefficients and truncation estimate.** A sampling sequence with constant `C`
carries coefficients `a : Λ → ℂ` with `∑_{λ ∈ F} |a(λ)| ≤ C` for every finite `F`, such that for
**every** `f ∈ 𝓑_τ`, every finite `F ⊆ Λ` and every `ε ≥ 0` bounding `|f| e^{-τ|Im|}` on
`Λ ∖ F`: `|f(x₀) − ∑_{λ ∈ F} a(λ) f(λ) e^{-τ|Im λ|}| ≤ C ε`.  (`exists_coeff_of_submodule` with
`D = 𝓑_τ`.) -/
theorem IsSamplingConst.exists_coeff (hτ : 0 ≤ τ) {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (x₀ : ℝ) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      ∀ f, MemBernstein τ f → ∀ (F : Finset Λ) {ε : ℝ}, 0 ≤ ε →
        (∀ w : Λ, w ∉ F → ‖f w‖ * Real.exp (-τ * |(w : ℂ).im|) ≤ ε) →
        ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖ ≤ C * ε :=
  exists_coeff_of_submodule hτ (bernsteinSubmodule τ) (fun _ hf ↦ hf) x₀ fun f hf _ hB0 hB ↦ by
    simpa using hC.norm_mul_exp_le hf hB0 hB (x₀ : ℂ)

/-- **From the truncation estimate to the series.**  If `Λ` is locally finite, `f` is decaying,
and the truncation estimate of `exists_coeff_of_submodule` holds for `f`, then
`f(x₀) = ∑_{λ ∈ Λ} a(λ) f(λ) e^{-τ|Im λ|}`. -/
theorem hasSum_of_truncation {Λ : Set ℂ} (hfin : ∀ R : ℝ, (Λ ∩ closedBall 0 R).Finite)
    {C : ℝ≥0} {a : Λ → ℂ} {x₀ : ℝ} (hdec : IsDecaying τ f)
    (hest : ∀ (F : Finset Λ) {ε : ℝ}, 0 ≤ ε →
      (∀ w : Λ, w ∉ F → ‖f w‖ * Real.exp (-τ * |(w : ℂ).im|) ≤ ε) →
      ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖ ≤ C * ε) :
    HasSum (fun w : Λ ↦ a w * (f w * Real.exp (-τ * |(w : ℂ).im|))) (f x₀) := by
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  -- `η` with `C η < ε`, and `R` beyond which `|f| e^{-τ|Im|} ≤ η`
  set η : ℝ := ε / (C + 1) with hη_def
  have hη : 0 < η := by positivity
  have hCη : (C : ℝ) * η < ε := by
    rw [hη_def, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨R, hR⟩ := hdec.exists_norm_mul_exp_le hη
  -- the finitely many points of `Λ` in `closedBall 0 R`
  have hfinR : {w : Λ | (w : ℂ) ∈ Λ ∩ closedBall 0 R}.Finite :=
    (hfin R).preimage Subtype.val_injective.injOn
  refine ⟨hfinR.toFinset, fun F hF ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (hest F hη.le fun w hw ↦ hR w ?_) hCη
  by_contra h
  exact hw (hF (hfinR.mem_toFinset.2 ⟨w.property, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩))

/-- **Lemma 2.1** (Hahn–Banach replaces balayage).  Let `Λ` be locally finite and sampling for
`𝓑_τ` with constant `C`, and `x₀ ∈ ℝ`.  There are `a : Λ → ℂ` with `∑_{λ ∈ F} |a(λ)| ≤ C` for
every finite `F` such that:
* (truncation) `|f(x₀) − ∑_{λ ∈ F} a(λ) f(λ) e^{-τ|Im λ|}| ≤ C ε` for every `f ∈ 𝓑_τ`, finite
  `F` and `ε ≥ 0` with `|f| e^{-τ|Im|} ≤ ε` on `Λ ∖ F`;
* (representation) `f(x₀) = ∑_{λ ∈ Λ} a(λ) f(λ) e^{-τ|Im λ|}` for every decaying `f ∈ 𝓑_τ`. -/
theorem IsSamplingConst.exists_representation (hτ : 0 ≤ τ) {Λ : Set ℂ}
    (hfin : ∀ R : ℝ, (Λ ∩ closedBall 0 R).Finite) {C : ℝ≥0} (hC : IsSamplingConst τ Λ C)
    (x₀ : ℝ) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      (∀ f, MemBernstein τ f → ∀ (F : Finset Λ) {ε : ℝ}, 0 ≤ ε →
        (∀ w : Λ, w ∉ F → ‖f w‖ * Real.exp (-τ * |(w : ℂ).im|) ≤ ε) →
        ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖ ≤ C * ε) ∧
      ∀ f, MemBernstein τ f → IsDecaying τ f →
        HasSum (fun w : Λ ↦ a w * (f w * Real.exp (-τ * |(w : ℂ).im|))) (f x₀) := by
  obtain ⟨a, ha, hest⟩ := hC.exists_coeff hτ x₀
  exact ⟨a, ha, hest, fun f hf hdec ↦ hasSum_of_truncation hfin hdec fun F _ hε hF ↦
    hest f hf F hε hF⟩

end OCS
