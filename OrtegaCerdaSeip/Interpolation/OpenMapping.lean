/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Interpolation.Basic

/-!
# M09 (Interpolation) — The interpolation constant (open mapping theorem)

See `blueprint/M09_InterpBasics.md`, §1.6.

p. 403: "if `Λ` is interpolating, there exists a positive constant `K` such that `f(λ_k) = a_k` can
be solved with `‖f‖ ≤ K sup_k |a_k| e^{-τ|Im λ_k|}`; this follows from an argument based on the
open mapping theorem."

Model.  `𝓑_τ` is realised as the subspace `bernsteinWeighted τ` of the Banach space `ℂ →ᵇ ℂ`,
`g = f e^{-τ|Im z|}` with `f ∈ 𝓑_τ`.  By Phragmén–Lindelöf its norm `sup_ℂ |f| e^{-τ|Im z|}` is
`sup_ℝ |f|`, the paper's norm.  It is closed (locally uniform limits of entire functions are
entire), hence complete.  The restriction map `g ↦ (g(λ))_{λ ∈ Λ}` into `ℓ^∞(Λ)`
(`lp (fun _ : Λ ↦ ℂ) ∞`) is linear, of norm `≤ 1`, and surjective when `Λ` is interpolating;
`ContinuousLinearMap.exists_preimage_norm_le` gives the constant.  The weighted model avoids
choosing the entire extension of a function on `ℝ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace OCS

/-- `𝓑_τ` in the weighted model: `{g = f e^{-τ|Im z|} : f ∈ 𝓑_τ}` as a subspace of `ℂ →ᵇ ℂ`. -/
def bernsteinWeighted (τ : ℝ) : Submodule ℂ (ℂ →ᵇ ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, MemBernstein τ f ∧ ∀ z, g z = f z * Real.exp (-τ * |z.im|)}
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
    exact ⟨f₁ + f₂, hf₁.add hf₂, fun z ↦ by simp [h₁, h₂, add_mul]⟩
  zero_mem' := ⟨fun _ ↦ 0, memBernstein_zero τ, fun z ↦ by simp⟩
  smul_mem' := by
    rintro c g ⟨f, hf, h⟩
    exact ⟨fun z ↦ c * f z, hf.const_mul c, fun z ↦ by simp [h, mul_assoc]⟩

variable {τ : ℝ}

/-- Every `f ∈ 𝓑_τ` gives an element of the weighted model (bounded by Phragmén–Lindelöf). -/
theorem exists_mem_bernsteinWeighted (hτ : 0 ≤ τ) {f : ℂ → ℂ} (hf : MemBernstein τ f) :
    ∃ g ∈ bernsteinWeighted τ, ∀ z, g z = f z * Real.exp (-τ * |z.im|) := by
  obtain ⟨M, -, hM⟩ := hf.exists_bound
  have hc : Continuous (fun z : ℂ ↦ f z * (Real.exp (-τ * |z.im|) : ℂ)) := by
    have := hf.1.continuous
    fun_prop
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc M fun z ↦ ?_,
    ⟨f, hf, fun z ↦ rfl⟩, fun z ↦ rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hf.norm_mul_exp_le hτ hM z

/-- **Completeness of `𝓑_τ`** (p. 401): the weighted model is closed in `ℂ →ᵇ ℂ`. -/
theorem isClosed_bernsteinWeighted (hτ : 0 ≤ τ) :
    IsClosed (bernsteinWeighted τ : Set (ℂ →ᵇ ℂ)) := by
  refine isClosed_of_closure_subset fun g hg ↦ ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hg
  choose f hf hfu using hu
  -- `f n = u n · e^{τ|Im|}`
  have hexp : ∀ z : ℂ, Real.exp (-τ * |z.im|) * Real.exp (τ * |z.im|) = 1 := fun z ↦ by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hfn : ∀ n z, f n z = u n z * Real.exp (τ * |z.im|) := fun n z ↦ by
    rw [hfu n z, mul_assoc, ← ofReal_mul, hexp, ofReal_one, mul_one]
  set F : ℂ → ℂ := fun z ↦ g z * Real.exp (τ * |z.im|) with hFdef
  -- `f n → F` locally uniformly
  have hT : TendstoLocallyUniformlyOn f F atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    rintro L - hL
    obtain ⟨R, hR⟩ := hL.isBounded.exists_norm_le
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hpos : 0 < Real.exp (τ * R) := Real.exp_pos _
    filter_upwards [Metric.tendsto_nhds.1 hlim (ε / Real.exp (τ * R)) (div_pos hε hpos)]
      with n hn z hz
    have h1 : F z - f n z = (g z - u n z) * Real.exp (τ * |z.im|) := by
      rw [hfn, hFdef, sub_mul]
    have h2 : Real.exp (τ * |z.im|) ≤ Real.exp (τ * R) := by
      gcongr
      exact (Complex.abs_im_le_norm z).trans (hR z hz)
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc ‖g z - u n z‖ * Real.exp (τ * |z.im|) ≤ dist (u n) g * Real.exp (τ * R) := by
          gcongr
          rw [← dist_eq_norm, dist_comm]
          exact BoundedContinuousFunction.dist_coe_le_dist z
      _ < ε / Real.exp (τ * R) * Real.exp (τ * R) := by gcongr
      _ = ε := div_mul_cancel₀ _ hpos.ne'
  have hd : Differentiable ℂ F := differentiableOn_univ.1
    (hT.differentiableOn (Eventually.of_forall fun n ↦ (hf n).1.differentiableOn) isOpen_univ)
  have hb : ∀ z, ‖F z‖ ≤ ‖g‖ * Real.exp (τ * |z.im|) := fun z ↦ by
    simp only [hFdef, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    gcongr
    exact g.norm_coe_le_norm z
  refine ⟨F, memBernstein_of_norm_le hd hτ hb, fun z ↦ ?_⟩
  rw [hFdef, mul_assoc, ← ofReal_mul, mul_comm (Real.exp _), hexp, ofReal_one, mul_one]

theorem completeSpace_bernsteinWeighted (hτ : 0 ≤ τ) : CompleteSpace (bernsteinWeighted τ) := by
  have := isClosed_bernsteinWeighted hτ
  exact IsClosed.completeSpace_coe

/-- **The interpolation constant** (p. 403, open mapping theorem). -/
theorem exists_isInterpolatingWithConst (hτ : 0 ≤ τ) {Λ : Set ℂ} (h : IsInterpolating τ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ IsInterpolatingWithConst τ Λ K := by
  classical
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, isInterpolatingWithConst_empty τ⟩
  have := completeSpace_bernsteinWeighted hτ
  let E := bernsteinWeighted τ
  let F := lp (fun _ : Λ ↦ ℂ) ∞
  -- the restriction map `g ↦ (g(λ))_{λ ∈ Λ}`, of norm `≤ 1`
  let L : E →ₗ[ℂ] F :=
    { toFun := fun g ↦ ⟨fun w ↦ (g : ℂ →ᵇ ℂ) w,
        memℓp_infty ⟨‖(g : ℂ →ᵇ ℂ)‖, by
          rintro _ ⟨w, rfl⟩; exact (g : ℂ →ᵇ ℂ).norm_coe_le_norm w⟩⟩
      map_add' := fun g₁ g₂ ↦ by ext w; rfl
      map_smul' := fun c g ↦ by ext w; rfl }
  let T : E →L[ℂ] F := L.mkContinuous 1 fun g ↦ by
    rw [one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun w ↦ ?_
    exact (g : ℂ →ᵇ ℂ).norm_coe_le_norm w
  -- surjectivity: interpolate `y(λ) e^{τ|Im λ|}`
  have surj : Function.Surjective T := by
    intro y
    let a : ℂ → ℂ := fun z ↦ if hz : z ∈ Λ then y ⟨z, hz⟩ * Real.exp (τ * |z.im|) else 0
    obtain ⟨f, hf, hfa⟩ := h a ⟨‖y‖, fun w hw ↦ by
      simp only [a, hw, ↓reduceDIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
      have : τ * |w.im| + -τ * |w.im| = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero y ⟨w, hw⟩⟩
    obtain ⟨g, hg, hgf⟩ := exists_mem_bernsteinWeighted hτ hf
    refine ⟨⟨g, hg⟩, ?_⟩
    ext w
    change g w = y w
    rw [hgf, hfa w w.property]
    simp only [a, w.property, ↓reduceDIte]
    push_cast
    have h0 : (τ : ℂ) * ((|(w : ℂ).im| : ℝ) : ℂ) + -(τ : ℂ) * ((|(w : ℂ).im| : ℝ) : ℂ) = 0 := by
      ring
    rw [mul_assoc, ← Complex.exp_add, h0, Complex.exp_zero, mul_one]
  -- the open mapping theorem
  obtain ⟨C, hC0, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le T surj
  refine ⟨C, hC0.le, fun a M ha ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := hne
  have hM : 0 ≤ M := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (ha w₀ hw₀)
  let y : F := ⟨fun w ↦ a w * Real.exp (-τ * |(w : ℂ).im|), memℓp_infty ⟨M, by
    rintro _ ⟨w, rfl⟩
    simpa [norm_mul, Complex.norm_exp] using ha w w.property⟩⟩
  obtain ⟨g, hTg, hgn⟩ := hC y
  obtain ⟨f, hf, hgf⟩ := g.property
  refine ⟨f, hf, fun w hw ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ((g : ℂ →ᵇ ℂ) w) = a w * Real.exp (-τ * |w.im|) := by
      have := congrArg (fun v : F ↦ (v : ∀ _ : Λ, ℂ) ⟨w, hw⟩) hTg
      simpa [T, L, y] using this
    rw [hgf] at h1
    exact mul_right_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h1
  · have hy : ‖y‖ ≤ M := lp.norm_le_of_forall_le hM fun w ↦ by
      simpa [y, norm_mul, Complex.norm_exp] using ha w w.property
    have := (g : ℂ →ᵇ ℂ).norm_coe_le_norm x
    rw [hgf] at this
    simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, Complex.ofReal_one,
      mul_one] at this
    calc ‖f x‖ ≤ ‖(g : ℂ →ᵇ ℂ)‖ := this
      _ = ‖g‖ := rfl
      _ ≤ C * ‖y‖ := hgn
      _ ≤ C * M := by gcongr

theorem isInterpolating_iff_exists_isInterpolatingWithConst (hτ : 0 ≤ τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔ ∃ K : ℝ, IsInterpolatingWithConst τ Λ K :=
  ⟨fun h ↦ (exists_isInterpolatingWithConst hτ h).imp fun _ hK ↦ hK.2,
    fun ⟨_, hK⟩ ↦ hK.isInterpolating⟩

end OCS
