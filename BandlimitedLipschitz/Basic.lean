/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Defs

/-!
# The spaces `B_τ` and `B¹_τ`

Working forms with real constants (`LipOn`, `SampWith`, `InterpWith`), Bernstein's inequality,
divided differences, normal families. See `blueprint/M01_Basic.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ K M ε : ℝ} {F f : ℂ → ℂ} {Λ : Set ℝ} {a : ℝ → ℂ}

/-- `a` is Lipschitz on `Λ` with constant `M`; for `M ≥ 0` this is `‖a‖ ≤ M` in `ℓ^∞_1(Λ)`. -/
def LipOn (Λ : Set ℝ) (a : ℝ → ℂ) (M : ℝ) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, ‖a x - a y‖ ≤ M * |x - y|

/-- `Λ` is sampling for `B¹_τ` with constant `K`. -/
def SampWith (τ : ℝ) (Λ : Set ℝ) (K : ℝ) : Prop :=
  ∀ F : ℂ → ℂ, MemLip τ F → ∀ M : ℝ, 0 ≤ M → LipOn Λ (fun x ↦ F x) M →
    ∀ x : ℝ, ‖deriv F x‖ ≤ K * M

/-- `Λ` is interpolating for `B¹_τ` with constant `K`. -/
def InterpWith (τ : ℝ) (Λ : Set ℝ) (K : ℝ) : Prop :=
  ∀ (a : ℝ → ℂ) (M : ℝ), 0 ≤ M → LipOn Λ a M →
    ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = a x) ∧ ∀ x : ℝ, ‖deriv F x‖ ≤ K * M

/-- An interpolation constant is not negative. -/
theorem InterpWith.nonneg {K : ℝ} (h : InterpWith τ Λ K) : 0 ≤ K := by
  obtain ⟨F, -, -, hF⟩ := h 0 1 zero_le_one (fun x _ y _ ↦ by simp)
  simpa using (norm_nonneg _).trans (hF 0)

/-! ### The norms -/

theorem lipNorm_le_ofReal_iff (hM : 0 ≤ M) :
    lipNorm F ≤ ENNReal.ofReal M ↔ ∀ x : ℝ, ‖deriv F x‖ ≤ M := by
  sorry

theorem divDiffNorm_le_ofReal_iff (hM : 0 ≤ M) :
    divDiffNorm Λ a ≤ ENNReal.ofReal M ↔ LipOn Λ a M := by
  sorry

theorem MemLip.lipNorm_ne_top (hF : MemLip τ F) : lipNorm F ≠ ∞ := by
  sorry

theorem divDiffNorm_mono {Γ : Set ℝ} (h : Λ ⊆ Γ) : divDiffNorm Λ a ≤ divDiffNorm Γ a := by
  sorry

/-- The two definitions of `ℓ^∞_1(Λ)` (pp. 308–309) agree for an increasing sequence. -/
theorem seqDivDiffNorm_eq_divDiffNorm {l : ℤ → ℝ} (hl : StrictMono l) (a : ℝ → ℂ) :
    seqDivDiffNorm l (fun n ↦ a (l n)) = divDiffNorm (range l) a := by
  sorry

theorem isSampling_iff_exists_sampWith : IsSampling τ Λ ↔ ∃ K : ℝ, 0 ≤ K ∧ SampWith τ Λ K := by
  sorry

theorem samplingConst_le_ofReal_iff (hK : 0 ≤ K) :
    samplingConst τ Λ ≤ ENNReal.ofReal K ↔ SampWith τ Λ K := by
  sorry

theorem isSampling_iff_samplingConst_ne_top : IsSampling τ Λ ↔ samplingConst τ Λ ≠ ∞ := by
  sorry

theorem InterpWith.isInterpolating (h : InterpWith τ Λ K) : IsInterpolating τ Λ := by
  sorry

/-! ### Algebra of the spaces -/

protected theorem MemBernstein.deriv (hτ : 0 ≤ τ) (hf : MemBernstein τ f) :
    MemBernstein τ (deriv f) := by
  sorry

/-- p. 308: `B_τ ⊆ B¹_τ`. -/
theorem MemBernstein.memLip (hτ : 0 ≤ τ) (hf : MemBernstein τ f) : MemLip τ f := by
  sorry

/-- p. 308: `f(x) = x` belongs to `B¹_τ`. -/
theorem memLip_id (hτ : 0 ≤ τ) : MemLip τ (fun z ↦ z) := by
  sorry

/-- p. 308: `f(x) = x` does not belong to `B_τ`. -/
theorem not_memBernstein_id : ¬ MemBernstein τ (fun z ↦ z) := by
  sorry

theorem memLip_const (hτ : 0 ≤ τ) (c : ℂ) : MemLip τ (fun _ ↦ c) := by
  sorry

theorem MemLip.add {G : ℂ → ℂ} (hF : MemLip τ F) (hG : MemLip τ G) :
    MemLip τ (fun z ↦ F z + G z) := by
  sorry

theorem MemLip.const_mul (hF : MemLip τ F) (c : ℂ) : MemLip τ (fun z ↦ c * F z) := by
  sorry

/-- Translations and dilations: `z ↦ F (r z + s)` is in `B¹_{r τ}`. -/
theorem MemLip.comp_affine (hF : MemLip τ F) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MemLip (r * τ) (fun z ↦ F (r * z + s)) := by
  sorry

/-- `z ↦ conj (F (conj z))` is in `B¹_τ`. -/
theorem MemLip.conj_conj (hF : MemLip τ F) :
    MemLip τ (fun z ↦ (starRingEnd ℂ) (F ((starRingEnd ℂ) z))) := by
  sorry

theorem MemLip.mono {σ : ℝ} (hF : MemLip τ F) (h : τ ≤ σ) : MemLip σ F := by
  sorry

/-- A function of `B¹_τ` has exponential type at most `τ`. -/
theorem MemLip.isExpTypeLE (hτ : 0 ≤ τ) (hF : MemLip τ F) : IsExpTypeLE τ F := by
  sorry

/-- An entire function of type at most `τ` with bounded derivative on `ℝ` is in `B¹_τ`. -/
theorem memLip_of_isExpTypeLE (hd : Differentiable ℂ F) (ht : IsExpTypeLE τ F)
    (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) : MemLip τ F := by
  sorry

/-! ### Inequalities -/

/-- **Bernstein's inequality**, with the sharp constant. -/
theorem MemBernstein.norm_deriv_le (hτ : 0 ≤ τ) (hf : MemBernstein τ f)
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) : ‖_root_.deriv f x‖ ≤ τ * M := by
  sorry

theorem MemLip.norm_deriv_le (hF : MemLip τ F) (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) (z : ℂ) :
    ‖deriv F z‖ ≤ M * Real.exp (τ * |z.im|) := by
  sorry

theorem MemLip.norm_sub_le (hF : MemLip τ F) (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) (x y : ℝ) :
    ‖F x - F y‖ ≤ M * |x - y| := by
  sorry

theorem MemLip.norm_sub_le_strip (hτ : 0 ≤ τ) (hF : MemLip τ F) (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M)
    {A : ℝ} {z w : ℂ} (hz : |z.im| ≤ A) (hw : |w.im| ≤ A) :
    ‖F z - F w‖ ≤ M * Real.exp (τ * A) * ‖z - w‖ := by
  sorry

/-- p. 309: the restriction to `Λ` of `F ∈ B¹_τ` is in `ℓ^∞_1(Λ)`. -/
theorem MemLip.divDiffNorm_le (hF : MemLip τ F) (Λ : Set ℝ) :
    divDiffNorm Λ (fun x ↦ F x) ≤ lipNorm F := by
  sorry

/-- **Perturbation of a divided difference**: if the two points move at most `ε`, the divided
difference of `F` moves at most `τ ε ‖F‖`. This is the common core of Claims 3, 4 and 6. -/
theorem MemLip.norm_divDiff_sub_divDiff_le (hτ : 0 ≤ τ) (hF : MemLip τ F)
    (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) {x y x' y' : ℝ} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (hx : |x - x'| ≤ ε) (hy : |y - y'| ≤ ε) :
    ‖(F y - F x) / ((y : ℂ) - x) - (F y' - F x') / ((y' : ℂ) - x')‖ ≤ τ * ε * M := by
  sorry

/-- Division by a zero: `F(z) / (z - t)` is in `B_τ`, bounded by `‖F‖` on `ℝ`. -/
theorem MemLip.dslope_memBernstein (hτ : 0 ≤ τ) (hF : MemLip τ F) (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M)
    {t : ℝ} (ht : F t = 0) :
    MemBernstein τ (dslope F t) ∧ ∀ x : ℝ, ‖dslope F t x‖ ≤ M := by
  sorry

/-! ### Normal families -/

/-- **Normal families in `B¹_τ`.** Along an ultrafilter, functions with `‖F i‖ ≤ M` and
`|F i 0| ≤ A` converge locally uniformly, with their derivatives, to a function of `B¹_τ` with
the same bounds. -/
theorem MemLip.exists_tendstoLocallyUniformly {ι : Type*} (𝒰 : Ultrafilter ι) (hτ : 0 ≤ τ)
    {F : ι → ℂ → ℂ} (hF : ∀ i, MemLip τ (F i)) {A : ℝ}
    (hM : ∀ i, ∀ x : ℝ, ‖deriv (F i) x‖ ≤ M) (hA : ∀ i, ‖F i 0‖ ≤ A) :
    ∃ G : ℂ → ℂ, MemLip τ G ∧ (∀ x : ℝ, ‖deriv G x‖ ≤ M) ∧
      TendstoLocallyUniformly F G (𝒰 : Filter ι) ∧
      TendstoLocallyUniformly (fun i ↦ deriv (F i)) (deriv G) (𝒰 : Filter ι) := by
  sorry

end BandLip
