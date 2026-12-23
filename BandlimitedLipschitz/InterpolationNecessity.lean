/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Sampling
public import BandlimitedLipschitz.Interpolation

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
  sorry

/-- **Claim 8**, for limits of sequences along an ultrafilter and for a family of sequences: the
form that the proof of Claim 9 needs. -/
protected theorem InterpWith.ultraLimit {ι : Type*} {𝒰 : Ultrafilter ι} {L : ι → Set ℝ} (hτ : 0 ≤ τ)
    (hδ : 0 < δ) (hs : ∀ i, SepWith (L i) δ) (h : ∀ i, InterpWith τ (L i) K) :
    InterpWith τ (ultraLimit 𝒰 L) K := by
  sorry

/-- **Claim 8.** A weak limit of translates of a separated interpolating sequence is interpolating,
with `K₀(Γ) ≤ K₀(Λ)`. -/
theorem IsInterpolating.of_mem_weakLimits (hτ : 0 < τ) (h : IsInterpolating τ Λ)
    (hΛ : IsSeparated Λ) {Γ : Set ℝ} (hΓ : Γ ∈ weakLimits Λ) :
    IsInterpolating τ Γ ∧ interpConst τ Γ ≤ interpConst τ Λ := by
  sorry

/-- First part of the proof of Claim 9: `ρ_Λ(ξ) > 0` for `ξ ∉ Λ`. -/
theorem IsInterpolating.exists_ne_zero (hτ : 0 < τ) (h : IsInterpolating τ Λ)
    (hΛ : IsSeparated Λ) {ξ : ℝ} (hξ : ξ ∉ Λ) :
    ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = 0) ∧ F ξ ≠ 0 := by
  sorry

/-- An interpolating sequence and one more point are an interpolating sequence. -/
protected theorem IsInterpolating.insert (hτ : 0 < τ) (h : IsInterpolating τ Λ) (hΛ : IsSeparated Λ)
    (ξ : ℝ) : IsInterpolating τ (insert ξ Λ) := by
  sorry

/-- **Claim 9**, uniform in the sequence: the constant `κ` depends only on `τ`, on the separation
constant, on the interpolation constant and on the distance. The paper states it for one sequence
and uses it for the sequences `Λ ∪ {ξ}`. -/
theorem exists_forall_le_norm (hτ : 0 < τ) (hδ : 0 < δ) (K : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (Λ : Set ℝ) (ξ : ℝ), SepWith Λ δ → InterpWith τ Λ K →
      (∀ x ∈ Λ, d ≤ |ξ - x|) → ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = 0) ∧
        (∀ x : ℝ, ‖deriv F x‖ ≤ 1) ∧ κ ≤ ‖F ξ‖ := by
  sorry

/-- **Claim 9** as in the paper, (7): `ρ_Λ(ξ) > κ` if `dist(ξ, Λ) > α'`. -/
theorem IsInterpolating.exists_lt_rho (hτ : 0 < τ) (h : IsInterpolating τ Λ) (hΛ : IsSeparated Λ)
    {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ ξ : ℝ, (∀ x ∈ Λ, d < |ξ - x|) → κ < rho τ Λ ξ := by
  sorry

/-- **Claim 7**, uniform in the sequence: `K₀(Λ ∪ {ξ})` is bounded in terms of `τ`, the separation,
`K₀(Λ)` and the distance of `ξ` to `Λ`. -/
theorem exists_interpWith_insert (hτ : 0 < τ) (hδ : 0 < δ) (K : ℝ) {d D : ℝ} (hd : 0 < d) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (Λ : Set ℝ) (ξ : ℝ), SepWith Λ δ → InterpWith τ Λ K →
      (∀ x ∈ Λ, d ≤ |ξ - x|) → (∃ x ∈ Λ, |ξ - x| ≤ D) → InterpWith τ (insert ξ Λ) K' := by
  sorry

/-- The functions `f_λ` of (4) and (5). -/
theorem IsInterpolating.exists_dual_functions (hτ : 0 < τ) (h : IsInterpolating τ Λ)
    (hΛ : IsSeparated Λ) :
    ∃ C : ℝ, ∀ l ∈ Λ, ∃ f : ℂ → ℂ, MemBernstein τ f ∧ f l = 1 ∧ (∀ x ∈ Λ, x ≠ l → f x = 0) ∧
      ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x - l| ^ 2) := by
  sorry

/-- p. 313: a separated interpolating sequence for `B¹_τ` is interpolating for `B_τ`. -/
theorem IsInterpolating.exists_memBernstein (hτ : 0 < τ) (h : IsInterpolating τ Λ)
    (hΛ : IsSeparated Λ) {b : ℝ → ℂ} (hb : ∃ M : ℝ, ∀ x ∈ Λ, ‖b x‖ ≤ M) :
    ∃ f, MemBernstein τ f ∧ ∀ x ∈ Λ, f x = b x := by
  sorry

/-- **Theorem 1, necessity of the density condition.** -/
theorem IsInterpolating.upperDensity_lt (hτ : 0 < τ) (h : IsInterpolating τ Λ) :
    upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  sorry

end BandLip
