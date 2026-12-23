/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.InterpolationNecessity
public import BandlimitedLipschitz.InterpolationSufficiency
public import BandlimitedLipschitz.Traces
public import BandlimitedLipschitz.Zeros

/-!
# Main theorems

Theorems 1, 2 and 4 of the paper as they are printed, for the type `π`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

/-- **Theorem 1.** `Λ ⊆ ℝ` is interpolating for `B¹_π` if and only if it is a union of two disjoint
separated sequences and `D⁺(Λ) < 1`. -/
theorem theorem1 (Λ : Set ℝ) :
    IsInterpolating Real.pi Λ ↔ (∃ Λ₁ Λ₂ : Set ℝ, IsSeparated Λ₁ ∧ IsSeparated Λ₂ ∧
      Disjoint Λ₁ Λ₂ ∧ Λ = Λ₁ ∪ Λ₂) ∧ upperDensity Λ < 1 := by
  have h1 : ENNReal.ofReal (Real.pi / Real.pi) = 1 := by simp [Real.pi_ne_zero]
  rw [exists_separated_union_iff]
  refine ⟨fun h ↦ ⟨h.exists_encard_le_two Real.pi_pos, ?_⟩, fun h ↦ ?_⟩
  · simpa only [h1] using h.upperDensity_lt Real.pi_pos
  · exact isInterpolating_of_upperDensity_lt Real.pi_pos h.1 (by simpa only [h1] using h.2)

/-- **Theorem 2** (also Theorem 3). `Λ ⊆ ℝ` is sampling for `B¹_π` if and only if there are disjoint
separated sequences `Λ₁, Λ₂ ⊆ Λ` with `D⁻(Λ₁ ∪ Λ₂) > 1`. -/
theorem theorem2 (Λ : Set ℝ) :
    IsSampling Real.pi Λ ↔ ∃ Λ₁ Λ₂ : Set ℝ, Λ₁ ⊆ Λ ∧ Λ₂ ⊆ Λ ∧ IsSeparated Λ₁ ∧ IsSeparated Λ₂ ∧
      Disjoint Λ₁ Λ₂ ∧ 1 < lowerDensity (Λ₁ ∪ Λ₂) := by
  have h1 : ENNReal.ofReal (Real.pi / Real.pi) = 1 := by simp [Real.pi_ne_zero]
  simpa only [h1] using isSampling_iff (Λ := Λ) Real.pi_pos

/-- **Theorem 4.** Let `S` be a sine-type function with zeros `l n ∈ ℝ \ {0}`, in increasing order,
and let `B` be separated with `dist(B, Λ) > 0` and `D⁻(B) > 1`. A sequence `a ∈ ℓ^∞_1(Λ)` is the
trace of a function of `B¹_π` if and only if its regularized Hilbert transform is bounded on `B`.
The limit (17) that defines the transform always exists. -/
theorem theorem4 {S : ℂ → ℂ} (hS : IsSineType S) {l : ℤ → ℝ} (hl : StrictMono l)
    (hz : ∀ z : ℂ, S z = 0 ↔ ∃ n : ℤ, z = l n) (h0 : ∀ n : ℤ, l n ≠ 0) {B : Set ℝ}
    (hB : IsSeparated B) (hBl : ∃ d : ℝ, 0 < d ∧ ∀ β ∈ B, ∀ n : ℤ, d ≤ |β - l n|)
    (hD : 1 < lowerDensity B) {a : ℤ → ℂ} (ha : seqDivDiffNorm l a ≠ ∞) :
    (∀ x : ℝ, (∀ n, x ≠ l n) →
      Tendsto (fun N : ℕ ↦ hilbertSum S l a x N - a (lastBefore l x) / S x) atTop
        (𝓝 (regHilbert S l a x))) ∧
    ((∃ f : ℂ → ℂ, MemLip Real.pi f ∧ ∀ n, f (l n) = a n) ↔
      ∃ M : ℝ, ∀ β ∈ B, ‖regHilbert S l a β‖ ≤ M) :=
  have h : IsSineTypeSeq S l := ⟨hS, hl, hz, h0⟩
  ⟨fun _ hx ↦ h.exists_tendsto_regHilbert ha hx, h.exists_memLip_iff hB hBl hD ha⟩

end BandLip
