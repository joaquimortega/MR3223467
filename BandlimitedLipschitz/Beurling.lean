/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic
public import BandlimitedLipschitz.Sequences
public import OrtegaCerdaSeip.Main

/-!
# Beurling's theorems for real sequences

The theorems of Beurling on sampling and interpolation in the Bernstein space, from the vendored
library `OrtegaCerdaSeip` (which proves them for complex sequences), in the notation of this paper.
See `blueprint/M03_Beurling.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ : ℝ} {Λ : Set ℝ}

theorem ocs_upperDensity_image (Λ : Set ℝ) :
    OCS.upperDensity ((fun x : ℝ ↦ (x : ℂ)) '' Λ) = upperDensity Λ := by
  sorry

theorem ocs_lowerDensity_image (Λ : Set ℝ) :
    OCS.lowerDensity ((fun x : ℝ ↦ (x : ℂ)) '' Λ) = lowerDensity Λ := by
  sorry

/-- **Beurling's sampling theorem** for a separated real sequence, [1, Chapter IV]. -/
theorem beurling_sampling (hτ : 0 < τ) (hΛ : IsSeparated Λ) :
    (∃ K : ℝ, ∀ f, MemBernstein τ f → ∀ M : ℝ, 0 ≤ M → (∀ x ∈ Λ, ‖f x‖ ≤ M) →
      ∀ x : ℝ, ‖f x‖ ≤ K * M) ↔ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ := by
  sorry

/-- **Beurling's interpolation theorem** for a real sequence, [1, Chapter V, Theorem 1]. -/
theorem beurling_interpolation (hτ : 0 < τ) :
    (∀ b : ℝ → ℂ, (∃ M : ℝ, ∀ x ∈ Λ, ‖b x‖ ≤ M) → ∃ f, MemBernstein τ f ∧ ∀ x ∈ Λ, f x = b x) ↔
      IsSeparated Λ ∧ upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  sorry

/-- An entire function of type at most `τ` that grows at most linearly on `ℝ` and is bounded on a
separated sequence `B` with `D⁻(B) > τ/π` is bounded on `ℝ`. (The theorem of Beurling asks a priori
for a bounded function.) -/
theorem memBernstein_of_bounded_on (hτ : 0 < τ) {B : Set ℝ} (hB : IsSeparated B)
    (hD : ENNReal.ofReal (τ / Real.pi) < lowerDensity B) {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    (ht : IsExpTypeLE τ g) {C M : ℝ} (hC : ∀ x : ℝ, ‖g x‖ ≤ C * (1 + |x|))
    (hM : ∀ x ∈ B, ‖g x‖ ≤ M) : MemBernstein τ g := by
  sorry

end BandLip
