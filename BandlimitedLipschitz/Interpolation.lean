/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic
public import BandlimitedLipschitz.Sequences

/-!
# Interpolating sequences: constants, subsets, close pairs

The interpolation constant (p. 309), Claims 5, 6 and 10. See `blueprint/M06_Interpolation.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ K ε η : ℝ} {Λ Γ : Set ℝ}

/-- **The interpolation constant** (p. 309): an interpolating sequence is interpolating with a
constant. -/
theorem IsInterpolating.exists_interpWith (hτ : 0 ≤ τ) (h : IsInterpolating τ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ InterpWith τ Λ K := by
  sorry

/-- The infimum in the definition of `K₀(Λ)` is attained. -/
theorem interpConst_le_ofReal_iff (hτ : 0 ≤ τ) (hK : 0 ≤ K) :
    interpConst τ Λ ≤ ENNReal.ofReal K ↔ InterpWith τ Λ K := by
  sorry

theorem isInterpolating_iff_interpConst_ne_top (hτ : 0 ≤ τ) :
    IsInterpolating τ Λ ↔ interpConst τ Λ ≠ ∞ := by
  sorry

/-- An approximate solution of the interpolation problem gives a solution, by iteration. -/
theorem interpWith_of_approx (hτ : 0 ≤ τ) {q : ℝ} (hK : 0 ≤ K) (hq0 : 0 ≤ q) (hq : q < 1)
    (h : ∀ (a : ℝ → ℂ) (M : ℝ), 0 ≤ M → LipOn Λ a M → ∃ F : ℂ → ℂ, MemLip τ F ∧
      (∀ x : ℝ, ‖deriv F x‖ ≤ K * M) ∧ LipOn Λ (fun x ↦ a x - F x) (q * M)) :
    InterpWith τ Λ (K / (1 - q)) := by
  sorry

/-- **Claim 5.** Short intervals have at most two points of an interpolating sequence. -/
theorem IsInterpolating.exists_encard_le_two (hτ : 0 < τ) (h : IsInterpolating τ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2 := by
  sorry

/-- The sequence `Γ` of Section 3: the second points of the close pairs of `Λ` are moved to the
right by `ε`. -/
def shiftSecond (Λ : Set ℝ) (η ε : ℝ) : Set ℝ :=
  (Λ \ secondPoints Λ η) ∪ (fun x ↦ x + ε) '' secondPoints Λ η

theorem isSeparated_shiftSecond (hε : 0 < ε) (hεη : 2 * ε ≤ η)
    (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) : IsSeparated (shiftSecond Λ η ε) := by
  sorry

theorem upperDensity_shiftSecond (hε : 0 < ε) (hεη : 2 * ε ≤ η)
    (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) :
    upperDensity (shiftSecond Λ η ε) = upperDensity Λ := by
  sorry

/-- **Claim 6.** If `ε` is small, moving the second point of each close pair by `ε` gives an
interpolating sequence. -/
protected theorem IsInterpolating.shiftSecond (hτ : 0 < τ) (h : IsInterpolating τ Λ) (hη : 0 < η)
    (h2 : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → IsInterpolating τ (shiftSecond Λ η ε) := by
  sorry

/-- **Claim 10.** A subset of an interpolating sequence is interpolating, and the constant does not
increase. -/
theorem IsInterpolating.mono (hτ : 0 < τ) (h : IsInterpolating τ Γ) (hs : Λ ⊆ Γ) :
    IsInterpolating τ Λ ∧ interpConst τ Λ ≤ interpConst τ Γ := by
  sorry

end BandLip
