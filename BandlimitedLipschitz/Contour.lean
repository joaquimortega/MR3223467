/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Integrals over vertical lines and elementary blocks

The residue theorem in a vertical strip, and the entire functions built from Cauchy integrals over
a vertical line, (9) and (24) of the paper. See `blueprint/M09_Contour.md`.
-/

open Set Filter Topology MeasureTheory Complex

@[expose] public noncomputable section

namespace BandLip

/-- **Residue theorem in the strip** `c₁ < Re z < c₂`, for finitely many simple poles and a function
that is `O(|Im z|⁻²)`: the difference of the integrals over the two sides. -/
theorem integral_verticalLine_sub_integral_verticalLine {G H : ℂ → ℂ} {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (P : Finset ℂ) (hP : ∀ p ∈ P, c₁ < p.re ∧ p.re < c₂) (r : ℂ → ℂ)
    (hH : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → DifferentiableAt ℂ H z)
    (hG : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → z ∉ P → G z = H z + ∑ p ∈ P, r p / (z - p))
    {C T : ℝ}
    (hdecay : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → T ≤ |z.im| → ‖G z‖ ≤ C / z.im ^ 2) :
    (∫ t : ℝ, G (c₂ + t * I)) - ∫ t : ℝ, G (c₁ + t * I) = 2 * Real.pi * ∑ p ∈ P, r p := by
  sorry

/-- The residue theorem in the strip, with the residues at the simple poles given as limits. -/
theorem integral_verticalLine_sub_integral_verticalLine_of_tendsto {G : ℂ → ℂ} {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (P : Finset ℂ) (hP : ∀ p ∈ P, c₁ < p.re ∧ p.re < c₂) (r : ℂ → ℂ)
    (hG : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → z ∉ P → DifferentiableAt ℂ G z)
    (hr : ∀ p ∈ P, Tendsto (fun z ↦ (z - p) * G z) (𝓝[≠] p) (𝓝 (r p)))
    {C T : ℝ}
    (hdecay : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → T ≤ |z.im| → ‖G z‖ ≤ C / z.im ^ 2) :
    (∫ t : ℝ, G (c₂ + t * I)) - ∫ t : ℝ, G (c₁ + t * I) = 2 * Real.pi * ∑ p ∈ P, r p := by
  sorry

/-- The Cauchy integral `q(z)/(2πi) ∫_{Re ζ = c} dζ / (q(ζ) (ζ - z))`. -/
def lineCauchy (q : ℂ → ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  q z / (2 * Real.pi) * ∫ t : ℝ, 1 / (q (c + t * I) * (c + t * I - z))

/-- **The elementary block.** If `1/q` is holomorphic and decays exponentially in the strip
`c₁ ≤ Re z ≤ c₂`, there is one entire function that is equal to
`q(z)/(2πi) ∫_{Re ζ = c} dζ/(q(ζ)(ζ - z)) + 1_{Re z > c}` for all lines of the strip. -/
theorem exists_block {q : ℂ → ℂ} (hq : Differentiable ℂ q) {c₁ c₂ : ℝ} (hc : c₁ < c₂) {A b : ℝ}
    (hb : 0 < b) (hlow : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → Real.exp (b * |z.im|) ≤ A * ‖q z‖) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧ ∀ c : ℝ, c₁ ≤ c → c ≤ c₂ → ∀ z : ℂ, z.re ≠ c →
      Φ z = lineCauchy q c z + if c < z.re then 1 else 0 := by
  sorry

/-- The size of the block away from the line. -/
theorem norm_lineCauchy_le {q : ℂ → ℂ} {c A b : ℝ} (hb : 0 < b)
    (hlow : ∀ t : ℝ, Real.exp (b * |t|) ≤ A * ‖q (c + t * I)‖) {z : ℂ} (hz : z.re ≠ c) :
    ‖lineCauchy q c z‖ ≤ A / (Real.pi * b) * ‖q z‖ / |z.re - c| := by
  sorry

end BandLip
