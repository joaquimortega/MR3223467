/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Beurling
public import BandlimitedLipschitz.Interpolation
public import BandlimitedLipschitz.Multiplier
public import BandlimitedLipschitz.Contour

/-!
# Sufficiency of the density condition for interpolation (Section 4)

Lemma 1, Claim 11 and the sufficiency part of Theorem 1. See
`blueprint/M10_InterpolationSufficiency.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ : ℝ} {Λ : Set ℝ} {l : ℤ → ℝ}

/-- **The elementary solutions** (9)–(11): functions `Φ_k ∈ B¹_τ` with `Φ_k(0) = 0` and
`Φ_k(λ_{j+1}) - Φ_k(λ_j) = δ_{kj}`, and with a bound for `Φ_k'` that can be summed. -/
theorem exists_elementary_solutions (hτ : 0 < τ) (hl : StrictMono l)
    (hs : IsSeparated (range l)) (hD : upperDensity (range l) < ENNReal.ofReal (τ / Real.pi)) :
    ∃ (Φ : ℤ → ℂ → ℂ) (C : ℝ), ∀ k : ℤ, MemLip τ (Φ k) ∧ Φ k 0 = 0 ∧
      (∀ j : ℤ, Φ k (l (j + 1)) - Φ k (l j) = if j = k then 1 else 0) ∧
      ∀ z : ℂ, ‖deriv (Φ k) z‖ ≤ C * Real.exp (τ * |z.im|) / (1 + |z.re - l k| ^ 2) := by
  sorry

/-- **Claim 11.** For bounded coefficients the series (12) of the elementary solutions converges
uniformly on compact sets to a function of `B¹_τ`, with the expected differences on `Λ`. -/
theorem exists_tendstoLocallyUniformly_sum (hτ : 0 < τ) (hl : StrictMono l)
    (hs : IsSeparated (range l)) {Φ : ℤ → ℂ → ℂ} {C : ℝ} (hΦ : ∀ k : ℤ, MemLip τ (Φ k) ∧
      Φ k 0 = 0 ∧ (∀ j : ℤ, Φ k (l (j + 1)) - Φ k (l j) = if j = k then 1 else 0) ∧
      ∀ z : ℂ, ‖deriv (Φ k) z‖ ≤ C * Real.exp (τ * |z.im|) / (1 + |z.re - l k| ^ 2))
    {b : ℤ → ℂ} {M : ℝ} (hb : ∀ k, ‖b k‖ ≤ M) :
    ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ j : ℤ, F (l (j + 1)) - F (l j) = b j) ∧
      TendstoLocallyUniformly (fun (s : Finset ℤ) z ↦ ∑ k ∈ s, b k * Φ k z) F atTop := by
  sorry

/-- **Lemma 1.** A separated sequence with `D⁺(Λ) < τ/π` and `D⁻(Λ) > 0` is interpolating. -/
theorem isInterpolating_of_isSeparated (hτ : 0 < τ) (hΛ : IsSeparated Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) (hD' : 0 < lowerDensity Λ) :
    IsInterpolating τ Λ := by
  sorry

/-- The splitting trick of Bøe and Nicolau, (14)–(15): if `Γ₁` and `Γ₂` are separated, both with
upper density less than `τ/(2π)`, `Γ₁` is relatively dense and is interpolating for `B¹_{τ/2}`, then
`Γ₁ ∪ Γ₂` is interpolating for `B¹_τ`. -/
theorem isInterpolating_union {Γ₁ Γ₂ : Set ℝ} (hτ : 0 < τ) (h₁ : IsSeparated Γ₁)
    (h₂ : IsSeparated Γ₂) (hdisj : Disjoint Γ₁ Γ₂)
    (hD₁ : upperDensity Γ₁ < ENNReal.ofReal (τ / 2 / Real.pi))
    (hD₂ : upperDensity Γ₂ < ENNReal.ofReal (τ / 2 / Real.pi))
    (hdense : 0 < lowerDensity Γ₁) (hi : IsInterpolating (τ / 2) Γ₁) :
    IsInterpolating τ (Γ₁ ∪ Γ₂) := by
  sorry

/-- **Theorem 1, sufficiency.** -/
theorem isInterpolating_of_upperDensity_lt (hτ : 0 < τ)
    (h2 : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) : IsInterpolating τ Λ := by
  sorry

end BandLip
