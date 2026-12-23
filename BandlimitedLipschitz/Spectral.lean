/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Basic
public import AnalysisToolkit.PaleyWiener.Spectrum

/-!
# Spectral gaps and the decomposition `f = f₁ + f₂` (Lemmas 2 and 3)

See `blueprint/M12_Spectral.md`.
-/

open Set Filter Topology AnalysisToolkit MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

@[expose] public noncomputable section

namespace BandLip

variable {τ ε : ℝ} {f g : ℂ → ℂ}

/-- The convolution of `g ∈ B_τ` with a Schwartz function `𝓕 φ`, `φ` supported in
`[-b, b]`, is the restriction of a function of `B_{2πb}`. -/
theorem MemBernstein.exists_convolution (hg : MemBernstein τ g) (φ : 𝓢(ℝ, ℂ)) {b : ℝ}
    (hb : 0 ≤ b) (hφ : tsupport φ ⊆ Icc (-b) b) :
    ∃ G : ℂ → ℂ, MemBernstein (2 * Real.pi * b) G ∧
      ∀ x : ℝ, G x = ∫ t : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) t * g (x - t : ℝ) := by
  sorry

/-- A function of `B¹_τ` has spectrum in the band `|ξ| ≤ τ/(2π)`. -/
theorem MemLip.integral_fourier_mul_eq_zero (hτ : 0 ≤ τ) (hf : MemLip τ f) (η : 𝓢(ℝ, ℂ))
    (hη : tsupport η ⊆ (Metric.closedBall 0 (τ / (2 * Real.pi)))ᶜ) :
    ∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) x * f x = 0 := by
  sorry

/-- **Lemma 3.** A function of `B¹_τ` with a spectral gap at the origin is bounded. -/
theorem MemLip.memBernstein_of_hasSpectralGap (hτ : 0 ≤ τ) (hf : MemLip τ f) (hε : 0 < ε)
    (h : HasSpectralGap f ε) : MemBernstein τ f := by
  sorry

/-- **Lemma 2.** Each `f ∈ B¹_τ` is `f₁ + f₂` with `f₁ ∈ B¹_τ` of exponential type at most `ε` and
`f₂ ∈ B_τ`. -/
theorem MemLip.exists_add (hτ : 0 ≤ τ) (hf : MemLip τ f) (hε : 0 < ε) :
    ∃ f₁ f₂ : ℂ → ℂ, MemLip τ f₁ ∧ IsExpTypeLE ε f₁ ∧ MemBernstein τ f₂ ∧
      ∀ z, f z = f₁ z + f₂ z := by
  sorry

end BandLip
