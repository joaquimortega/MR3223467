/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.PaleyWiener.ExpType

/-!
# Definitions

Yu. Lyubarskii and J. Ortega-Cerdà, *Bandlimited Lipschitz functions*, Appl. Comput. Harmon. Anal.
**37** (2014), 307–324.

Every definition that appears in the main statements.

* A sequence of real points is a set `Λ ⊆ ℝ`; where the paper uses an enumeration we take
  `l : ℤ → ℝ` strictly increasing. Values on `Λ` are given by a function `a : ℝ → ℂ`, of which only
  the values on `Λ` matter.
* The spaces are defined for every type `τ`; the paper has `τ = π` (and `π / 2` in Section 4).
* Norms, constants and densities that can be infinite are in `[0, ∞]`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

/-! ## The spaces of functions (p. 308) -/

/-- The Bernstein space `B_τ`: the entire functions of exponential type at most `τ` that are bounded
on the real line. By the Paley–Wiener–Schwartz theorem these are the functions of `L^∞(ℝ)` with
spectrum in `[-τ, τ]`. -/
def MemBernstein (τ : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ IsExpTypeLE τ f ∧ ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M

/-- The space `B¹_τ` of bandlimited Lipschitz functions: the entire functions `F` with
`F' ∈ B_τ`. -/
def MemLip (τ : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ MemBernstein τ (deriv F)

/-- The seminorm `‖F‖ = sup_ℝ |F'(x)|` of `B¹_τ`. -/
def lipNorm (F : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ‖deriv F x‖ₑ

/-! ## The space `ℓ^∞_1(Λ)` (pp. 308–309) -/

/-- The seminorm of `ℓ^∞_1(Λ)`: the supremum of the divided differences of `a` over all pairs of
points of `Λ`. -/
def divDiffNorm (Λ : Set ℝ) (a : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ x ∈ Λ, ⨆ y ∈ Λ, ⨆ _ : x ≠ y, ‖(a y - a x) / ((y : ℂ) - x)‖ₑ

/-- The seminorm of `ℓ^∞_1(Λ)` for an increasing sequence `Λ = {l n}`, with the divided differences
of consecutive points. -/
def seqDivDiffNorm (l : ℤ → ℝ) (a : ℤ → ℂ) : ℝ≥0∞ :=
  ⨆ n : ℤ, ‖(a (n + 1) - a n) / ((l (n + 1) : ℂ) - l n)‖ₑ

/-! ## Sampling and interpolation (Definitions 1 and 2) -/

/-- **Definition 1.** `Λ` is *sampling* for `B¹_τ`: `‖F‖ ≤ C ‖F|_Λ‖` for all `F`. -/
def IsSampling (τ : ℝ) (Λ : Set ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ F : ℂ → ℂ, MemLip τ F → lipNorm F ≤ C * divDiffNorm Λ (fun x ↦ F x)

/-- The *sampling constant* `K(Λ)`, equal to `∞` if `Λ` is not sampling. -/
def samplingConst (τ : ℝ) (Λ : Set ℝ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ F : ℂ → ℂ, MemLip τ F → lipNorm F ≤ C * divDiffNorm Λ (fun x ↦ F x)}

/-- **Definition 2.** `Λ` is *interpolating* for `B¹_τ`: every `a ∈ ℓ^∞_1(Λ)` is the restriction to
`Λ` of a function of `B¹_τ`. -/
def IsInterpolating (τ : ℝ) (Λ : Set ℝ) : Prop :=
  ∀ a : ℝ → ℂ, divDiffNorm Λ a ≠ ∞ → ∃ F : ℂ → ℂ, MemLip τ F ∧ ∀ x ∈ Λ, F x = a x

/-- The *interpolation constant* `K₀(Λ)`, equal to `∞` if `Λ` is not interpolating. -/
def interpConst (τ : ℝ) (Λ : Set ℝ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ a : ℝ → ℂ, divDiffNorm Λ a ≠ ∞ →
    ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = a x) ∧ lipNorm F ≤ C * divDiffNorm Λ a}

/-! ## Separated sequences and densities (p. 309) -/

/-- `Λ` is *separated*. -/
def IsSeparated (Λ : Set ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ |x - y|

/-- The upper Beurling density `D⁺(Λ)`. -/
def upperDensity (Λ : Set ℝ) : ℝ≥0∞ :=
  limsup (fun R : ℝ ↦ (⨆ x : ℝ, ((Λ ∩ Ioo x (x + R)).encard : ℝ≥0∞)) / ENNReal.ofReal R) atTop

/-- The lower Beurling density `D⁻(Λ)`. -/
def lowerDensity (Λ : Set ℝ) : ℝ≥0∞ :=
  liminf (fun R : ℝ ↦ (⨅ x : ℝ, ((Λ ∩ Ioo x (x + R)).encard : ℝ≥0∞)) / ENNReal.ofReal R) atTop

/-! ## Weak limits (p. 311) -/

/-- `dist_H(Λ, Γ) ≤ ε` for the Hausdorff distance. -/
def HausdorffClose (Λ Γ : Set ℝ) (ε : ℝ) : Prop :=
  (∀ y ∈ Γ, ∃ x ∈ Λ, |x - y| ≤ ε) ∧ ∀ x ∈ Λ, ∃ y ∈ Γ, |x - y| ≤ ε

/-- The sequences `L k` *converge weakly* to `Γ`: for every `N > 0` the Hausdorff distance of
`(Γ ∩ [-N, N]) ∪ {-N, N}` and `(L k ∩ [-N, N]) ∪ {-N, N}` tends to `0`. -/
def WeaklyConverges (L : ℕ → Set ℝ) (Γ : Set ℝ) : Prop :=
  ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    HausdorffClose (Γ ∩ Icc (-N) N ∪ {-N, N}) (L k ∩ Icc (-N) N ∪ {-N, N}) ε

/-- `W(Λ)`: the weak limits of translates of `Λ`. -/
def weakLimits (Λ : Set ℝ) : Set (Set ℝ) :=
  {Γ | ∃ x : ℕ → ℝ, WeaklyConverges (fun k ↦ (fun t ↦ t + x k) '' Λ) Γ}

/-- `ρ_Λ(ξ)` (p. 314): the largest value at `ξ` of a function of the unit ball of `B¹_τ` that
vanishes on `Λ`. -/
def rho (τ : ℝ) (Λ : Set ℝ) (ξ : ℝ) : ℝ≥0∞ :=
  ⨆ (F : ℂ → ℂ) (_ : MemLip τ F) (_ : ∀ x ∈ Λ, F x = 0) (_ : lipNorm F ≤ 1), ‖F ξ‖ₑ

/-! ## Sine-type functions and the regularized Hilbert transform (pp. 315 and 319) -/

/-- **Definition 4.** `S` is a *sine-type function*: entire, of exponential type, with simple and
separated zeros, and with `|S(z)| ≃ e^{π |Im z|}` for `|Im z| > A`, for some `A`. -/
structure IsSineType (S : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ S
  expType : ∃ t : ℝ, IsExpTypeLE t S
  simple : ∀ z, S z = 0 → deriv S z ≠ 0
  separated : ∃ δ : ℝ, 0 < δ ∧ ∀ z w, S z = 0 → S w = 0 → z ≠ w → δ ≤ ‖z - w‖
  growth : ∃ c C A : ℝ, 0 < c ∧ ∀ z : ℂ, A < |z.im| →
    c * Real.exp (Real.pi * |z.im|) ≤ ‖S z‖ ∧ ‖S z‖ ≤ C * Real.exp (Real.pi * |z.im|)

/-- `⇃x⇂ = max {n | l n < x}`, for an increasing sequence `l`. -/
def lastBefore (l : ℤ → ℝ) (x : ℝ) : ℤ :=
  sSup {n : ℤ | l n < x}

/-- The partial sums of the discrete Hilbert transform (16) with respect to `S`. -/
def hilbertSum (S : ℂ → ℂ) (l : ℤ → ℝ) (a : ℤ → ℂ) (x : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-N : ℤ) N, a n / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ))

/-- The regularized discrete Hilbert transform (17). The limit exists for `a ∈ ℓ^∞_1` and `x ∉ Λ`,
see `exists_tendsto_regHilbert`. -/
def regHilbert (S : ℂ → ℂ) (l : ℤ → ℝ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  limUnder atTop fun N : ℕ ↦ hilbertSum S l a x N - a (lastBefore l x) / S x

/-! ## Zeros in a strip and spectral gaps (pp. 322–323) -/

/-- The lower density of a set `Z ⊆ ℂ` that counts the points with real part in an interval. -/
def lowerStripDensity (Z : Set ℂ) : ℝ≥0∞ :=
  liminf (fun R : ℝ ↦ (⨅ x : ℝ, ((Z ∩ {z | z.re ∈ Ioo x (x + R)}).encard : ℝ≥0∞)) /
    ENNReal.ofReal R) atTop

open scoped FourierTransform SchwartzMap in
/-- `f` has no spectrum in `(-ε, ε)` (frequencies in cycles): its Fourier transform, as a
distribution, vanishes there. -/
def HasSpectralGap (f : ℂ → ℂ) (ε : ℝ) : Prop :=
  ∀ η : 𝓢(ℝ, ℂ), tsupport η ⊆ Ioo (-ε) ε → ∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) x * f x = 0

end BandLip
