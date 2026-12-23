/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Beurling
public import BandlimitedLipschitz.Contour
public import BandlimitedLipschitz.SineType
public import BandlimitedLipschitz.Spectral

/-!
# Traces on the zeros of a sine-type function (Section 5)

Claims 12 and 13 and Theorem 4. See `blueprint/M13_Traces.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {S : ℂ → ℂ} {l : ℤ → ℝ} {a b : ℤ → ℂ}

/-- The setting of Section 5: `S` is a sine-type function with zeros `l n`, all real and not zero,
in increasing order. -/
structure IsSineTypeSeq (S : ℂ → ℂ) (l : ℤ → ℝ) : Prop where
  isSineType : IsSineType S
  strictMono : StrictMono l
  eq_zero_iff : ∀ z : ℂ, S z = 0 ↔ ∃ n : ℤ, z = l n
  ne_zero : ∀ n : ℤ, l n ≠ 0

/-- The main example with `0 ∉ Λ`: the zeros `n + 1/2` of `sin (π (z + 1/2)) = cos (π z)`. -/
theorem isSineTypeSeq_sin_add_half :
    IsSineTypeSeq (fun z ↦ Complex.sin (Real.pi * (z + 1 / 2))) (fun n ↦ (n : ℝ) + 1 / 2) where
  isSineType := by
    have h := isSineType_sin
    obtain ⟨t, ht⟩ := h.expType
    obtain ⟨δ, hδ, hsep⟩ := h.separated
    obtain ⟨c, C, A, hc, hg⟩ := h.growth
    have hd (z : ℂ) : deriv (fun z ↦ Complex.sin (Real.pi * (z + 1 / 2))) z =
        deriv (fun z ↦ Complex.sin (Real.pi * z)) (z + 1 / 2) :=
      deriv_comp_add_const (f := fun z ↦ Complex.sin (Real.pi * z)) (a := 1 / 2) (x := z)
    refine ⟨by fun_prop, ⟨t, ht.comp_add_const _⟩, fun z hz ↦ ?_, ⟨δ, hδ, fun z w hz hw hne ↦ ?_⟩,
      ⟨c, C, A, hc, fun z hz ↦ ?_⟩⟩
    · rw [hd]; exact h.simple _ hz
    · simpa using hsep (z + 1 / 2) (w + 1 / 2) hz hw (by simpa using hne)
    · simpa using hg (z + 1 / 2) (by simpa using hz)
  strictMono := fun a b hab ↦ by simpa using hab
  eq_zero_iff := fun z ↦ by
    rw [Complex.sin_eq_zero_iff]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      have : z + 1 / 2 = k := mul_left_cancel₀ hpi (by rw [hk]; ring)
      push_cast; linear_combination this
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by push_cast; ring⟩
  ne_zero := fun n h ↦ by
    have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (n : ℝ) + 1) = 0)
    omega

/-- `(1/2πi) ∫_{Re ζ = c} (1/(ζ - z) - 1/ζ) dζ / S(ζ)`, the integral of (24) and of `I_n`
in (26). -/
def lineKernel (S : ℂ → ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  1 / (2 * Real.pi) *
    ∫ t : ℝ, (1 / (c + t * Complex.I - z) - 1 / (c + t * Complex.I)) / S (c + t * Complex.I)

/-- The residues between two lines `γ_{n-1}`, `γ_n`, for a real point `x`: this is the identity
behind (30)–(34). Between the lines there are the zero `l n`, and possibly `x` and `0`. -/
theorem IsSineTypeSeq.lineKernel_sub_lineKernel (h : IsSineTypeSeq S l) {n : ℤ} {c c' : ℝ}
    (hc : l (n - 1) < c) (hcn : c < l n) (hc' : l n < c') (hcn' : c' < l (n + 1)) {x : ℝ}
    (hx : ∀ k, x ≠ l k) (hxc : x ≠ c) (hxc' : x ≠ c') (h0 : c ≠ 0) (h0' : c' ≠ 0) :
    lineKernel S c x - lineKernel S c' x =
      1 / deriv S (l n) * (1 / ((x : ℂ) - l n) + 1 / (l n : ℂ))
        - (if c < x ∧ x < c' then 1 / S x else 0) + (if c < 0 ∧ 0 < c' then 1 / S 0 else 0) := by
  sorry

/-- The properties of the functions `Ψ_n` of (24) for the lines `Re z = l n + s`: (22), (23), the
formula (26) for the derivative, and a bound that is uniform in `n`. -/
structure IsBlockFamily (S : ℂ → ℂ) (l : ℤ → ℝ) (s : ℝ) (Ψ : ℤ → ℂ → ℂ) (C : ℝ) : Prop where
  memLip : ∀ n, MemLip Real.pi (Ψ n)
  zero : ∀ n, Ψ n 0 = 0
  sub_eq : ∀ n k : ℤ, Ψ n (l (k + 1)) - Ψ n (l k) = if k = n then 1 else 0
  deriv_eq : ∀ (n : ℤ) (z : ℂ), z.re ≠ l n + s →
    deriv (Ψ n) z = deriv S z * lineKernel S (l n + s) z + S z / (2 * Real.pi) *
      ∫ t : ℝ, 1 / (((l n + s : ℝ) + t * Complex.I - z) ^ 2 * S ((l n + s : ℝ) + t * Complex.I))
  norm_deriv_le : ∀ (n : ℤ) (z : ℂ), ‖deriv (Ψ n) z‖ ≤
    C * Real.exp (Real.pi * |z.im|) * ((1 + ‖z‖) / ((1 + |l n|) * (1 + |z.re - l n|)))

/-- **The functions `Ψ_n`** of (24) exist, if the lines stay away from `Λ` and from `0`. -/
theorem IsSineTypeSeq.exists_isBlockFamily (h : IsSineTypeSeq S l) {s κ : ℝ} (hκ : 0 < κ)
    (hs : κ ≤ s) (hs' : ∀ n, l n + s + κ ≤ l (n + 1)) (h0 : ∀ n, κ ≤ |l n + s|) :
    ∃ (Ψ : ℤ → ℂ → ℂ) (C : ℝ), IsBlockFamily S l s Ψ C := by
  sorry

/-- **Claim 12.** For bounded `b` the series `∑ b_n Ψ_n` converges uniformly on compact sets to an
entire function of exponential type `π`. -/
theorem IsBlockFamily.exists_tendstoLocallyUniformly {s C : ℝ} {Ψ : ℤ → ℂ → ℂ}
    (hΨ : IsBlockFamily S l s Ψ C) (hl : StrictMono l) (hsep : IsSeparated (range l)) {M : ℝ}
    (hb : ∀ n, ‖b n‖ ≤ M) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ IsExpTypeLE Real.pi f ∧
      (∃ C' : ℝ, ∀ x : ℝ, ‖deriv f x‖ ≤ C' * (1 + |x|)) ∧
      (∀ k : ℤ, f (l (k + 1)) - f (l k) = b k) ∧
      TendstoLocallyUniformly (fun (T : Finset ℤ) z ↦ ∑ n ∈ T, b n * Ψ n z) f atTop := by
  sorry

/-- **The limit (17) exists** for every `a ∈ ℓ^∞_1(Λ)` and `x ∉ Λ`. -/
theorem IsSineTypeSeq.exists_tendsto_regHilbert (h : IsSineTypeSeq S l)
    (ha : seqDivDiffNorm l a ≠ ∞) {x : ℝ} (hx : ∀ n, x ≠ l n) :
    Tendsto (fun N : ℕ ↦ hilbertSum S l a x N - a (lastBefore l x) / S x) atTop
      (𝓝 (regHilbert S l a x)) := by
  sorry

/-- **Claim 13** with the "if" part of Theorem 4: if the regularized Hilbert transform of `a` is
bounded on `B`, then `a` is the trace of a function of `B¹_π`. -/
theorem IsSineTypeSeq.exists_memLip_of_bounded (h : IsSineTypeSeq S l) {B : Set ℝ}
    (hB : IsSeparated B) (hBl : ∃ d : ℝ, 0 < d ∧ ∀ β ∈ B, ∀ n : ℤ, d ≤ |β - l n|)
    (hD : 1 < lowerDensity B) (ha : seqDivDiffNorm l a ≠ ∞) {M : ℝ}
    (hM : ∀ β ∈ B, ‖regHilbert S l a β‖ ≤ M) :
    ∃ f : ℂ → ℂ, MemLip Real.pi f ∧ ∀ n, f (l n) = a n := by
  sorry

/-- **The Hilbert transform of a trace**: for `f ∈ B¹_π` the limit (16) is
`f(x)/S(x) - f(0)/S(0)`. (The paper has this for `f₁` with a slip in the final formula.) -/
theorem IsSineTypeSeq.tendsto_hilbertSum (h : IsSineTypeSeq S l) {f : ℂ → ℂ}
    (hf : MemLip Real.pi f) {x : ℝ} (hx : ∀ n, x ≠ l n) :
    Tendsto (hilbertSum S l (fun n ↦ f (l n)) x) atTop (𝓝 (f x / S x - f 0 / S 0)) := by
  sorry

/-- **Theorem 4.** -/
theorem IsSineTypeSeq.exists_memLip_iff (h : IsSineTypeSeq S l) {B : Set ℝ}
    (hB : IsSeparated B) (hBl : ∃ d : ℝ, 0 < d ∧ ∀ β ∈ B, ∀ n : ℤ, d ≤ |β - l n|)
    (hD : 1 < lowerDensity B) (ha : seqDivDiffNorm l a ≠ ∞) :
    (∃ f : ℂ → ℂ, MemLip Real.pi f ∧ ∀ n, f (l n) = a n) ↔
      ∃ M : ℝ, ∀ β ∈ B, ‖regHilbert S l a β‖ ≤ M := by
  sorry

/-- p. 310: a function of `B¹_π` is determined by its values on the zeros of a sine-type function
and at one more point. -/
theorem IsSineTypeSeq.eq_of_eqOn (h : IsSineTypeSeq S l) {f g : ℂ → ℂ} (hf : MemLip Real.pi f)
    (hg : MemLip Real.pi g) (hfg : ∀ n, f (l n) = g (l n)) {x : ℝ} (hx : ∀ n, x ≠ l n)
    (hfgx : f x = g x) : f = g := by
  sorry

end BandLip
