/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Necessity.Density
public import OrtegaCerdaSeip.Sufficiency.Theorem1
public import OrtegaCerdaSeip.Lemma3.Main
public import OrtegaCerdaSeip.Lemma4.Main
public import OrtegaCerdaSeip.Sampling.Density
public import OrtegaCerdaSeip.Interpolation.Basic
public import OrtegaCerdaSeip.Beurling.Lemma2
public import OrtegaCerdaSeip.Sampling.Sufficiency

/-!
# M15 — Main results

This file assembles **Theorem 1** and **Theorem 2** and imports every module that proves a main
result, so that `import OrtegaCerdaSeip.Main` makes all statements of
`comparator/statements.lean` available with the same names (namespace `OCS`):

* `theorem1` (here), from `theorem1_necessity_separated_carleson` (M10),
  `theorem1_necessity_density` (M18, unconditional, via `beurling_lemma2`) and
  `theorem1_sufficiency` (M14); `theorem1_of_beurlingLemma2` (here) is the paper's route, with
  Beurling's Lemma 2 as a hypothesis (`theorem1_necessity_density_of_beurlingLemma2`, M11);
* `theorem2` (here), from `theorem2_necessity` (M17, via `beurling_stability`) and
  `theorem2_sufficiency` (M19); `theorem2_necessity_le` and
  `theorem2_necessity_of_beurlingStability` (M08);
* `lemma3` (M07), `lemma4` and `theoremOCS` (M05), `beurling_lemma1` (M09), `lemma5` (M08),
  `beurling_lemma2` (M18), `beurling_stability` (M17).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-- **Theorem 1** along the paper's route (p. 401, §2): the necessity of the density condition
uses Beurling's Lemma 2, which the paper quotes without proof, as an explicit hypothesis.  It is
proved for complex sequences in M18 (`beurling_lemma2`); see `theorem1`. -/
theorem theorem1_of_beurlingLemma2 (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔
      IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ ∧ upperDensity Λ < ENNReal.ofReal (τ / Real.pi) :=
  ⟨fun h ↦ ⟨(theorem1_necessity_separated_carleson hτ Λ h).1,
      (theorem1_necessity_separated_carleson hτ Λ h).2,
      theorem1_necessity_density_of_beurlingLemma2 hB hτ Λ h⟩,
    fun h ↦ theorem1_sufficiency hτ Λ h.1 h.2.1 h.2.2⟩

/-- **Theorem 1** (p. 401). A sequence `Λ` is interpolating for `𝓑_τ` if and only if it is
separated, satisfies the two-sided Carleson condition, and `D⁺(Λ) < τ/π`. -/
theorem theorem1 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔
      IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ ∧ upperDensity Λ < ENNReal.ofReal (τ / Real.pi) :=
  theorem1_of_beurlingLemma2 beurling_lemma2 hτ Λ

/-- **Theorem 2** (p. 413). `Λ` is sampling for `𝓑_τ` if and only if it contains a separated
subsequence `Λ'` with `D⁻(Λ') > τ/π`. -/
theorem theorem2 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsSampling τ Λ ↔
      ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' :=
  ⟨theorem2_necessity hτ Λ, fun ⟨_, hs, hsep, hd⟩ ↦ theorem2_sufficiency hτ Λ hs hsep hd⟩

end OCS
