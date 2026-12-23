/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.InterpolationSufficiency

/-!
# Zeros of the functions of `B¹_π` (end of Section 5)

See `blueprint/M14_Zeros.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

/-- **Claim 14.** The zeros in a strip of an unbounded function of `B¹_τ` have lower density `0`. -/
theorem MemLip.lowerStripDensity_zeros_eq_zero {τ : ℝ} (hτ : 0 ≤ τ) {f : ℂ → ℂ}
    (hf : MemLip τ f) (hf' : ¬ MemBernstein τ f) {A : ℝ} (hA : 0 < A) :
    lowerStripDensity {z | f z = 0 ∧ |z.im| < A} = 0 := by
  sorry

/-- The last remark of the paper: there are unbounded functions of `B¹_π` with real zeros of upper
density as close to `1` as we want, for the intervals `(-R, R)`. -/
theorem exists_not_memBernstein_lt_limsup {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, MemLip Real.pi f ∧ ¬ MemBernstein Real.pi f ∧ ENNReal.ofReal (1 - ε) <
      limsup (fun R : ℝ ↦ (({x : ℝ | f x = 0} ∩ Ioo (-R) R).encard : ℝ≥0∞) /
        ENNReal.ofReal (2 * R)) atTop := by
  sorry

end BandLip
