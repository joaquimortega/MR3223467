/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Defs

/-!
# Sequences of real points: splitting, enumeration, densities, extension of data

No function theory here. See `blueprint/M02_Sequences.md`.
-/

open Set Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {Λ Γ : Set ℝ} {ε η : ℝ}

/-! ### Separation and splitting -/

theorem IsSeparated.mono (h : IsSeparated Γ) (hs : Λ ⊆ Γ) : IsSeparated Λ := by
  sorry

/-- A separated set and a point at positive distance. -/
theorem IsSeparated.insert (h : IsSeparated Λ) (ξ : ℝ) : IsSeparated (insert ξ Λ) := by
  sorry

theorem IsSeparated.finite_inter_Icc (h : IsSeparated Λ) (x y : ℝ) : (Λ ∩ Icc x y).Finite := by
  sorry

/-- The points of `Λ` that have another point of `Λ` on their left at distance less than `η`. -/
def secondPoints (Λ : Set ℝ) (η : ℝ) : Set ℝ :=
  {y ∈ Λ | ∃ x ∈ Λ, y - η < x ∧ x < y}

/-- If every interval of length `2η` has at most two points of `Λ`, the second points of the close
pairs and the other points are two `η`-separated sequences. -/
theorem separated_diff_secondPoints (hη : 0 < η)
    (h : ∀ x : ℝ, (Λ ∩ Ioo x (x + 2 * η)).encard ≤ 2) :
    (∀ x ∈ Λ \ secondPoints Λ η, ∀ y ∈ Λ \ secondPoints Λ η, x ≠ y → η ≤ |x - y|) ∧
      ∀ x ∈ secondPoints Λ η, ∀ y ∈ secondPoints Λ η, x ≠ y → η ≤ |x - y| := by
  sorry

/-- `Λ` is a union of two disjoint separated sequences if and only if the short intervals have at
most two points of `Λ`. -/
theorem exists_separated_union_iff :
    (∃ Λ₁ Λ₂ : Set ℝ, IsSeparated Λ₁ ∧ IsSeparated Λ₂ ∧ Disjoint Λ₁ Λ₂ ∧ Λ = Λ₁ ∪ Λ₂) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2 := by
  sorry

/-- **Enumeration** of a sequence that is locally finite and unbounded in both directions. -/
theorem exists_strictMono_range_eq (hfin : ∀ x y : ℝ, (Λ ∩ Icc x y).Finite)
    (habove : ¬ BddAbove Λ) (hbelow : ¬ BddBelow Λ) :
    ∃ l : ℤ → ℝ, StrictMono l ∧ range l = Λ := by
  sorry

/-- A line `Re z = c` in the gap `(x, x + η)` which stays away from a set `P` with at most `N`
points in each interval of length one. -/
theorem exists_mem_Ioo_forall_le_abs_sub (N : ℕ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ P : Set ℝ, (∀ x : ℝ, (P ∩ Icc x (x + 1)).encard ≤ N) → ∀ x : ℝ,
      ∃ c : ℝ, x + κ ≤ c ∧ c ≤ x + η - κ ∧ ∀ p ∈ P, κ ≤ |c - p| := by
  sorry

/-! ### Densities -/

theorem upperDensity_mono (h : Λ ⊆ Γ) : upperDensity Λ ≤ upperDensity Γ := by
  sorry

theorem lowerDensity_mono (h : Λ ⊆ Γ) : lowerDensity Λ ≤ lowerDensity Γ := by
  sorry

theorem lowerDensity_le_upperDensity : lowerDensity Λ ≤ upperDensity Λ := by
  sorry

theorem upperDensity_union_le : upperDensity (Λ ∪ Γ) ≤ upperDensity Λ + upperDensity Γ := by
  sorry

theorem lowerDensity_diff_finite {T : Set ℝ} (hT : T.Finite) :
    lowerDensity (Λ \ T) = lowerDensity Λ := by
  sorry

/-- Moving every point by at most `ε`, injectively, does not change the densities. -/
theorem upperDensity_image_of_abs_sub_le {φ : ℝ → ℝ} (hφ : InjOn φ Λ)
    (h : ∀ x ∈ Λ, |φ x - x| ≤ ε) : upperDensity (φ '' Λ) = upperDensity Λ := by
  sorry

theorem lowerDensity_image_of_abs_sub_le {φ : ℝ → ℝ} (hφ : InjOn φ Λ)
    (h : ∀ x ∈ Λ, |φ x - x| ≤ ε) : lowerDensity (φ '' Λ) = lowerDensity Λ := by
  sorry

theorem lowerDensity_image_const_mul {r : ℝ} (hr : 0 < r) :
    lowerDensity ((fun x ↦ r * x) '' Λ) = lowerDensity Λ / ENNReal.ofReal r := by
  sorry

theorem lt_lowerDensity_iff {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal d < lowerDensity Λ ↔ ∃ d' : ℝ, d < d' ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ x : ℝ, ENNReal.ofReal (d' * R) ≤ ((Λ ∩ Ioo x (x + R)).encard : ℝ≥0∞) := by
  sorry

theorem upperDensity_lt_iff {d : ℝ} (hd : 0 < d) :
    upperDensity Λ < ENNReal.ofReal d ↔ ∃ d' : ℝ, 0 ≤ d' ∧ d' < d ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ,
        ((Λ ∩ Ioo x (x + R)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (d' * R) := by
  sorry

/-- A sequence of positive lower density has a point in every interval of a fixed length. -/
theorem exists_nonempty_inter_Ioo_of_lowerDensity_pos (h : 0 < lowerDensity Λ) :
    ∃ G : ℝ, 0 < G ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + G)).Nonempty := by
  sorry

/-- The two halves `{l (2k)}`, `{l (2k+1)}` of an increasing sequence have half its densities. -/
theorem density_half {l : ℤ → ℝ} (hl : StrictMono l) (i : ℤ)
    (hfin : ∀ x y : ℝ, (range l ∩ Icc x y).Finite) :
    upperDensity (range fun k : ℤ ↦ l (2 * k + i)) = upperDensity (range l) / 2 ∧
      lowerDensity (range fun k : ℤ ↦ l (2 * k + i)) = lowerDensity (range l) / 2 := by
  sorry

/-- **Corollary 5**, the geometric part: a sequence with `D⁺(Λ) < d` can be completed to one with
positive lower density, without points close to `Λ`. -/
theorem exists_union_lowerDensity_pos {d : ℝ} (hd : 0 < d)
    (hΛ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, (Λ ∩ Ioo x (x + ε)).encard ≤ 2)
    (hD : upperDensity Λ < ENNReal.ofReal d) :
    ∃ T : Set ℝ, Disjoint Λ T ∧ IsSeparated T ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Λ, ∀ t ∈ T, κ ≤ |x - t|) ∧
      upperDensity (Λ ∪ T) < ENNReal.ofReal d ∧ 0 < lowerDensity (Λ ∪ T) := by
  sorry

/-! ### Extension of data -/

/-- A Lipschitz function on a closed subset of the line extends to the line with the same constant
(also for complex values: it is affine in the gaps). -/
theorem exists_lipschitz_extension {a : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hc : IsClosed Λ)
    (h : ∀ x ∈ Λ, ∀ y ∈ Λ, ‖a x - a y‖ ≤ M * |x - y|) :
    ∃ b : ℝ → ℂ, (∀ x ∈ Λ, b x = a x) ∧ ∀ x y : ℝ, ‖b x - b y‖ ≤ M * |x - y| := by
  sorry

end BandLip
