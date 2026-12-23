/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Multiplier.Laplacian
public import BandlimitedLipschitz.Multiplier.Potential
public import AnalysisToolkit.Complex.LogModulus
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# A function of sine type that vanishes on a sparse sequence

The quoted Lemma 3 of [12] (Ortega-Cerdà and Seip 1998), in the form that Section 4 needs. The
additional zeros are placed at distance at least one from the real line, as in the last part of
Section 4. See `blueprint/M08_Multiplier.md`.

The function `S` satisfies `log |S| = τ |Im z| + ∑_j u_j`, where `u_j` is the logarithmic potential
of the zeros of the cell `j` minus the density `τ/π` on the cell. The cells and zeros are in
`Multiplier/Zeros.lean`, the potentials in `Multiplier/Potential.lean`, and the Laplacian of
`|Im z|` in `Multiplier/Laplacian.lean`.
-/

open Set Filter Topology MeasureTheory Complex InnerProductSpace AnalysisToolkit
open scoped ENNReal NNReal Laplacian ContDiff

@[expose] public noncomputable section

namespace BandLip

variable {τ : ℝ} {Λ : Set ℝ}

/-- `S` is entire, vanishes on `Λ` and on the set `Z` of additional zeros, and
`|S(z)| ≃ e^{τ |Im z|}` away from the zeros. The set `Z` is in `1 ≤ |Im z| ≤ 2`, is relatively
dense and has a bounded number of points over each interval. -/
structure IsMultiplier (τ : ℝ) (Λ : Set ℝ) (S : ℂ → ℂ) (Z : Set ℂ) : Prop where
  differentiable : Differentiable ℂ S
  eq_zero : ∀ x ∈ Λ, S x = 0
  eq_zero' : ∀ w ∈ Z, S w = 0
  norm_le : ∃ C : ℝ, ∀ z : ℂ, ‖S z‖ ≤ C * Real.exp (τ * |z.im|)
  le_norm : ∀ κ : ℝ, 0 < κ → ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, (∀ x ∈ Λ, κ ≤ ‖z - x‖) →
    (∀ w ∈ Z, κ ≤ ‖z - w‖) → c * Real.exp (τ * |z.im|) ≤ ‖S z‖
  le_norm_real : ∃ c : ℝ, 0 < c ∧ ∀ x d : ℝ, d ≤ 1 → (∀ y ∈ Λ, d ≤ |x - y|) → c * d ≤ ‖S x‖
  im_mem : ∀ w ∈ Z, 1 ≤ |w.im| ∧ |w.im| ≤ 2
  relDense : ∃ G : ℝ, ∀ x : ℝ, ∃ w ∈ Z, ‖w - x‖ ≤ G
  encard_le : ∃ N : ℕ, ∀ x : ℝ, (Complex.re '' Z ∩ Icc x (x + 1)).encard ≤ N

namespace Multiplier

/-! ### The weak Laplacian (step 4) -/

section

variable {L ρ : ℝ} {N : ℕ} {w : ℤ → Fin N → ℂ}

/-- The number of times that `a` appears among the zeros of the cells. -/
private def zeroMult (w : ℤ → Fin N → ℂ) (a : ℂ) : ℕ := Nat.card {p : ℤ × Fin N // w p.1 p.2 = a}

/-- The function `v = log |S|`. -/
private def logModulus (τ L : ℝ) (w : ℤ → Fin N → ℂ) (z : ℂ) : ℝ := τ * |z.im| + totalPot τ L w z

/-- A zero of the cell `j` is almost as far from the origin as the centre of the cell. -/
private theorem abs_cellCentre_sub_le_norm (h : IsCellZeros τ L ρ w) (j : ℤ) (k : Fin N) :
    |cellCentre L j| - ρ ≤ ‖w j k‖ := by
  have h1 := norm_le_norm_add_norm_sub (w j k) (cellCentre L j : ℂ)
  rw [norm_real, Real.norm_eq_abs] at h1
  linarith [h.near j k]

/-- The cells far from the origin. -/
private theorem lt_abs_cellCentre (hL : 0 < L) {r : ℝ} {j : ℤ}
    (hj : j ∉ Finset.Icc (-(⌈r / L⌉₊ + 1 : ℤ)) (⌈r / L⌉₊ + 1)) : r < |cellCentre L j| := by
  set M : ℕ := ⌈r / L⌉₊ with hM
  have h1 : r ≤ M * L := (div_le_iff₀ hL).1 (Nat.le_ceil _)
  have h2 : (M : ℤ) + 2 ≤ |j| := by
    rw [Finset.mem_Icc] at hj
    rcases le_total 0 j with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have h3 : (M : ℝ) + 2 ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast h2
  have h4 : |(j : ℝ)| - 1 / 2 ≤ |(j : ℝ) + 1 / 2| := by
    have := abs_sub_abs_le_abs_sub (j : ℝ) (-(1 / 2))
    rw [abs_neg, sub_neg_eq_add, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    exact this
  rw [cellCentre, abs_mul, abs_of_pos hL]
  nlinarith

/-- There are finitely many zeros in a disc. -/
private theorem finite_norm_le (h : IsCellZeros τ L ρ w) (R : ℝ) :
    {p : ℤ × Fin N | ‖w p.1 p.2‖ ≤ R}.Finite := by
  set s := Finset.Icc (-(⌈(R + ρ) / L⌉₊ + 1 : ℤ)) (⌈(R + ρ) / L⌉₊ + 1)
  refine (s ×ˢ (Finset.univ : Finset (Fin N))).finite_toSet.subset fun p hp ↦ ?_
  rw [Finset.mem_coe, Finset.mem_product]
  refine ⟨by_contra fun hn ↦ ?_, Finset.mem_univ _⟩
  have h1 := lt_abs_cellCentre h.pos hn
  have h2 := abs_cellCentre_sub_le_norm h p.1 p.2
  rw [mem_ofPred_eq] at hp
  linarith

/-- The multiplicity of `a` is not zero exactly if `a` is one of the zeros. -/
private theorem zeroMult_ne_zero_iff (h : IsCellZeros τ L ρ w) (a : ℂ) :
    zeroMult w a ≠ 0 ↔ ∃ j k, w j k = a := by
  have : Finite {p : ℤ × Fin N // w p.1 p.2 = a} :=
    ((finite_norm_le h ‖a‖).subset (show {p : ℤ × Fin N | w p.1 p.2 = a} ⊆ _ from
      fun p (hp : w p.1 p.2 = a) ↦ by simp [hp])).to_subtype
  rw [zeroMult, Nat.card_ne_zero, and_iff_left this]
  exact ⟨fun ⟨⟨p, hp⟩⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨j, k, hjk⟩ ↦ ⟨⟨(j, k), hjk⟩⟩⟩

/-- On a disc, `v` is `τ |Im z|` plus the potentials of finitely many cells plus a continuous
function, whose terms are uniformly summable. -/
private theorem exists_decomposition (h : IsCellZeros τ L ρ w) (R : ℝ) :
    ∃ (s : Finset ℤ) (b : ℤ → ℝ), Summable b ∧
      (∀ j ∉ s, R + 2 * ρ < |cellCentre L j|) ∧
      (∀ x : ℝ, |x| ≤ R → ∃ j ∈ s, x ∈ Ioc (j * L) ((j + 1) * L)) ∧
      (∀ j ∉ s, ∀ z ∈ Metric.closedBall (0 : ℂ) R, |cellPot τ L w j z| ≤ b j) ∧
      (∀ j ∉ s, ContinuousOn (cellPot τ L w j) (Metric.closedBall 0 R)) := by
  have hL := h.pos
  have hρ := h.one_le
  set M : ℕ := ⌈(R + 2 * ρ) / L⌉₊
  set s := Finset.Icc (-(M + 1 : ℤ)) (M + 1) with hs
  set T := Finset.Icc ⌊-R / L⌋ ⌊R / L⌋ with hT
  have hfar (j : ℤ) (hj : j ∉ s) : R + 2 * ρ < |cellCentre L j| := lt_abs_cellCentre hL hj
  have hz2 (j : ℤ) (hj : j ∉ s) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
      2 * ρ ≤ ‖z - cellCentre L j‖ := by
    rw [mem_closedBall_zero_iff] at hz
    have h1 := norm_le_norm_add_norm_sub z (cellCentre L j : ℂ)
    rw [norm_real, Real.norm_eq_abs] at h1
    linarith [hfar j hj]
  refine ⟨s, fun j ↦ ∑ m ∈ T, farBound L ρ N (j - m), ?_, hfar, fun x hx ↦ ?_,
    fun j hj z hz ↦ ?_, fun j hj ↦ ?_⟩
  · exact summable_sum fun m _ ↦
      (summable_farBound L ρ N).comp_injective (sub_left_injective (b := m))
  · refine ⟨⌈x / L⌉ - 1, ?_, ?_, ?_⟩
    · have h1 : (R + 2 * ρ) ≤ M * L := (div_le_iff₀ hL).1 (Nat.le_ceil _)
      have h3 : x / L ≤ ⌈x / L⌉ := Int.le_ceil _
      have h4 : |x / L| ≤ M := by
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; linarith
      rw [abs_le] at h4
      have h5 : -(M : ℤ) ≤ ⌈x / L⌉ := by exact_mod_cast h4.1.trans h3
      have h6 : ⌈x / L⌉ ≤ (M : ℤ) := Int.ceil_le.2 (by exact_mod_cast h4.2)
      rw [hs, Finset.mem_Icc]
      omega
    · have := (lt_div_iff₀ hL).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one (x / L)))
      push_cast
      linarith
    · have := (div_le_iff₀ hL).1 (Int.le_ceil (x / L))
      push_cast
      linarith
  · refine (h.abs_cellPot_le_farBound (hz2 j hj z hz)).trans ?_
    refine Finset.single_le_sum (f := fun m ↦ farBound L ρ N (j - m))
      (fun m _ ↦ farBound_nonneg ..) ?_
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_le.1 ((abs_re_le_norm z).trans hz)
    rw [hT, Finset.mem_Icc]
    exact ⟨Int.floor_le_floor (by gcongr; exact h1.1), Int.floor_le_floor (by gcongr; exact h1.2)⟩
  · refine ContinuousOn.sub (continuousOn_finsetSum _ fun k _ ↦ ?_)
      (continuousOn_const.mul (continuous_linePot L j).continuousOn)
    refine ContinuousOn.log (by fun_prop) fun z hz ↦ ?_
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    linarith [hz2 j hj _ hz, h.near j k]

/-- The part of the sum of the potentials outside a finite set of cells. -/
private def tailPot (τ L : ℝ) (w : ℤ → Fin N → ℂ) (s : Finset ℤ) (z : ℂ) : ℝ :=
  ∑' j, if j ∈ s then 0 else cellPot τ L w j z

/-- `v` as `τ |Im z|`, the potentials of the cells of `s` and the rest of the sum. -/
private theorem logModulus_eq (h : IsCellZeros τ L ρ w) (s : Finset ℤ) (z : ℂ) :
    logModulus τ L w z =
      τ * |z.im| + ∑ j ∈ s, cellPot τ L w j z + tailPot τ L w s z := by
  have h1 : HasSum (fun j ↦ if j ∈ s then cellPot τ L w j z else 0)
      (∑ j ∈ s, cellPot τ L w j z) := by
    have := hasSum_sum_of_ne_finset_zero (s := s) (L := .unconditional ℤ)
      (f := fun j ↦ if j ∈ s then cellPot τ L w j z else 0) fun j hj ↦ ite_eq_right hj
    rwa [Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj] at this
  have h2 : tailPot τ L w s z = totalPot τ L w z - ∑ j ∈ s, cellPot τ L w j z := by
    rw [tailPot, totalPot, ← h1.tsum_eq, ← (h.summable_cellPot z).tsum_sub h1.summable]
    exact tsum_congr fun j ↦ by split_ifs <;> simp
  rw [logModulus, h2]
  ring

/-- The rest of the sum of the potentials is continuous where it converges uniformly. -/
private theorem continuousOn_tailPot {s : Finset ℤ} {b : ℤ → ℝ} (hb : Summable b) {R : ℝ}
    (hle : ∀ j ∉ s, ∀ z ∈ Metric.closedBall (0 : ℂ) R, |cellPot τ L w j z| ≤ b j)
    (hc : ∀ j ∉ s, ContinuousOn (cellPot τ L w j) (Metric.closedBall 0 R)) :
    ContinuousOn (tailPot τ L w s) (Metric.closedBall 0 R) := by
  refine continuousOn_tsum (u := fun j ↦ |b j|) (fun j ↦ ?_) hb.abs fun j z hz ↦ ?_
  · split_ifs with hj
    · exact continuousOn_const
    · exact hc j hj
  · split_ifs with hj
    · simp
    · exact (hle j hj z hz).trans (le_abs_self _)

/-- `z ↦ log ‖z - a‖` is locally integrable. -/
private theorem locallyIntegrable_log_norm_sub' (a : ℂ) :
    LocallyIntegrable fun z : ℂ ↦ Real.log ‖z - a‖ := by
  simp_rw [norm_sub_rev _ a]
  exact TauCeti.locallyIntegrable_log_norm_sub a

/-- The potential of a cell is locally integrable. -/
private theorem locallyIntegrable_cellPot (j : ℤ) : LocallyIntegrable (cellPot τ L w j) :=
  (locallyIntegrable_finsetSum _ fun k _ ↦ locallyIntegrable_log_norm_sub' (w j k)).sub
    (continuous_const.mul (continuous_linePot L j)).locallyIntegrable

/-- The distributional Laplacian of the potential of a cell. -/
private theorem integral_cellPot_mul_laplacian (h : IsCellZeros τ L ρ w) (j : ℤ) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∫ z, cellPot τ L w j z * Δ χ z =
      2 * Real.pi * (∑ k, χ (w j k) - τ / Real.pi * ∫ t in (j * L)..((j + 1) * L), χ t) := by
  have hχ2 : ContDiff ℝ 2 χ := contDiff_infty.1 hχ 2
  have hlog (k : Fin N) : Integrable fun z ↦ Real.log ‖z - w j k‖ * Δ χ z :=
    (locallyIntegrable_log_norm_sub' (w j k)).integrable_smul_right_of_hasCompactSupport
      hχ2.continuous_laplacian hc.laplacian
  have hline : Integrable fun z ↦ linePot L j z * Δ χ z :=
    ((continuous_linePot L j).mul
      hχ2.continuous_laplacian).integrable_of_hasCompactSupport hc.laplacian.mul_left
  have hab : (j : ℝ) * L ≤ (j + 1) * L := by nlinarith [h.pos]
  have hI : ∫ z, linePot L j z * Δ χ z = 2 * Real.pi * ∫ t in (j * L)..((j + 1) * L), χ t := by
    set μ : Measure ℝ := volume.restrict (Ioc (j * L) ((j + 1) * L))
    have hof : Measurable fun t : ℝ ↦ (t : ℂ) := continuous_ofReal.measurable
    set ν : Measure ℂ := μ.map (fun t : ℝ ↦ (t : ℂ)) with hν
    have h1 (z : ℂ) : linePot L j z = ∫ v, Real.log ‖z - v‖ ∂ν := by
      rw [hν, integral_map hof.aemeasurable (by
        exact (Measurable.aestronglyMeasurable (by fun_prop))), linePot,
        intervalIntegral.integral_of_le hab]
    have h2 : ∫ v, χ v ∂ν = ∫ t in (j * L)..((j + 1) * L), χ t := by
      rw [hν, integral_map hof.aemeasurable hχ.continuous.aestronglyMeasurable,
        intervalIntegral.integral_of_le hab]
    have h3 : ∀ᵐ v ∂ν, v ∈ Complex.ofReal '' Icc (j * L) ((j + 1) * L) := by
      exact (ae_map_iff hof.aemeasurable
        (isCompact_Icc.image continuous_ofReal).measurableSet).2
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          mem_image_of_mem _ (Ioc_subset_Icc_self ht))
    simp_rw [h1]
    rw [← h2]
    exact integral_integral_log_norm_sub_mul_laplacian ν
      (isCompact_Icc.image continuous_ofReal).isBounded h3 hχ2 hc
  have e (z : ℂ) : cellPot τ L w j z * Δ χ z =
      ∑ k, Real.log ‖z - w j k‖ * Δ χ z - τ / Real.pi * (linePot L j z * Δ χ z) := by
    rw [cellPot, sub_mul, Finset.sum_mul, mul_assoc]
  simp_rw [e]
  rw [integral_sub (integrable_finsetSum _ fun k _ ↦ hlog k) (hline.const_mul _),
    integral_finsetSum _ fun k _ ↦ hlog k, integral_const_mul, hI]
  simp_rw [integral_log_norm_sub_mul_laplacian hχ2 hc]
  rw [← Finset.mul_sum]
  ring

/-- `v` is locally integrable. -/
private theorem locallyIntegrable_logModulus (h : IsCellZeros τ L ρ w) :
    LocallyIntegrable (logModulus τ L w) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨s, b, hb, -, -, hle, hcont⟩ := exists_decomposition h R
  refine IntegrableOn.mono_set ?_ hR
  have hB := isCompact_closedBall (0 : ℂ) R
  have h1 : IntegrableOn (fun z : ℂ ↦ τ * |z.im|) (Metric.closedBall 0 R) :=
    (continuous_const.mul (continuous_abs.comp continuous_im)).continuousOn.integrableOn_compact hB
  have h2 : IntegrableOn (fun z ↦ ∑ j ∈ s, cellPot τ L w j z) (Metric.closedBall 0 R) :=
    (locallyIntegrable_finsetSum s fun j _ ↦
      locallyIntegrable_cellPot j).integrableOn_isCompact hB
  have h3 := (continuousOn_tailPot hb hle hcont).integrableOn_compact (μ := volume) hB
  exact ((h1.add h2).add h3).congr_fun (fun z _ ↦ (logModulus_eq h s z).symm)
    measurableSet_closedBall

/-- `v` is continuous at the points that are not zeros. -/
private theorem continuousAt_logModulus (h : IsCellZeros τ L ρ w) {z : ℂ} (hz : ∀ j k, w j k ≠ z) :
    ContinuousAt (logModulus τ L w) z := by
  obtain ⟨s, b, hb, -, -, hle, hcont⟩ := exists_decomposition h (‖z‖ + 1)
  have hB : Metric.closedBall (0 : ℂ) (‖z‖ + 1) ∈ 𝓝 z :=
    Metric.closedBall_mem_nhds_of_mem (by simp)
  have h1 : ContinuousAt (fun z : ℂ ↦ τ * |z.im|) z :=
    (continuous_const.mul (continuous_abs.comp continuous_im)).continuousAt
  have h2 : ContinuousAt (fun z ↦ ∑ j ∈ s, cellPot τ L w j z) z := by
    refine tendsto_finsetSum _ fun j _ ↦ ContinuousAt.sub
      (tendsto_finsetSum _ fun k _ ↦ ?_)
      (continuousAt_const.mul (continuous_linePot L j).continuousAt)
    refine ContinuousAt.log (by fun_prop) ?_
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact (hz j k).symm
  have h3 := (continuousOn_tailPot hb hle hcont).continuousAt hB
  exact ((h1.add h2).add h3).congr (Eventually.of_forall fun z ↦ (logModulus_eq h s z).symm)

/-- The potential of a cell far from the support of `χ` has no contribution. -/
private theorem integral_cellPot_mul_laplacian_eq_zero (h : IsCellZeros τ L ρ w) {j : ℤ}
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {R : ℝ}
    (hχ0 : ∀ z : ℂ, R < ‖z‖ → χ z = 0) (hj : R + 2 * ρ < |cellCentre L j|) :
    ∫ z, cellPot τ L w j z * Δ χ z = 0 := by
  have hρ := h.one_le
  rw [integral_cellPot_mul_laplacian h j hχ hc]
  have e1 (k : Fin N) : χ (w j k) = 0 := by
    refine hχ0 _ ?_
    linarith [abs_cellCentre_sub_le_norm h j k]
  have e2 : ∫ t in ((j : ℝ) * L)..((j + 1) * L), χ t = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ hχ0 _ ?_)
    rw [uIoc_of_le (by nlinarith [h.pos])] at ht
    have h3 : |t - cellCentre L j| ≤ ρ := by
      rw [abs_le, cellCentre]
      have := h.length_le
      constructor <;> nlinarith [ht.1, ht.2, h.pos]
    have h4 := abs_sub_abs_le_abs_sub (cellCentre L j) t
    rw [abs_sub_comm] at h4
    rw [norm_real, Real.norm_eq_abs]
    linarith
  simp [e1, e2]

/-- The far cells have no contribution: the sum commutes with the integral by uniform
convergence on the support of `χ`. -/
private theorem integral_tailPot_mul_laplacian (h : IsCellZeros τ L ρ w) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {R : ℝ}
    (hR : tsupport χ ⊆ Metric.closedBall 0 R) {s : Finset ℤ} {b : ℤ → ℝ} (hb : Summable b)
    (hfar : ∀ j ∉ s, R + 2 * ρ < |cellCentre L j|)
    (hle : ∀ j ∉ s, ∀ z ∈ Metric.closedBall (0 : ℂ) R, |cellPot τ L w j z| ≤ b j)
    (hcont : ∀ j ∉ s, ContinuousOn (cellPot τ L w j) (Metric.closedBall 0 R)) :
    Integrable (fun z ↦ tailPot τ L w s z * Δ χ z) ∧ ∫ z, tailPot τ L w s z * Δ χ z = 0 := by
  have hχ2 : ContDiff ℝ 2 χ := contDiff_infty.1 hχ 2
  have hχ0 (z : ℂ) (hz : R < ‖z‖) : χ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := mem_closedBall_zero_iff.1 (hR hm)
      linarith
  have hΔ0 (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) R) : Δ χ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hz (hR (TauCeti.tsupport_laplacian_subset χ hm))
  have hΔc := hχ2.continuous_laplacian
  set F : ℤ → ℂ → ℝ := fun j z ↦ (if j ∈ s then 0 else cellPot τ L w j z) * Δ χ z with hF
  have hF0 (j : ℤ) : ∫ z, F j z = 0 := by
    by_cases hj : j ∈ s
    · simp [hF, hj]
    simp only [hF, ite_eq_right hj]
    exact integral_cellPot_mul_laplacian_eq_zero h hχ hc hχ0 (hfar j hj)
  have hFb (j : ℤ) (z : ℂ) : ‖F j z‖ ≤ |b j| * ‖Δ χ z‖ := by
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [hF, norm_mul]
      gcongr
      split_ifs with hj
      · simp
      · exact (hle j hj z hz).trans (le_abs_self _)
    · simp [hF, hΔ0 z hz]
  have hFi (j : ℤ) : Integrable (F j) := by
    by_cases hj : j ∈ s
    · simp [hF, hj]
    · simpa [hF, hj] using
        (locallyIntegrable_cellPot j).integrable_smul_right_of_hasCompactSupport hΔc hc.laplacian
  have hFs : Summable fun j ↦ ∫ z, ‖F j z‖ := by
    refine (hb.abs.mul_right (∫ z, ‖Δ χ z‖)).of_nonneg_of_le
      (fun j ↦ integral_nonneg fun z ↦ norm_nonneg _) fun j ↦ ?_
    rw [← integral_const_mul]
    exact integral_mono (hFi j).norm
      ((hΔc.integrable_of_hasCompactSupport hc.laplacian).norm.const_mul _) (hFb j)
  refine ⟨?_, ?_⟩
  · refine (integrableOn_iff_integrable_of_support_subset
      (s := Metric.closedBall (0 : ℂ) R) ?_).1 ?_
    · exact Function.support_subset_iff'.2 fun z hz ↦ by rw [hΔ0 z hz, mul_zero]
    · exact ((continuousOn_tailPot hb hle hcont).mul hΔc.continuousOn).integrableOn_compact
        (isCompact_closedBall _ _)
  · have htail (z : ℂ) : tailPot τ L w s z * Δ χ z = ∑' j, F j z := by
      rw [tailPot, ← tsum_mul_right]
    simp_rw [htail]
    rw [← integral_tsum_of_summable_integral_norm hFi hFs]
    simp [hF0]

/-- The integrals of `χ` over cells that cover the support of `χ` on the line add up to its
integral. -/
private theorem sum_integral_cell_eq (hL : 0 < L) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) {R : ℝ} (hχ0 : ∀ z : ℂ, R < ‖z‖ → χ z = 0) {s : Finset ℤ}
    (hcover : ∀ x : ℝ, |x| ≤ R → ∃ j ∈ s, x ∈ Ioc (j * L) ((j + 1) * L)) :
    ∑ j ∈ s, ∫ t in ((j : ℝ) * L)..((j + 1) * L), χ t = ∫ x : ℝ, χ x := by
  have hab (j : ℤ) : (j : ℝ) * L ≤ (j + 1) * L := by nlinarith
  have hχi : Integrable fun x : ℝ ↦ χ x :=
    (hχ.comp continuous_ofReal).integrable_of_hasCompactSupport
      (hc.comp_isClosedEmbedding Complex.isometry_ofReal.isClosedEmbedding)
  have hd : (s : Set ℤ).Pairwise
      (Function.onFun Disjoint fun j : ℤ ↦ Ioc ((j : ℝ) * L) ((j + 1) * L)) := by
    intro i _ j _ hij
    have := (pairwise_disjoint_Ioc_add_zsmul (0 : ℝ) L) hij
    simpa [Function.onFun, zsmul_eq_mul] using this
  simp_rw [intervalIntegral.integral_of_le (hab _)]
  rw [← integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioc) hd fun _ _ ↦ hχi.integrableOn]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hχ0 _ ?_
  rw [norm_real, Real.norm_eq_abs]
  refine lt_of_not_ge fun hxR ↦ hx ?_
  obtain ⟨j, hj, hxj⟩ := hcover x hxR
  exact mem_biUnion hj hxj

/-- `∫ v Δχ` is `2π` times the sum of `χ` over the zeros of the cells near the support of `χ`:
the length measures of the cells cancel the Laplacian of `τ |Im z|`. -/
private theorem integral_logModulus_mul_laplacian (h : IsCellZeros τ L ρ w) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {R : ℝ}
    (hR : tsupport χ ⊆ Metric.closedBall 0 R) {s : Finset ℤ} {b : ℤ → ℝ} (hb : Summable b)
    (hfar : ∀ j ∉ s, R + 2 * ρ < |cellCentre L j|)
    (hcover : ∀ x : ℝ, |x| ≤ R → ∃ j ∈ s, x ∈ Ioc (j * L) ((j + 1) * L))
    (hle : ∀ j ∉ s, ∀ z ∈ Metric.closedBall (0 : ℂ) R, |cellPot τ L w j z| ≤ b j)
    (hcont : ∀ j ∉ s, ContinuousOn (cellPot τ L w j) (Metric.closedBall 0 R)) :
    ∫ z, logModulus τ L w z * Δ χ z = 2 * Real.pi * ∑ j ∈ s, ∑ k, χ (w j k) := by
  have hχ2 : ContDiff ℝ 2 χ := contDiff_infty.1 hχ 2
  have hχ0 (z : ℂ) (hz : R < ‖z‖) : χ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := mem_closedBall_zero_iff.1 (hR hm)
      linarith
  have hΔc := hχ2.continuous_laplacian
  have h1 : Integrable fun z : ℂ ↦ τ * |z.im| * Δ χ z :=
    ((continuous_const.mul (continuous_abs.comp continuous_im)).mul
      hΔc).integrable_of_hasCompactSupport hc.laplacian.mul_left
  have h2 (j : ℤ) : Integrable fun z ↦ cellPot τ L w j z * Δ χ z :=
    (locallyIntegrable_cellPot j).integrable_smul_right_of_hasCompactSupport hΔc hc.laplacian
  obtain ⟨h3, h4⟩ := integral_tailPot_mul_laplacian h hχ hc hR hb hfar hle hcont
  have h5 := sum_integral_cell_eq h.pos hχ.continuous hc hχ0 hcover
  have e (z : ℂ) : logModulus τ L w z * Δ χ z = τ * |z.im| * Δ χ z +
      ∑ j ∈ s, cellPot τ L w j z * Δ χ z + tailPot τ L w s z * Δ χ z := by
    rw [logModulus_eq h s, add_mul, add_mul, Finset.sum_mul]
  have h7 : ∫ z : ℂ, τ * |z.im| * Δ χ z = τ * (2 * ∫ x : ℝ, χ x) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_abs_im_mul_laplacian hχ hc]
  have h8 : Integrable fun z ↦ ∑ j ∈ s, cellPot τ L w j z * Δ χ z :=
    integrable_finsetSum _ fun j _ ↦ h2 j
  have h9 : Integrable fun z : ℂ ↦
      τ * |z.im| * Δ χ z + ∑ j ∈ s, cellPot τ L w j z * Δ χ z := h1.add h8
  simp_rw [e]
  rw [integral_add h9 h3, integral_add h1 h8, integral_finsetSum _ fun j _ ↦ h2 j, h4, h7]
  simp_rw [integral_cellPot_mul_laplacian h _ hχ hc]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, h5]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- The sum of `χ` over the zeros of the cells of `s`, counted with multiplicity, if the cells of
`s` contain all the zeros where `χ` does not vanish. -/
private theorem finsum_zeroMult_mul_eq {χ : ℂ → ℝ} {s : Finset ℤ}
    (hs : ∀ (j : ℤ) (k : Fin N), χ (w j k) ≠ 0 → j ∈ s) :
    ∑ᶠ a, (zeroMult w a : ℝ) * χ a = ∑ j ∈ s, ∑ k, χ (w j k) := by
  set P := s ×ˢ (Finset.univ : Finset (Fin N))
  set W : ℤ × Fin N → ℂ := fun p ↦ w p.1 p.2
  have hcard (a : ℂ) (ha : χ a ≠ 0) : (P.filter fun p ↦ W p = a).card = zeroMult w a := by
    rw [zeroMult]
    refine (Nat.subtype_card _ fun p ↦ ?_).symm
    rw [Finset.mem_filter, and_iff_right_of_imp]
    rintro rfl
    exact Finset.mem_product.2 ⟨hs _ _ ha, Finset.mem_univ _⟩
  rw [finsum_eq_sum_of_support_subset (s := P.image W),
    ← Finset.sum_product' s Finset.univ fun j k ↦ χ (w j k)]
  · change _ = ∑ p ∈ P, χ (W p)
    rw [Finset.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases eq_or_ne (χ a) 0 with ha | ha
    · simp [ha]
    · rw [hcard a ha, nsmul_eq_mul]
  · intro a ha
    rw [Function.mem_support] at ha
    have h9 : χ a ≠ 0 := right_ne_zero_of_mul ha
    have h10 : zeroMult w a ≠ 0 := by exact_mod_cast left_ne_zero_of_mul ha
    rw [← hcard a h9, Finset.card_ne_zero] at h10
    obtain ⟨p, hp⟩ := h10
    rw [Finset.mem_filter] at hp
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp⟩)

/-- **Step 4**: `v` is weakly the logarithm of the modulus of a holomorphic function with the
zeros of the cells. -/
private theorem isWeakLogModulus_logModulus (h : IsCellZeros τ L ρ w) :
    IsWeakLogModulus univ (logModulus τ L w) (zeroMult w) := by
  have hsupp (a : ℂ) : a ∈ Function.support (zeroMult w) ↔ ∃ j k, w j k = a :=
    zeroMult_ne_zero_iff h a
  refine ⟨fun K _ hK ↦ ?_, (locallyIntegrable_logModulus h).locallyIntegrableOn _,
    fun z hz ↦ (continuousAt_logModulus h fun j k e ↦
      hz.2 ((hsupp _).2 ⟨j, k, e⟩)).continuousWithinAt, fun χ hχ hc _ ↦ ?_⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine ((finite_norm_le h R).image fun p ↦ w p.1 p.2).subset fun a ha ↦ ?_
    obtain ⟨j, k, rfl⟩ := (hsupp a).1 ha.2
    exact ⟨(j, k), hR _ ha.1, rfl⟩
  · obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨s, b, hb, hfar, hcover, hle, hcont⟩ := exists_decomposition h R
    rw [integral_logModulus_mul_laplacian h hχ hc hR hb hfar hcover hle hcont,
      finsum_zeroMult_mul_eq fun j k hk ↦ ?_]
    refine by_contra fun hn ↦ ?_
    have := mem_closedBall_zero_iff.1 (hR (subset_tsupport χ hk))
    linarith [abs_cellCentre_sub_le_norm h j k, hfar j hn, h.one_le]

/-! ### Bounds (step 3) -/

/-- The bounds of `v` in terms of the logarithms of the distances to the near zeros. -/
private theorem exists_abs_logModulus_sub_le (h : IsCellZeros τ L ρ w) :
    ∃ C : ℝ, ∀ z : ℂ, |logModulus τ L w z - τ * |z.im| -
      ∑ p ∈ nearCells L ρ z ×ˢ (Finset.univ : Finset (Fin N)),
        Real.log ‖z - w p.1 p.2‖| ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_abs_totalPot_sub_le
  refine ⟨C, fun z ↦ ?_⟩
  rw [logModulus, add_sub_cancel_left,
    Finset.sum_product' _ _ fun j k ↦ Real.log ‖z - w j k‖]
  exact hC z

/-- `v ≤ τ |Im z| + C` everywhere. -/
private theorem exists_logModulus_le (h : IsCellZeros τ L ρ w) :
    ∃ C : ℝ, ∀ z : ℂ, logModulus τ L w z ≤ τ * |z.im| + C := by
  obtain ⟨C, hC⟩ := exists_abs_logModulus_sub_le h
  have hρ := h.one_le
  set K := (2 * ⌈3 * ρ / L⌉ + 1).toNat
  have h3 : 0 ≤ Real.log (3 * ρ) := Real.log_nonneg (by linarith)
  refine ⟨C + (K * N : ℕ) * Real.log (3 * ρ), fun z ↦ ?_⟩
  set P := nearCells L ρ z ×ˢ (Finset.univ : Finset (Fin N)) with hP
  have h1 : ∑ p ∈ P, Real.log ‖z - w p.1 p.2‖ ≤ P.card * Real.log (3 * ρ) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
    have h4 := h.mem_nearCells.1 (Finset.mem_product.1 hp).1
    have h5 : ‖z - w p.1 p.2‖ ≤ 3 * ρ := by
      have := norm_sub_le_norm_sub_add_norm_sub z (cellCentre L p.1 : ℂ) (w p.1 p.2)
      rw [norm_sub_rev (cellCentre L p.1 : ℂ)] at this
      linarith [h.near p.1 p.2]
    rcases (norm_nonneg (z - w p.1 p.2)).eq_or_lt with h6 | h6
    · rw [← h6, Real.log_zero]; exact h3
    · exact Real.log_le_log h6 h5
  have h2 : (P.card : ℝ) ≤ (K * N : ℕ) := by
    rw [hP, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right N (card_nearCells_le L ρ z)
  have h7 := (abs_le.1 (hC z)).2
  rw [← hP] at h7
  linarith [mul_le_mul_of_nonneg_right h2 h3]

/-- A lower bound of `v` from lower bounds of the distances to the zeros, where one zero may be
closer than the others. -/
private theorem exists_le_logModulus (h : IsCellZeros τ L ρ w) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ, ∀ (z : ℂ) (p₀ : ℤ × Fin N) (e : ℝ), e ≤ 0 →
      (∀ p : ℤ × Fin N, Real.log κ + (if p = p₀ then e else 0) ≤ Real.log ‖z - w p.1 p.2‖) →
      τ * |z.im| - C + e ≤ logModulus τ L w z := by
  obtain ⟨C, hC⟩ := exists_abs_logModulus_sub_le h
  set K := (2 * ⌈3 * ρ / L⌉ + 1).toNat
  have h3 : Real.log κ ≤ 0 := Real.log_nonpos hκ.le hκ1
  refine ⟨C - (K * N : ℕ) * Real.log κ, fun z p₀ e he hp ↦ ?_⟩
  set P := nearCells L ρ z ×ˢ (Finset.univ : Finset (Fin N)) with hP
  have h1 : P.card * Real.log κ + e ≤ ∑ p ∈ P, Real.log ‖z - w p.1 p.2‖ := by
    refine le_trans ?_ (Finset.sum_le_sum fun p _ ↦ hp p)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
    split_ifs <;> linarith
  have h2 : (P.card : ℝ) ≤ (K * N : ℕ) := by
    rw [hP, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right N (card_nearCells_le L ρ z)
  have h7 := (abs_le.1 (hC z)).1
  rw [← hP] at h7
  linarith [mul_le_mul_of_nonpos_right h2 h3]

/-! ### The properties of the function (steps 3 and 5) -/

/-- The zeros that are not real are at distance at least one from the real line. -/
private theorem one_le_norm_sub_of_im_ne_zero {a : ℤ → ℝ}
    (hcases : ∀ j k, ((w j k).im = 0 ∧ (w j k).re ∈ Λ) ∨
      (1 ≤ |(w j k).im| ∧ |(w j k).im| ≤ 2 ∧ (w j k).re = a j))
    {j : ℤ} {k : Fin N} (h : (w j k).im ≠ 0) (x : ℝ) : 1 ≤ ‖(x : ℂ) - w j k‖ := by
  rcases hcases j k with h0 | h0
  · exact absurd h0.1 h
  exact h0.1.trans (by simpa using abs_im_le_norm ((x : ℂ) - w j k))

/-- A real zero is a point of `Λ`. -/
private theorem exists_mem_eq_of_im_eq_zero {a : ℤ → ℝ}
    (hcases : ∀ j k, ((w j k).im = 0 ∧ (w j k).re ∈ Λ) ∨
      (1 ≤ |(w j k).im| ∧ |(w j k).im| ≤ 2 ∧ (w j k).re = a j))
    {j : ℤ} {k : Fin N} (h : (w j k).im = 0) : ∃ y ∈ Λ, w j k = y := by
  refine ⟨(w j k).re, ?_, Complex.ext (by simp) (by simp [h])⟩
  rcases hcases j k with h0 | h0
  · exact h0.2
  · rw [h, abs_zero] at h0
    linarith [h0.1]

/-- The lower bound of `v` at distance `κ` from `Λ` and from the additional zeros. -/
private theorem exists_sub_le_logModulus (h : IsCellZeros τ L ρ w) (hN : Nonempty (Fin N))
    {a : ℤ → ℝ} (hcases : ∀ j k, ((w j k).im = 0 ∧ (w j k).re ∈ Λ) ∨
      (1 ≤ |(w j k).im| ∧ |(w j k).im| ≤ 2 ∧ (w j k).re = a j)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ z : ℂ, (∀ x ∈ Λ, κ ≤ ‖z - x‖) →
      (∀ u ∈ {u : ℂ | 1 ≤ |u.im| ∧ ∃ j k, w j k = u}, κ ≤ ‖z - u‖) →
      (∀ j k, w j k ≠ z) ∧ τ * |z.im| - C ≤ logModulus τ L w z := by
  have hκ'0 : 0 < min κ 1 := lt_min hκ one_pos
  obtain ⟨C, hC⟩ := exists_le_logModulus h hκ'0 (min_le_right _ _)
  refine ⟨C, fun z h1 h2 ↦ ?_⟩
  have hdist (j : ℤ) (k : Fin N) : κ ≤ ‖z - w j k‖ := by
    rcases hcases j k with h0 | h0
    · have e : w j k = ((w j k).re : ℂ) := Complex.ext (by simp) (by simp [h0.1])
      rw [e]
      exact h1 _ h0.2
    · exact h2 _ ⟨h0.1, j, k, rfl⟩
  refine ⟨fun j k e ↦ ?_, ?_⟩
  · have := hdist j k
    rw [e, sub_self, norm_zero] at this
    linarith
  obtain ⟨k₀⟩ := hN
  have := hC z (0, k₀) 0 le_rfl fun p ↦ by
    rw [ite_self, add_zero]
    exact Real.log_le_log hκ'0 ((min_le_left _ _).trans (hdist _ _))
  rwa [add_zero] at this

/-- Near a real point at most one zero is closer than half the separation constant of `Λ`. -/
private theorem exists_forall_ne_le_norm_sub (hN : Nonempty (Fin N)) {a : ℤ → ℝ}
    (hcases : ∀ j k, ((w j k).im = 0 ∧ (w j k).re ∈ Λ) ∨
      (1 ≤ |(w j k).im| ∧ |(w j k).im| ≤ 2 ∧ (w j k).re = a j))
    (hinj : ∀ j k j' k', (w j k).im = 0 → w j k = w j' k' → j = j' ∧ k = k') {α κ : ℝ}
    (hsep : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → α ≤ |x - y|) (hκα : κ ≤ α / 2) (hκ1 : κ ≤ 1) (x : ℝ) :
    ∃ p₀ : ℤ × Fin N, ∀ p, p ≠ p₀ → κ ≤ ‖(x : ℂ) - w p.1 p.2‖ := by
  by_cases hc : ∀ p : ℤ × Fin N, κ ≤ ‖(x : ℂ) - w p.1 p.2‖
  · obtain ⟨k₀⟩ := hN
    exact ⟨(0, k₀), fun p _ ↦ hc p⟩
  push Not at hc
  obtain ⟨p₀, hp₀⟩ := hc
  refine ⟨p₀, fun p hp ↦ not_lt.1 fun hlt ↦ hp ?_⟩
  have hreal (q : ℤ × Fin N) (hq : ‖(x : ℂ) - w q.1 q.2‖ < κ) : (w q.1 q.2).im = 0 :=
    by_contra fun hn ↦
      ((hκ1.trans (one_le_norm_sub_of_im_ne_zero hcases hn x)).trans_lt hq).false
  obtain ⟨y₀, m0, e0⟩ := exists_mem_eq_of_im_eq_zero hcases (hreal p₀ hp₀)
  obtain ⟨y, m1, e1⟩ := exists_mem_eq_of_im_eq_zero hcases (hreal p hlt)
  have h1 := hreal p hlt
  rw [e0, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hp₀
  rw [e1, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hlt
  have hre : y = y₀ := by
    by_contra hne
    have h2 := hsep _ m1 _ m0 hne
    have h3 := abs_sub_le y x y₀
    rw [abs_sub_comm y x] at h3
    linarith
  have e : w p.1 p.2 = w p₀.1 p₀.2 := by rw [e0, e1, hre]
  obtain ⟨f1, f2⟩ := hinj _ _ _ _ h1 e
  exact Prod.ext f1 f2

/-- The lower bound of `v` on the real line, at distance `d` from `Λ`. -/
private theorem exists_log_sub_le_logModulus (h : IsCellZeros τ L ρ w) (hN : Nonempty (Fin N))
    {a : ℤ → ℝ} (hcases : ∀ j k, ((w j k).im = 0 ∧ (w j k).re ∈ Λ) ∨
      (1 ≤ |(w j k).im| ∧ |(w j k).im| ≤ 2 ∧ (w j k).re = a j))
    (hinj : ∀ j k j' k', (w j k).im = 0 → w j k = w j' k' → j = j' ∧ k = k')
    (hΛ : IsSeparated Λ) :
    ∃ C : ℝ, ∀ x d : ℝ, 0 < d → d ≤ 1 → (∀ y ∈ Λ, d ≤ |x - y|) →
      (∀ j k, w j k ≠ x) ∧ Real.log d - C ≤ logModulus τ L w x := by
  obtain ⟨α, hα, hsep⟩ := hΛ
  set κ := min (α / 2) 1
  have hκ0 : 0 < κ := lt_min (half_pos hα) one_pos
  have hκ1 : κ ≤ 1 := min_le_right _ _
  obtain ⟨C, hC⟩ := exists_le_logModulus h hκ0 hκ1
  refine ⟨C, fun x d hd0 hd1 hd ↦ ?_⟩
  have hdist (p : ℤ × Fin N) : d ≤ ‖(x : ℂ) - w p.1 p.2‖ := by
    by_cases hp : (w p.1 p.2).im = 0
    · obtain ⟨y, hy, e⟩ := exists_mem_eq_of_im_eq_zero hcases hp
      rw [e, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact hd y hy
    · exact hd1.trans (one_le_norm_sub_of_im_ne_zero hcases hp x)
  have hx (j : ℤ) (k : Fin N) : w j k ≠ x := by
    intro e
    have h1 := hdist (j, k)
    rw [e, sub_self, norm_zero] at h1
    linarith
  refine ⟨hx, ?_⟩
  obtain ⟨p₀, hp₀⟩ :=
    exists_forall_ne_le_norm_sub hN hcases hinj hsep (min_le_left _ _) hκ1 x
  have h1 := hC x p₀ (Real.log d) (Real.log_nonpos hd0.le hd1) fun p ↦ by
    split_ifs with hp
    · have := Real.log_le_log hd0 (hdist p)
      linarith [Real.log_nonpos hκ0.le hκ1]
    · rw [add_zero]
      exact Real.log_le_log hκ0 (hp₀ p hp)
  rw [ofReal_im, abs_zero, mul_zero, zero_sub] at h1
  linarith

/-- The real parts of the additional zeros have a bounded number of points over each interval of
length one. -/
private theorem encard_re_image_inter_Icc_le (hL : 0 < L) {a : ℤ → ℝ}
    (ha : ∀ j, |a j - cellCentre L j| ≤ ρ) {Z : Set ℂ} (hZ : ∀ z ∈ Z, ∃ j : ℤ, z.re = a j)
    (x : ℝ) :
    (Complex.re '' Z ∩ Icc x (x + 1)).encard ≤ ((⌊(2 * ρ + 1) / L⌋ + 1).toNat : ℕ) := by
  set T := Finset.Icc ⌈(x - ρ) / L - 1 / 2⌉ ⌊(x + 1 + ρ) / L - 1 / 2⌋ with hT
  have hsub : Complex.re '' Z ∩ Icc x (x + 1) ⊆ (T.image a : Set ℝ) := by
    rintro t ⟨⟨z, hz, rfl⟩, ht⟩
    obtain ⟨j, e⟩ := hZ z hz
    rw [e] at ht ⊢
    refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ ?_)
    have h1 := abs_le.1 (ha j)
    rw [cellCentre] at h1
    rw [hT, Finset.mem_Icc, Int.ceil_le, Int.le_floor, sub_le_iff_le_add, le_sub_iff_add_le,
      div_le_iff₀ hL, le_div_iff₀ hL]
    constructor <;> linarith [ht.1, ht.2, h1.1, h1.2]
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  refine Nat.cast_le.2 (Finset.card_image_le.trans ?_)
  rw [hT, Int.card_Icc]
  refine Int.toNat_le_toNat ?_
  have h1 : ⌊(x + 1 + ρ) / L - 1 / 2⌋ - ⌈(x - ρ) / L - 1 / 2⌉ ≤ ⌊(2 * ρ + 1) / L⌋ := by
    rw [Int.le_floor]
    push_cast
    have h2 := Int.floor_le ((x + 1 + ρ) / L - 1 / 2)
    have h3 := Int.le_ceil ((x - ρ) / L - 1 / 2)
    have h4 : (x + 1 + ρ) / L - (x - ρ) / L = (2 * ρ + 1) / L := by ring
    linarith
  omega

end

end Multiplier

open Multiplier

/-- **Lemma 3 of [12]**, in the form used in Section 4. -/
theorem exists_isMultiplier (hτ : 0 < τ) (hΛ : IsSeparated Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    ∃ (S : ℂ → ℂ) (Z : Set ℂ), IsMultiplier τ Λ S Z := by
  obtain ⟨N, L, ρ, w, a, h, ha, hcases, hmem, hinj, hex⟩ := exists_zeros hτ hΛ hD
  have hL := h.pos
  have hN : Nonempty (Fin N) := let ⟨k, _⟩ := hex 0; ⟨k⟩
  obtain ⟨S, hS, hnorm, hord⟩ :=
    (isWeakLogModulus_logModulus h).exists_analyticOnNhd_norm_eq_exp_univ
  have hzero (z : ℂ) (j : ℤ) (k : Fin N) (hz : w j k = z) : S z = 0 := by
    refine apply_eq_zero_of_analyticOrderAt_ne_zero (𝕜 := ℂ) ?_
    rw [hord]
    exact_mod_cast (zeroMult_ne_zero_iff h z).2 ⟨j, k, hz⟩
  have hnz (z : ℂ) (hz : ∀ j k, w j k ≠ z) : ‖S z‖ = Real.exp (logModulus τ L w z) :=
    hnorm z (not_not.1 fun hn ↦ by
      obtain ⟨j, k, e⟩ := (zeroMult_ne_zero_iff h z).1 hn
      exact hz j k e)
  have hZ (j : ℤ) (k : Fin N) (hk : 1 ≤ |(w j k).im|) :
      |(w j k).im| ≤ 2 ∧ (w j k).re = a j := by
    rcases hcases j k with h0 | h0
    · rw [h0.1, abs_zero] at hk
      linarith
    · exact h0.2
  refine ⟨S, {z | 1 ≤ |z.im| ∧ ∃ j k, w j k = z}, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun z ↦ (hS z (mem_univ z)).differentiableAt
  · intro x hx
    obtain ⟨j, k, e⟩ := hmem x hx
    exact hzero _ j k e
  · rintro z ⟨-, j, k, e⟩
    exact hzero _ j k e
  · obtain ⟨C, hC⟩ := exists_logModulus_le h
    refine ⟨Real.exp C, fun z ↦ ?_⟩
    rw [← Real.exp_add, add_comm]
    by_cases hz : ∀ j k, w j k ≠ z
    · rw [hnz z hz]
      exact Real.exp_le_exp.2 (hC z)
    · push Not at hz
      obtain ⟨j, k, e⟩ := hz
      rw [hzero z j k e, norm_zero]
      positivity
  · intro κ hκ
    obtain ⟨C, hC⟩ := exists_sub_le_logModulus h hN hcases hκ
    refine ⟨Real.exp (-C), Real.exp_pos _, fun z h1 h2 ↦ ?_⟩
    obtain ⟨hz, hle⟩ := hC z h1 h2
    rw [hnz z hz, ← Real.exp_add, neg_add_eq_sub]
    exact Real.exp_le_exp.2 hle
  · obtain ⟨C, hC⟩ := exists_log_sub_le_logModulus h hN hcases hinj hΛ
    refine ⟨Real.exp (-C), Real.exp_pos _, fun x d hd1 hd ↦ ?_⟩
    rcases le_or_gt d 0 with hd0 | hd0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hd0).trans (norm_nonneg _)
    obtain ⟨hx, hle⟩ := hC x d hd0 hd1 hd
    rw [hnz x hx]
    refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 hle)
    rw [sub_eq_neg_add, Real.exp_add, Real.exp_log hd0]
  · rintro z ⟨h1, j, k, rfl⟩
    exact ⟨h1, (hZ j k h1).1⟩
  · refine ⟨ρ + L, fun x ↦ ?_⟩
    set j := ⌊x / L⌋
    obtain ⟨k, hk⟩ := hex j
    refine ⟨w j k, ⟨hk, j, k, rfl⟩, ?_⟩
    have h1 : (j : ℝ) * L ≤ x := (le_div_iff₀ hL).1 (Int.floor_le _)
    have h2 : x < (j + 1) * L := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one _)
    have h3 : ‖(cellCentre L j : ℂ) - x‖ ≤ L := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le, cellCentre]
      constructor <;> linarith
    have := norm_sub_le_norm_sub_add_norm_sub (w j k) (cellCentre L j : ℂ) x
    linarith [h.near j k]
  · refine ⟨_, encard_re_image_inter_Icc_le hL ha ?_⟩
    rintro z ⟨hz, j, k, rfl⟩
    exact ⟨j, (hZ j k hz).2⟩

end BandLip
