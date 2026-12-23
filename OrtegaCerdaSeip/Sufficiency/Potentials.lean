/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Lemma3.Potential
public import OrtegaCerdaSeip.Products.BlaschkeCarleson
public import OrtegaCerdaSeip.Carleson.Poisson
public import OrtegaCerdaSeip.Carleson.Sequences
public import OrtegaCerdaSeip.Sufficiency.PoissonIntegrals

/-!
# M12 (Sufficiency) — potentials: Poisson identities, `U_1 = π|Im z|`, and `Φ + U_m`

See `blueprint/M12_Potentials.md`.  Paper, pp. 407–408.

Notation: `λ = ξ + iη ∈ Λ`, `s = |η|`, `P_s(t − ξ) = s/(π((t − ξ)² + s²))` (`poissonKer s ξ t`).

* **Poisson identities** (§1.1–§1.3): `∫ P_s = 1`, the semigroup law `P_b * P_s = P_{b+s}`,
  `∫ log|z − t| P_s(t − ξ) dt = log|Re z − ξ + i(|Im z| + s)|`
  (`integral_log_norm_sub_mul_poissonKer`), and the principal value
  `PV ∫ P_s(t − ξ) dt/t = ξ/(ξ² + s²)`, in the form `poissonConv_eq`.
* **Potentials** (§1.4–§1.5): `U_1(z) = π|Im z|` (`multU_one`), and the potential of one Poisson
  kernel, `U_{P_s(·−ξ)}(z) = log|Re z − ξ + i(|Im z| + s)| − log|ξ + is| + Re z · c(s, ξ)`
  (`multU_poissonKer`), where `c(s, ξ) = ∫ (1 − χ_{[−1,1]}(t)) P_s(t − ξ) dt/t` (`poissonConv`).
* **The density `m`** (§1.6).  Every point `λ` with `|η| < A` is *lifted* to height
  `h_λ = |η| + R` (Poisson smoothing of `w_A` by `P_R`, a deliberate replacement of the paper's
  box average `w_{A,R}`, see the blueprint §3, D1); points with `|η| ≥ A` keep `h_λ = |η|`
  (`liftHeight`).  `m = (τ − ε)/π − Σ_λ P_{h_λ}(· − ξ)` (`suffWeight`).
* **`Φ` and the corrected `F_A`** (§1.7–§1.9).  `suffPhi Λ c z = Σ_λ (log|Re z − ξ + i(|Im z| +
  |η|)| −
  log|λ| + Re z · c_λ)` is the paper's `Φ = log|F_A/B^±|` (for `F_A` with real convergence factors
  `c_λ`), regularised on `ℝ`.  With the corrected convergence factors `c_λ = c(h_λ, ξ)`
  (`suffConv`; NOTEBOOK N-04), `Ψ = Φ + U_m − (τ − ε)|Im z|` (`suffPsi`) is
  `Σ_λ (T_λ(z) − T_λ(0))` with `T_λ ≤ 0` (`hasSum_suffPsi`, `liftTerm_nonpos`), so `Ψ` is bounded
  above (`suffPsi_le`) and bounded below at the points of `Λ` up to `log min(1, 2|Im λ|)`
  (`suffPsi_ge`).  The paper's two-sided `|Ψ| ≲ 1` is false in general (blueprint §3, E2).
* **Documentation of N-04** (§1.10): for the paper's factors `Re(1/λ)` the one-point difference is
  `Re z · PV ∫_{−1}^{1} P_s(t − ξ) dt/t`, which is `> 0` for `ξ > 0`
  (`paperTerm_sub_multU_poissonKer`, `integral_poissonKer_sub_pos`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Definitions -/

/-- The lifted height `h_λ = |Im λ| + R` if `|Im λ| < A`, and `h_λ = |Im λ|` otherwise. -/
def liftHeight (A R : ℝ) (w : ℂ) : ℝ :=
  |w.im| + if |w.im| < A then R else 0

/-- The density `m(t) = (τ − ε)/π − Σ_{λ ∈ Λ} P_{h_λ}(t − Re λ)` (the paper's
`m_R = τ − ε − πw_{A,R} − πδ_{A,R}`, normalised as in NOTEBOOK N-02, with the box average replaced
by the lift `h_λ`). -/
def suffWeight (τ ε A R : ℝ) (Λ : Set ℂ) (t : ℝ) : ℝ :=
  (τ - ε) / Real.pi - ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t

/-- The corrected convergence factors `c_λ = c(h_λ, Re λ)`. -/
def suffConv (A R : ℝ) (w : ℂ) : ℝ :=
  poissonConv (liftHeight A R w) w.re

/-- The regularised `Φ`:
`Φ_c(z) = Σ_{λ ∈ Λ} (log|Re z − Re λ + i(|Im z| + |Im λ|)| − log|λ| + Re z · c_λ)`.
For `z ∈ ℂ^± ∖ Λ` it is `log|P_{Λ,c}(z)/B^±(z)|` (paper, p. 407), `P_{Λ,c}` the canonical product
with real convergence factors `c`. -/
def suffPhi (Λ : Set ℂ) (c : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑' w : Λ, (Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) + ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ -
    Real.log ‖(w : ℂ)‖ + z.re * c w)

/-- The points of `Λ ∖ {λ₀}` in the open half-plane of `λ₀`: the zeros of `B^±_{Λ∖{λ₀}}`. -/
def sameSide (Λ : Set ℂ) (w₀ : ℂ) : Set ℂ :=
  (Λ ∩ {v : ℂ | 0 < v.im * w₀.im}) \ {w₀}

/-- `Ψ = Φ + U_m − (τ − ε)|Im z|`, with the corrected factors and the density `m = suffWeight`
(the paper's `Φ + U_{m_R} − (τ − ε)|Im z|`, p. 408). -/
def suffPsi (τ ε A R : ℝ) (Λ : Set ℂ) (z : ℂ) : ℝ :=
  suffPhi Λ (suffConv A R) z + multU (suffWeight τ ε A R Λ) 0 z - (τ - ε) * |z.im|

/-- The one-point term `T_λ(z) = log|Re z − ξ + i(|Im z| + |η|)| − log|Re z − ξ + i(|Im z| + h_λ)|`;
`Ψ(z) = Σ_λ (T_λ(z) − T_λ(0))`. -/
def liftTerm (A R : ℝ) (w z : ℂ) : ℝ :=
  Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ -
    Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + liftHeight A R w : ℝ) : ℂ) * I‖

/-! ## Potentials -/

/-- **The potential of one Poisson kernel**:
`U_{P_s(·−ξ)}(z) = log|Re z − ξ + i(|Im z| + s)| − log|ξ + is| + Re z · c(s, ξ)`. -/
theorem multU_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    multU (poissonKer s ξ) 0 z =
      Real.log ‖((z.re - ξ : ℝ) : ℂ) + ((|z.im| + s : ℝ) : ℂ) * I‖ -
        Real.log ‖(ξ : ℂ) + (s : ℂ) * I‖ + z.re * poissonConv s ξ := by
  rw [multU, add_zero]
  exact integral_multU_poissonKer hs ξ z

/-- Linearity of `m ↦ U_m` in a constant factor. -/
theorem multU_const_mul (c : ℝ) (m : ℝ → ℝ) (z : ℂ) :
    multU (fun t ↦ c * m t) 0 z = c * multU m 0 z := by
  simp only [multU, add_zero]
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

theorem poissonConv_zero {S : ℝ} (hS : 0 < S) : poissonConv S 0 = 0 := by
  rw [poissonConv_eq hS]
  have : ∀ t : ℝ, poissonKer S 0 t - poissonKer S 0 (-t) = 0 := fun t ↦ by
    simp [poissonKer]
  simp [this]

/-- **`U_1(z) = π|Im z|`** (p. 408; NOTEBOOK N-02). -/
theorem multU_one (z : ℂ) : multU (fun _ ↦ 1) 0 z = Real.pi * |z.im| := by
  have hw : IsMultWeight (fun _ : ℝ ↦ (1 : ℝ)) 1 1 :=
    ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hk := integrable_multUIntegrand hw z
  set φ : ℝ → ℝ → ℝ := fun S t ↦ Real.pi * S * poissonKer S 0 t with hφ
  have hφ1 : ∀ S, 0 < S → ∀ t, 0 ≤ φ S t ∧ φ S t ≤ 1 := by
    intro S hS t
    have := Real.pi_pos
    have hd : 0 < t ^ 2 + S ^ 2 := by positivity
    have e : φ S t = S ^ 2 / (t ^ 2 + S ^ 2) := by
      simp only [hφ, poissonKer, sub_zero]
      field_simp
    rw [e]
    exact ⟨by positivity, (div_le_one hd).mpr (by nlinarith [sq_nonneg t])⟩
  have hcongr : ∀ S, multUIntegrand (φ S) z = fun t ↦ multUIntegrand (fun _ ↦ 1) z t * φ S t := by
    intro S
    funext t
    simp only [multUIntegrand, mul_one]
  have hlim1 : Tendsto (fun S ↦ multU (φ S) 0 z) atTop (𝓝 (multU (fun _ ↦ 1) 0 z)) := by
    simp only [multU_eq, add_zero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖multUIntegrand (fun _ ↦ 1) z t‖) ?_ ?_ hk.norm ?_
    · refine Eventually.of_forall fun S ↦ ?_
      rw [hcongr S]
      refine hk.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
      simp only [hφ, poissonKer]
      fun_prop
    · filter_upwards [eventually_gt_atTop 0] with S hS
      refine ae_of_all _ fun t ↦ ?_
      rw [hcongr S, norm_mul, Real.norm_of_nonneg (hφ1 S hS t).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hφ1 S hS t).2
    · refine ae_of_all _ fun t ↦ ?_
      simp_rw [hcongr]
      have h1 : Tendsto (fun S ↦ φ S t) atTop (𝓝 1) := by
        refine (tendsto_div_sq_ratio tendsto_inv_atTop_zero (eventually_ne_atTop 0)
          0 0 0 t).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with S hS
        have := Real.pi_pos
        simp only [hφ, poissonKer, sub_zero]
        field_simp
        ring
      have := h1.const_mul (multUIntegrand (fun _ ↦ 1) z t)
      rw [mul_one] at this
      exact this
  have hlim2 : Tendsto (fun S ↦ multU (φ S) 0 z) atTop (𝓝 (Real.pi * |z.im|)) := by
    have h := (tendsto_mul_log_sub_log z.re (abs_nonneg z.im)).const_mul (Real.pi / 2)
    rw [show Real.pi / 2 * (2 * |z.im|) = Real.pi * |z.im| by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    rw [hφ, multU_const_mul (Real.pi * S) (poissonKer S 0), multU_poissonKer hS,
      poissonConv_zero hS, log_norm_add_mul_I, log_norm_add_mul_I]
    simp only [sub_zero, mul_zero, add_zero]
    ring_nf
  exact tendsto_nhds_unique hlim1 hlim2

/-- `0 ≤ h_λ` and `|Im λ| ≤ h_λ ≤ |Im λ| + R`. -/
theorem abs_im_le_liftHeight (A : ℝ) {R : ℝ} (hR : 0 ≤ R) (w : ℂ) :
    |w.im| ≤ liftHeight A R w ∧ liftHeight A R w ≤ |w.im| + R := by
  unfold liftHeight
  split_ifs <;> constructor <;> linarith

theorem liftHeight_pos {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (w : ℂ) : 0 < liftHeight A R w := by
  unfold liftHeight
  split_ifs with h
  · positivity
  · push Not at h
    linarith

/-- `m ≤ (τ − ε)/π`. -/
theorem suffWeight_le (τ ε A : ℝ) {R : ℝ} (hR : 0 ≤ R) (Λ : Set ℂ) (t : ℝ) :
    suffWeight τ ε A R Λ t ≤ (τ - ε) / Real.pi := by
  unfold suffWeight
  have : 0 ≤ ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t :=
    tsum_nonneg fun w ↦ poissonKer_nonneg ((abs_nonneg _).trans
      (abs_im_le_liftHeight A hR (w : ℂ)).1) _ _
  linarith

/-! ### Uniform sums over separated two-sided Carleson sequences -/

/-- Real summability and a bound on the sum from a bound on the `ℝ≥0∞`-sum. -/
theorem summable_and_tsum_le_of_ofReal {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {B : ℝ}
    (hB : 0 ≤ B) (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal B) :
    Summable f ∧ ∑' i, f i ≤ B := by
  have hfin : ∑' i, ENNReal.ofReal (f i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable f :=
    (ENNReal.summable_toReal hfin).congr fun i ↦ ENNReal.toReal_ofReal (hf i)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact h

/-- The Poisson sums of `Σ_λ (1 + |Im λ|) δ_λ` are bounded uniformly at every height `T ≥ 1`
(M03 `isCarlesonLarge_diracSum`, `IsCarlesonLarge.lintegral_poisson_le`). -/
theorem exists_tsum_poisson_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∑' w : Λ, ENNReal.ofReal ((1 + |(w : ℂ).im|) * (T / (‖(w : ℂ) - x‖ ^ 2 + T ^ 2))) ≤
        ENNReal.ofReal K := by
  obtain ⟨K, hK⟩ := isCarlesonLarge_diracSum hsep hC
  have hν := hK Λ subset_rfl (fun w ↦ ENNReal.ofReal (1 + |w.im|)) fun w _ ↦ le_rfl
  refine ⟨3 * K, by positivity, fun x T hT ↦ ?_⟩
  have h := hν.lintegral_poisson_le x hT
  rw [lintegral_diracSum] at h
  have : 0 < T := by linarith
  calc ∑' w : Λ, ENNReal.ofReal ((1 + |(w : ℂ).im|) * (T / (‖(w : ℂ) - x‖ ^ 2 + T ^ 2)))
      = ∑' w : Λ, ENNReal.ofReal (1 + |(w : ℂ).im|) *
          ENNReal.ofReal (T / (‖(w : ℂ) - x‖ ^ 2 + T ^ 2)) :=
        tsum_congr fun w ↦ ENNReal.ofReal_mul (by positivity)
    _ ≤ 3 * K := h
    _ = ENNReal.ofReal (3 * K) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
        norm_num

theorem norm_sub_ofReal_sq_eq_re (w : ℂ) (t : ℝ) : ‖w - t‖ ^ 2 = (t - w.re) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

/-- `P_{h_λ}(t − ξ) ≤ C (1 + |η|)/(|λ − t|² + 1)`. -/
theorem poissonKer_liftHeight_le {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (w : ℂ) (t : ℝ) :
    poissonKer (liftHeight A R w) w.re t ≤
      (1 + 1 / A ^ 2 + (A + R) * (1 + (A ^ 2 + 1) / R ^ 2)) *
        ((1 + |w.im|) * (1 / (‖w - t‖ ^ 2 + 1 ^ 2))) := by
  unfold poissonKer liftHeight
  rw [norm_sub_ofReal_sq_eq_re]
  have hη2 : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  rw [hη2]
  set u := (t - w.re) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hpi := Real.pi_gt_three
  have hc1 : 0 ≤ 1 / A ^ 2 := by positivity
  have hc2 : 0 ≤ (A + R) * (1 + (A ^ 2 + 1) / R ^ 2) := by positivity
  set η := |w.im|
  have hη0 : 0 ≤ η := abs_nonneg _
  have hD : 0 < u + η ^ 2 + 1 ^ 2 := by positivity
  split_ifs with hlow
  · -- low point: height `η + R`
    have h1 : (η + R) / (Real.pi * (u + (η + R) ^ 2)) ≤ (A + R) / (u + R ^ 2) := by
      refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
      nlinarith [sq_nonneg η, mul_nonneg hη0 hR.le]
    have h2 : (A + R) / (u + R ^ 2)
        ≤ (A + R) * (1 + (A ^ 2 + 1) / R ^ 2) / (u + η ^ 2 + 1 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hD, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e : (1 + (A ^ 2 + 1) / R ^ 2) * (u + R ^ 2) =
          u + R ^ 2 + (A ^ 2 + 1) * u / R ^ 2 + (A ^ 2 + 1) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ (A ^ 2 + 1) * u / R ^ 2 := by positivity
      nlinarith [sq_nonneg η, abs_nonneg w.im]
    calc (η + R) / (Real.pi * (u + (η + R) ^ 2))
        ≤ (A + R) * (1 + (A ^ 2 + 1) / R ^ 2) / (u + η ^ 2 + 1 ^ 2) := h1.trans h2
      _ ≤ (1 + 1 / A ^ 2 + (A + R) * (1 + (A ^ 2 + 1) / R ^ 2)) * (1 + η) /
            (u + η ^ 2 + 1 ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) hD.le
      _ = _ := by ring
  · -- high point: height `η ≥ A`
    push Not at hlow
    rw [add_zero]
    have hηA : A ≤ η := hlow
    have hη0' : 0 < η := hA.trans_le hηA
    have h1 : η / (Real.pi * (u + η ^ 2)) ≤ (1 + 1 / A ^ 2) * η / (u + η ^ 2 + 1 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hD]
      have hA2 : A ^ 2 ≤ η ^ 2 := by nlinarith
      have key : u + η ^ 2 + 1 ^ 2 ≤ (1 + 1 / A ^ 2) * (u + η ^ 2) := by
        have e : (1 + 1 / A ^ 2) * (u + η ^ 2) = u + η ^ 2 + (u + η ^ 2) / A ^ 2 := by
          field_simp
        rw [e]
        have : 1 ≤ (u + η ^ 2) / A ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      calc η * (u + η ^ 2 + 1 ^ 2) ≤ η * ((1 + 1 / A ^ 2) * (u + η ^ 2)) :=
            mul_le_mul_of_nonneg_left key hη0
        _ ≤ (1 + 1 / A ^ 2) * η * (Real.pi * (u + η ^ 2)) := by
            have : 0 ≤ (1 + 1 / A ^ 2) * η * (u + η ^ 2) := by positivity
            nlinarith
    calc η / (Real.pi * (u + η ^ 2)) ≤ (1 + 1 / A ^ 2) * η / (u + η ^ 2 + 1 ^ 2) := h1
      _ ≤ (1 + 1 / A ^ 2 + (A + R) * (1 + (A ^ 2 + 1) / R ^ 2)) * (1 + η) /
            (u + η ^ 2 + 1 ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hη0 (by positivity))
            hD.le
      _ = _ := by ring

/-- `Σ_λ P_{h_λ}(t − ξ)` is bounded on `ℝ` for separated two-sided Carleson `Λ`: points with
`|η| < A` are counted in unit boxes (separation), the others are controlled by the Carleson
condition (M03 `IsCarlesonLarge.lintegral_abs_im_ge_le`). -/
theorem exists_tsum_poissonKer_liftHeight_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ∃ B : ℝ, ∀ t : ℝ, Summable (fun w : Λ ↦ poissonKer (liftHeight A R w) (w : ℂ).re t) ∧
      ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t ≤ B := by
  obtain ⟨K, hK0, hK⟩ := exists_tsum_poisson_le hsep hC
  set C := 1 + 1 / A ^ 2 + (A + R) * (1 + (A ^ 2 + 1) / R ^ 2)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C * K, fun t ↦ ?_⟩
  have h : ∑' w : Λ, ENNReal.ofReal (poissonKer (liftHeight A R w) (w : ℂ).re t) ≤
      ENNReal.ofReal (C * K) := by
    calc ∑' w : Λ, ENNReal.ofReal (poissonKer (liftHeight A R w) (w : ℂ).re t)
        ≤ ∑' w : Λ, ENNReal.ofReal C *
            ENNReal.ofReal ((1 + |(w : ℂ).im|) * (1 / (‖(w : ℂ) - t‖ ^ 2 + 1 ^ 2))) :=
          tsum_le_tsum fun w ↦ by
            rw [← ENNReal.ofReal_mul hC0]
            exact ENNReal.ofReal_le_ofReal (poissonKer_liftHeight_le hA hR w t)
      _ = ENNReal.ofReal C *
            ∑' w : Λ, ENNReal.ofReal ((1 + |(w : ℂ).im|) * (1 / (‖(w : ℂ) - t‖ ^ 2 + 1 ^ 2))) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal K := by
          gcongr
          exact hK t 1 le_rfl
      _ = ENNReal.ofReal (C * K) := (ENNReal.ofReal_mul hC0).symm
  exact summable_and_tsum_le_of_ofReal
    (fun w : Λ ↦ poissonKer_nonneg (liftHeight_pos hA hR (w : ℂ)).le _ _) (by positivity) h

/-- **Superposition**: `(τ − ε)|Im z| − U_m(z) = Σ_λ U_{P_{h_λ}(·−ξ)}(z)` (from `multU_one`,
linearity, and `integral_tsum`). -/
theorem hasSum_multU_poissonKer {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) (z : ℂ) :
    HasSum (fun w : Λ ↦ multU (poissonKer (liftHeight A R w) (w : ℂ).re) 0 z)
      ((τ - ε) * |z.im| - multU (suffWeight τ ε A R Λ) 0 z) := by
  have : Countable Λ := hsep.countable.to_subtype
  obtain ⟨B, hB⟩ := exists_tsum_poissonKer_liftHeight_le hsep hC hA hR
  have hw : IsMultWeight (fun _ : ℝ ↦ (1 : ℝ)) 1 1 :=
    ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hk := integrable_multUIntegrand hw z
  set k := multUIntegrand (fun _ ↦ (1 : ℝ)) z with hk_def
  set q : Λ → ℝ → ℝ := fun w t ↦ poissonKer (liftHeight A R w) (w : ℂ).re t with hq
  set Q : ℝ → ℝ := fun t ↦ ∑' w : Λ, q w t with hQ
  have hpos : ∀ w : Λ, 0 < liftHeight A R w := fun w ↦ liftHeight_pos hA hR w
  have hqnn : ∀ w t, 0 ≤ q w t := fun w t ↦ poissonKer_nonneg (hpos w).le _ _
  have hqmeas : ∀ w, Measurable (q w) := fun w ↦ (continuous_poissonKer (hpos w) _).measurable
  have hQmeas : Measurable Q := Measurable.tsum hqmeas
  have hQnn : ∀ t, 0 ≤ Q t := fun t ↦ tsum_nonneg (hqnn · t)
  have hmU : ∀ w : Λ, multU (q w) 0 z = ∫ t, k t * q w t := fun w ↦ by
    rw [multU_eq, add_zero]
    congr 1
    funext t
    simp only [multUIntegrand, hk_def, mul_one]
  have hkQ : Integrable fun t ↦ k t * Q t := by
    refine (hk.norm.mul_const B).mono' (hk.aestronglyMeasurable.mul hQmeas.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hQnn t)]
    exact mul_le_mul_of_nonneg_left (hB t).2 (norm_nonneg _)
  have hsum : HasSum (fun w : Λ ↦ ∫ t, k t * q w t) (∫ t, k t * Q t) := by
    refine hasSum_integral_of_dominated_convergence (fun w t ↦ ‖k t‖ * q w t)
      (fun w ↦ hk.aestronglyMeasurable.mul (hqmeas w).aestronglyMeasurable)
      (fun w ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ (hB t).1.mul_left _) ?_
      (ae_of_all _ fun t ↦ (hB t).1.hasSum.mul_left (k t))
    · rw [norm_mul, Real.norm_of_nonneg (hqnn w t)]
    · simp_rw [tsum_mul_left]
      refine hkQ.norm.congr (ae_of_all _ fun t ↦ ?_)
      simp only [hQ]
      rw [norm_mul, Real.norm_of_nonneg (hQnn t)]
  have hU : multU (suffWeight τ ε A R Λ) 0 z = (τ - ε) * |z.im| - ∫ t, k t * Q t := by
    rw [multU_eq, add_zero]
    have e : ∀ t, multUIntegrand (suffWeight τ ε A R Λ) z t =
        (τ - ε) / Real.pi * k t - k t * Q t := by
      intro t
      simp only [multUIntegrand, suffWeight, hk_def, hQ, hq]
      ring
    simp_rw [e]
    rw [integral_sub (hk.const_mul _) hkQ, integral_const_mul]
    have h1 : ∫ t, k t = Real.pi * |z.im| := by
      rw [← multU_one z, multU_eq, add_zero]
    rw [h1]
    field_simp
  rw [hU, sub_sub_cancel]
  convert hsum using 1
  funext w
  exact hmU w

/-! ## `Φ`, the corrected `F_A`, and `Ψ` -/

theorem eventually_cofinite_le_norm {Λ : Set ℂ} {r : ℝ} (hfin : (Λ ∩ ball (0 : ℂ) r).Finite) :
    ∀ᶠ w : Λ in cofinite, r ≤ ‖(w : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro w hw
  simp only [mem_ofPred_eq, not_le] at hw
  exact ⟨w.property, by rw [mem_ball, dist_zero_right]; exact hw⟩

/-- `|c(h_λ, ξ) − Re(1/λ)| ≤ (11(|η| + R) + R(2|η| + R))/|λ|³` for `|λ| ≥ 2` (Lemma 1.11). -/
theorem abs_suffConv_sub_re_inv_le (A : ℝ) {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : w.im ≠ 0)
    (h2 : 2 ≤ ‖w‖) :
    |suffConv A R w - (w⁻¹).re| ≤ (11 * (|w.im| + R) + R * (2 * |w.im| + R)) / ‖w‖ ^ 3 := by
  obtain ⟨hh1, hh2⟩ := abs_im_le_liftHeight A hR w
  have hη : 0 < |w.im| := abs_pos.mpr hw
  set h := liftHeight A R w
  have hh0 : 0 < h := hη.trans_le hh1
  set N := ‖w‖ with hN
  have hN0 : 0 < N := by linarith
  have hN2 : N ^ 2 = w.re ^ 2 + |w.im| ^ 2 := by rw [hN, norm_sq_eq_re_im, sq_abs]
  have hρ2 : N ^ 2 ≤ w.re ^ 2 + h ^ 2 := by
    rw [hN2]; nlinarith [abs_nonneg w.im]
  have h4 : 4 ≤ w.re ^ 2 + h ^ 2 := by nlinarith
  have hinv : (w⁻¹).re = w.re / N ^ 2 := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have h1 := abs_poissonConv_sub_le hh0 h4
  have hsq : N ≤ Real.sqrt (w.re ^ 2 + h ^ 2) := Real.le_sqrt_of_sq_le hρ2
  have step1 : 11 * h / Real.sqrt (w.re ^ 2 + h ^ 2) ^ 3 ≤ 11 * (|w.im| + R) / N ^ 3 :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) (pow_le_pow_left₀ hN0.le hsq 3)
  have hξN : |w.re| ≤ N := by rw [hN]; exact Complex.abs_re_le_norm w
  have hhη : h ^ 2 - |w.im| ^ 2 ≤ R * (2 * |w.im| + R) := by nlinarith
  have hhη0 : 0 ≤ h ^ 2 - |w.im| ^ 2 := by nlinarith
  have step2 : |w.re / (w.re ^ 2 + h ^ 2) - w.re / N ^ 2| ≤ R * (2 * |w.im| + R) / N ^ 3 := by
    have : 0 < w.re ^ 2 + h ^ 2 := by linarith
    have e : w.re / (w.re ^ 2 + h ^ 2) - w.re / N ^ 2 =
        -(w.re * (h ^ 2 - |w.im| ^ 2)) / ((w.re ^ 2 + h ^ 2) * N ^ 2) := by
      rw [hN2]
      have : 0 < w.re ^ 2 + |w.im| ^ 2 := by positivity
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_nonneg hhη0,
      abs_of_pos (by positivity : (0 : ℝ) < (w.re ^ 2 + h ^ 2) * N ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc |w.re| * (h ^ 2 - |w.im| ^ 2) * N ^ 3 ≤ N * (R * (2 * |w.im| + R)) * N ^ 3 := by
          gcongr
      _ = R * (2 * |w.im| + R) * (N ^ 2 * N ^ 2) := by ring
      _ ≤ R * (2 * |w.im| + R) * ((w.re ^ 2 + h ^ 2) * N ^ 2) := by gcongr
  unfold suffConv
  rw [hinv]
  calc |poissonConv h w.re - w.re / N ^ 2|
      ≤ |poissonConv h w.re - w.re / (w.re ^ 2 + h ^ 2)| +
          |w.re / (w.re ^ 2 + h ^ 2) - w.re / N ^ 2| := abs_sub_le _ _ _
    _ ≤ 11 * (|w.im| + R) / N ^ 3 + R * (2 * |w.im| + R) / N ^ 3 :=
        add_le_add (h1.trans step1) step2
    _ = _ := by ring

/-- The corrected convergence factors define a genus-one product
(`Σ |λ|⁻² < ∞` by M06, and `|c(h_λ, ξ) − 1/λ| ≲ (|η| + R + 1)/|λ|³ + |η|/|λ|²` by
`abs_poissonConv_sub_le`). -/
theorem isGenusOneData_suffConv {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (A : ℝ) {R : ℝ} (hR : 0 < R) :
    IsGenusOneData Λ (fun w ↦ (suffConv A R w : ℂ)) := by
  -- no hypothesis on `A` is needed: `c(h_λ, ξ)` is defined for every `A`
  have h0 : (0 : ℂ) ∉ Λ := fun h0 ↦ hreal 0 h0 rfl
  refine (isGenusOneData_re_inv_of_carleson hsep hC h0).of_summable_sub ?_
  set C₀ := 11 + 13 * R + R ^ 2 with hC₀
  refine ((summable_one_add_abs_im_div hsep hC).mul_left C₀).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_le_norm (hsep.finite_inter_ball 0 2)] with w hw2
  rw [norm_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_suffConv_sub_re_inv_le A hR.le (hreal w w.property) hw2).trans ?_
  set N := ‖(w : ℂ)‖
  set η := |(w : ℂ).im|
  have hη : 0 ≤ η := abs_nonneg _
  have : 0 < N := by linarith
  have hnum : 11 * (η + R) + R * (2 * η + R) ≤ C₀ * (1 + η) := by
    simp only [hC₀]; nlinarith [mul_nonneg hR.le hη, mul_nonneg (mul_nonneg hR.le hR.le) hη]
  have hden : N ^ 2 + 1 ≤ N ^ 3 := by nlinarith
  calc (11 * (η + R) + R * (2 * η + R)) / N ^ 3 ≤ C₀ * (1 + η) / (N ^ 2 + 1) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = C₀ * ((1 + η) / (N ^ 2 + 1)) := by ring

/-- The term of `Φ_c`: `φ_λ(z) = (log|1 − z/λ| + Re(z c_λ)) + D_λ(z)` with the defect
`D_λ(z) = log|Re z − ξ + i(|Im z| + |η|)| − log|z − λ|`. -/
theorem phiTerm_eq {w z : ℂ} (hw0 : w ≠ 0) (hwz : z ≠ w) (c : ℝ) :
    Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ - Real.log ‖w‖ +
        z.re * c =
      (Real.log ‖1 - z / w‖ + (z * (c : ℂ)).re) +
        (Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ -
          Real.log ‖z - w‖) := by
  have h1 : (1 : ℂ) - z / w = -((z - w) / w) := by field_simp; ring
  rw [h1, norm_neg, norm_div, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwz))
    (norm_ne_zero_iff.mpr hw0), Complex.re_mul_ofReal]
  ring

/-- The defect `D_λ(z) = ½ log(a/b)` with `a = (x − ξ)² + (|y| + |η|)²`, `b = |z − λ|²`. -/
theorem phiDefect_eq (w z : ℂ) :
    Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ - Real.log ‖z - w‖ =
      (Real.log ((z.re - w.re) ^ 2 + (|z.im| + |w.im|) ^ 2) -
        Real.log ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2)) / 2 := by
  rw [log_norm_add_mul_I]
  have : Real.log ‖z - w‖ = Real.log ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / 2 := by
    rw [← norm_sub_sq_eq, Real.log_pow]
    push_cast
    ring
  rw [this]
  ring

theorem phiDefect_nonneg (w z : ℂ) :
    0 ≤ Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ -
      Real.log ‖z - w‖ ∨ z = w := by
  by_cases hzw : z = w
  · exact Or.inr hzw
  left
  rw [phiDefect_eq]
  have hb : 0 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [← norm_sub_sq_eq]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)) 2
  have hab : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 ≤ (z.re - w.re) ^ 2 + (|z.im| + |w.im|) ^ 2 := by
    have : (z.im - w.im) ^ 2 ≤ (|z.im| + |w.im|) ^ 2 := by
      rw [← sq_abs (z.im - w.im)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 2
    linarith
  have := Real.log_le_log hb hab
  linarith

theorem phiDefect_le {w z : ℂ} (hzw : z ≠ w) :
    Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ - Real.log ‖z - w‖ ≤
      2 * |z.im| * |w.im| / ‖z - w‖ ^ 2 := by
  rw [phiDefect_eq]
  have hn : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := norm_sub_sq_eq z w
  have hb : 0 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [← hn]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)) 2
  rw [hn]
  set b := (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2
  set a := (z.re - w.re) ^ 2 + (|z.im| + |w.im|) ^ 2
  have ha : 0 < a := by
    have : 0 ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := le_of_lt hb
    have : (z.im - w.im) ^ 2 ≤ (|z.im| + |w.im|) ^ 2 := by
      rw [← sq_abs (z.im - w.im)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 2
    simp only [a, b] at *
    linarith
  have hab : a - b ≤ 4 * |z.im| * |w.im| := by
    simp only [a, b]
    have h1 : (z.im - w.im) ^ 2 = |z.im| ^ 2 + |w.im| ^ 2 - 2 * (z.im * w.im) := by
      rw [sq_abs, sq_abs]; ring
    have h2 : z.im * w.im ≤ |z.im| * |w.im| := by
      rw [← abs_mul]; exact le_abs_self _
    nlinarith
  have hlog : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha.ne' hb.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have e : a / b - 1 = (a - b) / b := by field_simp
    linarith
  calc (Real.log a - Real.log b) / 2 ≤ (a - b) / b / 2 := by linarith
    _ ≤ 4 * |z.im| * |w.im| / b / 2 := by gcongr
    _ = 2 * |z.im| * |w.im| / b := by ring

/-- The series defining `Φ_c` converges absolutely for genus-one data with real factors. -/
theorem summable_suffPhi {Λ : Set ℂ} {c : ℂ → ℝ} (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ)))
    (z : ℂ) :
    Summable fun w : Λ ↦ Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) +
        ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ - Real.log ‖(w : ℂ)‖ + z.re * c w := by
  -- no hypothesis `w.im ≠ 0` is needed: the defect `D_λ` is controlled by `|η|/|λ|²` in any case
  set c' : ℂ → ℂ := fun w ↦ (c w : ℂ)
  refine ((h.summable_genusOneBound ‖z‖).add
    (h.summable_sub_inv.mul_left (8 * |z.im|))).of_norm_bounded_eventually ?_
  filter_upwards [h.eventually_norm_log_le ‖z‖,
    eventually_cofinite_le_norm (h.finite_inter_ball (2 * ‖z‖ + 1))] with w hlog hw
  have hw0 : (w : ℂ) ≠ 0 := h.ne_zero w.property
  have hzw : z ≠ (w : ℂ) := by
    intro e
    rw [← e] at hw
    linarith [norm_nonneg z]
  rw [phiTerm_eq hw0 hzw, Real.norm_eq_abs]
  have hA : |Real.log ‖1 - z / w‖ + (z * (c w : ℂ)).re| ≤ genusOneBound Λ c' ‖z‖ w := by
    have hre : Real.log ‖1 - z / w‖ + (z * (c w : ℂ)).re =
        (Complex.log (1 - z / w) + z * c' w).re := by
      simp only [c', Complex.add_re, Complex.log_re]
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans (hlog z (by simp))
  have hD0 : 0 ≤ Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) + ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ -
      Real.log ‖z - w‖ := (phiDefect_nonneg (w : ℂ) z).resolve_right hzw
  have hD := phiDefect_le hzw
  have hnorm : ‖(w : ℂ)‖ / 2 ≤ ‖z - w‖ := by
    have := norm_sub_norm_le (w : ℂ) z
    rw [norm_sub_rev] at this
    linarith
  have : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  have him : |(w : ℂ).im| / ‖(w : ℂ)‖ ^ 2 ≤ ‖c' w - (w : ℂ)⁻¹‖ := by
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp only [c', Complex.sub_im, Complex.ofReal_im, Complex.inv_im, Complex.normSq_eq_norm_sq,
      zero_sub, neg_div, neg_neg]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖(w : ℂ)‖ ^ 2)]
  have hD' : 2 * |z.im| * |(w : ℂ).im| / ‖z - w‖ ^ 2 ≤ 8 * |z.im| * ‖c' w - (w : ℂ)⁻¹‖ := by
    calc 2 * |z.im| * |(w : ℂ).im| / ‖z - w‖ ^ 2
        ≤ 2 * |z.im| * |(w : ℂ).im| / (‖(w : ℂ)‖ / 2) ^ 2 := by
          gcongr
      _ = 8 * |z.im| * (|(w : ℂ).im| / ‖(w : ℂ)‖ ^ 2) := by field_simp; ring
      _ ≤ 8 * |z.im| * ‖c' w - (w : ℂ)⁻¹‖ := by gcongr
  calc |(Real.log ‖1 - z / w‖ + (z * (c w : ℂ)).re) +
        (Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) + ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ -
          Real.log ‖z - w‖)|
      ≤ |Real.log ‖1 - z / w‖ + (z * (c w : ℂ)).re| +
          |Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) + ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ -
            Real.log ‖z - w‖| := abs_add_le _ _
    _ ≤ genusOneBound Λ c' ‖z‖ w + 8 * |z.im| * ‖c' w - (w : ℂ)⁻¹‖ := by
        rw [abs_of_nonneg hD0]
        exact add_le_add hA (hD.trans hD')
    _ = _ := by simp only [c', mul_assoc]

/-- `log|P_{Λ,c}(z)| ≤ Φ_c(z)` off `Λ`: termwise, `|z − λ| ≤ |Re z − ξ + i(|Im z| + |η|)|`.
(In `ℂ^±` the difference is `log|B^±(z)| ≤ 0`, the paper's `Φ = log|F_A/B^±|`.) -/
theorem log_norm_canonicalProd_le_suffPhi {Λ : Set ℂ} {c : ℂ → ℝ}
    (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ))) {z : ℂ} (hz : z ∉ Λ) :
    Real.log ‖canonicalProd Λ (fun w ↦ (c w : ℂ)) z‖ ≤ suffPhi Λ c z := by
  refine hasSum_le (fun w ↦ ?_) (hasSum_log_norm_canonicalProd h hz)
    (summable_suffPhi h z).hasSum
  have hw0 : (w : ℂ) ≠ 0 := h.ne_zero w.property
  have hzw : z ≠ (w : ℂ) := fun e ↦ hz (e ▸ w.property)
  rw [phiTerm_eq hw0 hzw]
  have := (phiDefect_nonneg (w : ℂ) z).resolve_right hzw
  linarith

theorem log_norm_eq_re_im (w : ℂ) : Real.log ‖w‖ = Real.log (w.re ^ 2 + w.im ^ 2) / 2 := by
  rw [← norm_sq_eq_re_im, Real.log_pow]
  push_cast
  ring

/-- The defect for a point on the same side: `D_λ(λ₀) = −log ρ(λ₀, λ)`. -/
theorem phiDefect_sameSide {w₀ x : ℂ} (hx : x ≠ w₀) (hs : 0 < x.im * w₀.im) :
    Real.log ‖((w₀.re - x.re : ℝ) : ℂ) + ((|w₀.im| + |x.im| : ℝ) : ℂ) * I‖ -
      Real.log ‖w₀ - x‖ = -Real.log (pseudoHyp w₀ x) := by
  have hne : w₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hne' : w₀ - conj x ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at this
    have : x.im = -w₀.im := by linarith
    rw [this] at hs
    nlinarith [sq_nonneg w₀.im]
  rw [pseudoHyp, Real.log_div (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hne'),
    log_norm_add_mul_I, log_norm_eq_re_im (w₀ - conj x), log_norm_eq_re_im (w₀ - x)]
  have habs : (|w₀.im| + |x.im|) ^ 2 = (w₀.im + x.im) ^ 2 := by
    have : |w₀.im| * |x.im| = w₀.im * x.im := by
      rw [← abs_mul, abs_of_pos (by linarith)]
    nlinarith [sq_abs w₀.im, sq_abs x.im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, sub_neg_eq_add]
  rw [habs]
  ring

/-- The defect for a point on the opposite side vanishes. -/
theorem phiDefect_opposite {w₀ x : ℂ} (hs : x.im * w₀.im ≤ 0) :
    Real.log ‖((w₀.re - x.re : ℝ) : ℂ) + ((|w₀.im| + |x.im| : ℝ) : ℂ) * I‖ -
      Real.log ‖w₀ - x‖ = 0 := by
  rw [log_norm_add_mul_I, log_norm_eq_re_im (w₀ - x)]
  have habs : (|w₀.im| + |x.im|) ^ 2 = (w₀.im - x.im) ^ 2 := by
    have : |w₀.im| * |x.im| = -(w₀.im * x.im) := by
      rw [← abs_mul, abs_of_nonpos (by linarith)]
    nlinarith [sq_abs w₀.im, sq_abs x.im]
  simp only [Complex.sub_re, Complex.sub_im]
  rw [habs]
  ring

/-- **`|P'(λ₀)|` in terms of `Φ`**: for `λ₀ ∈ Λ`,
`log|P'_{Λ,c}(λ₀)| = Φ_c(λ₀) − log(2|Im λ₀|) + Σ_{λ ≠ λ₀ on the side of λ₀} log ρ(λ₀, λ)`,
the last sum being `log|B^±_{Λ∖{λ₀}}(λ₀)|`. -/
theorem log_norm_deriv_canonicalProd {Λ : Set ℂ} {c : ℂ → ℝ}
    (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ))) (hreal : ∀ w ∈ Λ, w.im ≠ 0) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Λ) :
    Real.log ‖deriv (canonicalProd Λ (fun w ↦ (c w : ℂ))) w₀‖ =
      suffPhi Λ c w₀ - Real.log (2 * |w₀.im|) +
        ∑' w : sameSide Λ w₀, Real.log (pseudoHyp w₀ w) := by
  set c' : ℂ → ℂ := fun w ↦ (c w : ℂ) with hc'
  have hw₀ne : w₀ ≠ 0 := h.ne_zero hw₀
  have hs₀ : 0 < |w₀.im| := abs_pos.mpr (hreal w₀ hw₀)
  have hsub : IsGenusOneData (Λ \ {w₀}) c' := h.mono sdiff_subset
  have hnot : w₀ ∉ Λ \ {w₀} := fun h ↦ h.2 rfl
  have hP0 : canonicalProd (Λ \ {w₀}) c' w₀ ≠ 0 := by
    rw [Ne, canonicalProd_eq_zero_iff hsub]
    exact hnot
  -- the derivative
  have hderiv : Real.log ‖deriv (canonicalProd Λ c') w₀‖ = -Real.log ‖w₀‖ + w₀.re * c w₀ +
      Real.log ‖canonicalProd (Λ \ {w₀}) c' w₀‖ := by
    rw [(hasDerivAt_canonicalProd_of_mem h hw₀).deriv, norm_mul, norm_mul, norm_neg, norm_inv,
      Complex.norm_exp, Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hP0),
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    simp only [hc', Complex.re_mul_ofReal]
  -- the three families
  set F : ℂ → ℝ := fun w ↦ Real.log ‖((w₀.re - w.re : ℝ) : ℂ) + ((|w₀.im| + |w.im| : ℝ) : ℂ) * I‖ -
    Real.log ‖w‖ + w₀.re * c w with hF_def
  set G : ℂ → ℝ := fun w ↦ Real.log ‖1 - w₀ / w‖ + (w₀ * c' w).re with hG_def
  set H : ℂ → ℝ := fun w ↦ Real.log (pseudoHyp w₀ w) with hH_def
  have hF : HasSum (Λ.indicator F) (suffPhi Λ c w₀) :=
    hasSum_subtype_iff_indicator.mp (summable_suffPhi h w₀).hasSum
  have hG : HasSum ((Λ \ {w₀}).indicator G) (Real.log ‖canonicalProd (Λ \ {w₀}) c' w₀‖) :=
    hasSum_subtype_iff_indicator.mp (hasSum_log_norm_canonicalProd hsub hnot)
  have h1 : HasSum (fun x ↦ if x = w₀ then F w₀ else 0) (F w₀) := hasSum_ite_eq w₀ (F w₀)
  have hpt : (sameSide Λ w₀).indicator H = fun x ↦
      (Λ \ {w₀}).indicator G x - (Λ.indicator F x - if x = w₀ then F w₀ else 0) := by
    funext x
    by_cases hx0 : x = w₀
    · subst hx0
      have : x ∉ sameSide Λ x := fun h ↦ h.2 rfl
      simp [indicator_of_notMem this, indicator_of_mem hw₀]
    by_cases hxΛ : x ∈ Λ
    swap
    · have h1 : x ∉ sameSide Λ w₀ := fun h ↦ hxΛ h.1.1
      have h2 : x ∉ Λ \ {w₀} := fun h ↦ hxΛ h.1
      simp [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem hxΛ, hx0]
    have hxd : x ∈ Λ \ {w₀} := ⟨hxΛ, hx0⟩
    rw [indicator_of_mem hxd, indicator_of_mem hxΛ]
    simp only [hx0, ↓reduceIte, sub_zero]
    have hFG : F x = G x + (Real.log ‖((w₀.re - x.re : ℝ) : ℂ) + ((|w₀.im| + |x.im| : ℝ) : ℂ) * I‖ -
        Real.log ‖w₀ - x‖) := phiTerm_eq (h.ne_zero hxΛ) (Ne.symm hx0) (c x)
    rw [hFG]
    by_cases hss : 0 < x.im * w₀.im
    · have hmem : x ∈ sameSide Λ w₀ := ⟨⟨hxΛ, hss⟩, hx0⟩
      rw [indicator_of_mem hmem, phiDefect_sameSide hx0 hss]
      simp only [hH_def]
      ring
    · have hmem : x ∉ sameSide Λ w₀ := fun h ↦ hss h.1.2
      rw [indicator_of_notMem hmem, phiDefect_opposite (not_lt.mp hss)]
      ring
  have hH : HasSum ((sameSide Λ w₀).indicator H)
      (Real.log ‖canonicalProd (Λ \ {w₀}) c' w₀‖ - (suffPhi Λ c w₀ - F w₀)) := by
    rw [hpt]
    exact hG.sub (hF.sub h1)
  have hS : ∑' w : sameSide Λ w₀, H w =
      Real.log ‖canonicalProd (Λ \ {w₀}) c' w₀‖ - (suffPhi Λ c w₀ - F w₀) := by
    rw [tsum_subtype]
    exact hH.tsum_eq
  have hF0 : F w₀ = Real.log (2 * |w₀.im|) - Real.log ‖w₀‖ + w₀.re * c w₀ := by
    simp only [hF_def, sub_self, log_norm_add_mul_I]
    rw [show (0 : ℝ) ^ 2 + (|w₀.im| + |w₀.im|) ^ 2 = (2 * |w₀.im|) ^ 2 by ring, Real.log_pow]
    push_cast
    ring
  rw [hderiv, hS, hF0]
  ring

/-- `T_λ ≤ 0` (the lift only increases the height). -/
theorem liftTerm_nonpos (A : ℝ) {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : w.im ≠ 0) (z : ℂ) :
    liftTerm A R w z ≤ 0 := by
  unfold liftTerm
  rw [log_norm_add_mul_I, log_norm_add_mul_I, sub_nonpos]
  have : 0 < |z.im| + |w.im| := by positivity
  have h2 := (abs_im_le_liftHeight A hR w).1
  gcongr

/-- The per-point identity of Lemma 1.16: `φ_λ(z) − U_{P_{h_λ}(·−ξ)}(z) = T_λ(z) − T_λ(0)`. -/
theorem phiTerm_sub_multU_eq (A R : ℝ) {w : ℂ} (hh : 0 < liftHeight A R w) (z : ℂ) :
    (Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ - Real.log ‖w‖ +
        z.re * suffConv A R w) - multU (poissonKer (liftHeight A R w) w.re) 0 z =
      liftTerm A R w z - liftTerm A R w 0 := by
  rw [multU_poissonKer hh, liftTerm, liftTerm, suffConv, log_norm_eq_re_im w]
  simp only [log_norm_add_mul_I, Complex.zero_re, Complex.zero_im, abs_zero, zero_add, zero_sub,
    neg_sq, sq_abs]
  ring

/-- `|T_λ(0)| ≤ (2R + R²)(1 + |η|)/(|λ|² + 1)` for `|λ| ≥ 1`. -/
theorem abs_liftTerm_zero_le (A : ℝ) {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : w.im ≠ 0)
    (h1 : 1 ≤ ‖w‖) :
    |liftTerm A R w 0| ≤ (2 * R + R ^ 2) * ((1 + |w.im|) / (‖w‖ ^ 2 + 1)) := by
  obtain ⟨hh1, hh2⟩ := abs_im_le_liftHeight A hR w
  set h := liftHeight A R w
  have hη : 0 < |w.im| := abs_pos.mpr hw
  have e : liftTerm A R w 0 =
      (Real.log (w.re ^ 2 + |w.im| ^ 2) - Real.log (w.re ^ 2 + h ^ 2)) / 2 := by
    rw [liftTerm]
    simp only [log_norm_add_mul_I, Complex.zero_re, Complex.zero_im, abs_zero, zero_add,
      zero_sub, neg_sq]
    ring
  have hN : ‖w‖ ^ 2 = w.re ^ 2 + |w.im| ^ 2 := by rw [norm_sq_eq_re_im, sq_abs]
  have ha : 0 < w.re ^ 2 + |w.im| ^ 2 := by positivity
  have hab : w.re ^ 2 + |w.im| ^ 2 ≤ w.re ^ 2 + h ^ 2 := by nlinarith
  have hlog : Real.log (w.re ^ 2 + h ^ 2) - Real.log (w.re ^ 2 + |w.im| ^ 2) ≤
      (h ^ 2 - |w.im| ^ 2) / (w.re ^ 2 + |w.im| ^ 2) := by
    rw [← Real.log_div (ha.trans_le hab).ne' ha.ne']
    have := Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)
    have e2 : (w.re ^ 2 + h ^ 2) / (w.re ^ 2 + |w.im| ^ 2) - 1 =
        (h ^ 2 - |w.im| ^ 2) / (w.re ^ 2 + |w.im| ^ 2) := by field_simp; ring
    linarith
  have hlog0 := Real.log_le_log ha hab
  have hhη : h ^ 2 - |w.im| ^ 2 ≤ R * (2 * |w.im| + R) := by nlinarith
  rw [e, abs_div, abs_of_nonpos (by linarith), abs_two, ← hN]
  have hN1 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
  calc -(Real.log (‖w‖ ^ 2) - Real.log (w.re ^ 2 + h ^ 2)) / 2
      ≤ R * (2 * |w.im| + R) / ‖w‖ ^ 2 / 2 := by
        rw [hN] at *
        gcongr
        linarith [hlog, div_le_div_of_nonneg_right hhη ha.le]
    _ ≤ (2 * R + R ^ 2) * (1 + |w.im|) / (‖w‖ ^ 2 + 1) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : R * (2 * |w.im| + R) ≤ (2 * R + R ^ 2) * (1 + |w.im|) := by
          nlinarith [mul_nonneg hR hη.le, mul_nonneg (mul_nonneg hR hR) hη.le]
        nlinarith [mul_nonneg hR hη.le]
    _ = _ := by ring

theorem summable_liftTerm_zero {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (A : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun w : Λ ↦ liftTerm A R w 0 := by
  refine ((summable_one_add_abs_im_div hsep hC).mul_left (2 * R + R ^ 2)).of_norm_bounded_eventually
    ?_
  filter_upwards [eventually_cofinite_le_norm (hsep.finite_inter_ball 0 1)] with w hw
  rw [Real.norm_eq_abs]
  exact abs_liftTerm_zero_le A hR (hreal w w.property) hw

/-- **The main identity** (the corrected form of "`h = constant`", p. 408):
`Ψ(z) = Σ_λ (T_λ(z) − T_λ(0))`, for any `τ, ε`.  The coefficients of `Re z` cancel termwise
because the convergence factors are `c(h_λ, ξ)`, and `(τ − ε)|Im z|` cancels against
`(τ − ε)/π · U_1`. -/
theorem hasSum_suffPsi {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) (z : ℂ) :
    HasSum (fun w : Λ ↦ liftTerm A R w z - liftTerm A R w 0) (suffPsi τ ε A R Λ z) := by
  have hG := isGenusOneData_suffConv hsep hC hreal A hR
  have hΦ := (summable_suffPhi hG z).hasSum
  have hU := hasSum_multU_poissonKer hsep hC hA hR τ ε z
  have h := hΦ.sub hU
  unfold suffPsi
  convert h using 1
  · funext w
    exact (phiTerm_sub_multU_eq A R (liftHeight_pos hA hR (w : ℂ)) z).symm
  · rw [suffPhi]
    ring

/-- **Upper bound** `Ψ ≤ C` on `ℂ` (`C = −Σ_λ T_λ(0) = Σ_{|η| < A} log(|ξ + i(|η| + R)|/|λ|)`). -/
theorem suffPsi_le {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, suffPsi τ ε A R Λ z ≤ C := by
  have hT0 := summable_liftTerm_zero hsep hC hreal A hR.le
  refine ⟨-∑' w : Λ, liftTerm A R w 0, fun z ↦ ?_⟩
  have h2 : HasSum (fun w : Λ ↦ liftTerm A R w z)
      (suffPsi τ ε A R Λ z + ∑' w : Λ, liftTerm A R w 0) := by
    have := (hasSum_suffPsi hsep hC hreal hA hR τ ε z).add hT0.hasSum
    simpa using this
  have h3 := hasSum_le (fun w : Λ ↦ liftTerm_nonpos A hR.le (hreal w w.property) z) h2 hasSum_zero
  linarith

/-- The self-term: `T_{λ₀}(λ₀) ≥ log min(1, 2|η₀|) − log(1 + R)`. -/
theorem liftTerm_self_ge (A : ℝ) {R : ℝ} (hR : 0 ≤ R) {w₀ : ℂ} (hw : w₀.im ≠ 0) :
    Real.log (min 1 (2 * |w₀.im|)) - Real.log (1 + R) ≤ liftTerm A R w₀ w₀ := by
  set s₀ := |w₀.im| with hs₀
  have hs₀0 : 0 < s₀ := abs_pos.mpr hw
  have hm0 : 0 < min 1 (2 * s₀) := lt_min one_pos (by positivity)
  have hlogm : Real.log (min 1 (2 * s₀)) ≤ 0 := Real.log_nonpos hm0.le (min_le_left _ _)
  have hlogR : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have e : liftTerm A R w₀ w₀ = Real.log (s₀ + s₀) - Real.log (s₀ + liftHeight A R w₀) := by
    rw [liftTerm, sub_self, log_norm_add_mul_I, log_norm_add_mul_I, ← hs₀]
    have : 0 < s₀ + liftHeight A R w₀ :=
      add_pos_of_pos_of_nonneg hs₀0 (hs₀0.le.trans (abs_im_le_liftHeight A hR w₀).1)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.log_pow]
    push_cast
    ring
  rw [e]
  unfold liftHeight
  rw [← hs₀]
  split_ifs with hlow
  · rw [show s₀ + (s₀ + R) = 2 * s₀ + R by ring, show s₀ + s₀ = 2 * s₀ by ring]
    rw [sub_le_sub_iff, ← Real.log_mul hm0.ne' (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rcases le_total 1 (2 * s₀) with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  · rw [add_zero, sub_self]
    linarith

theorem aux_QD {u s s₀ A δ D : ℝ} (hu0 : 0 ≤ u) (hδ : 0 < δ) (hDδ : δ ^ 2 ≤ D)
    (hDs : u + s₀ ^ 2 ≤ D) (hsA : s ^ 2 ≤ A ^ 2) :
    u + s ^ 2 + (s₀ + 1) ^ 2 ≤ 2 * (2 + (A ^ 2 + 2) / δ ^ 2) * D := by
  set q := (A ^ 2 + 2) / δ ^ 2 with hq_def
  have hq : 0 ≤ q := by positivity
  have hM' : q * δ ^ 2 = A ^ 2 + 2 := by rw [hq_def]; field_simp
  have hqD : q * δ ^ 2 ≤ q * D := mul_le_mul_of_nonneg_left hDδ hq
  have hexp : 2 * (2 + q) * D = 4 * D + 2 * (q * D) := by ring
  have hT2 : (s₀ + 1) ^ 2 ≤ 2 * s₀ ^ 2 + 2 := by nlinarith [sq_nonneg (s₀ - 1)]
  rw [hexp]
  nlinarith

/-- The other terms: for `λ ≠ λ₀` with `|λ₀ − λ| ≥ δ`,
`−T_λ(λ₀) ≤ C (1 + |η|) T/(|λ − ξ₀|² + T²)` with `T = |η₀| + 1` and `C` depending on `A, R, δ`
only. -/
theorem neg_liftTerm_le_poisson {A R δ : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hδ : 0 < δ) {w w₀ : ℂ}
    (hw : w.im ≠ 0) (hsep : δ ≤ ‖w₀ - w‖) :
    -liftTerm A R w w₀ ≤ R * (R + 2 * A + 2) * (2 * (2 + (A ^ 2 + 2) / δ ^ 2)) / 2 *
      ((1 + |w.im|) * ((|w₀.im| + 1) / (‖w - (w₀.re : ℂ)‖ ^ 2 + (|w₀.im| + 1) ^ 2))) := by
  have hRHS : 0 ≤ R * (R + 2 * A + 2) * (2 * (2 + (A ^ 2 + 2) / δ ^ 2)) / 2 *
      ((1 + |w.im|) * ((|w₀.im| + 1) / (‖w - (w₀.re : ℂ)‖ ^ 2 + (|w₀.im| + 1) ^ 2))) := by
    positivity
  by_cases hlow : |w.im| < A
  swap
  · have h0 : liftTerm A R w w₀ = 0 := by
      simp only [liftTerm, liftHeight, hlow, ↓reduceIte, add_zero, sub_self]
    rw [h0, neg_zero]
    exact hRHS
  have e0 : liftTerm A R w w₀ =
      Real.log ‖((w₀.re - w.re : ℝ) : ℂ) + ((|w₀.im| + |w.im| : ℝ) : ℂ) * I‖ -
        Real.log ‖((w₀.re - w.re : ℝ) : ℂ) + ((|w₀.im| + (|w.im| + R) : ℝ) : ℂ) * I‖ := by
    simp only [liftTerm, liftHeight, hlow, ↓reduceIte]
  set M := 2 * (2 + (A ^ 2 + 2) / δ ^ 2) with hM
  set s₀ := |w₀.im| with hs₀
  set s := |w.im| with hs
  set T := s₀ + 1 with hT
  have hs0 : 0 < s := abs_pos.mpr hw
  have hs₀0 : 0 ≤ s₀ := abs_nonneg _
  set u := (w₀.re - w.re) ^ 2 with hu
  have hu0 : 0 ≤ u := sq_nonneg _
  set D := u + (s₀ + s) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have e : liftTerm A R w w₀ = (Real.log D - Real.log (u + (s₀ + s + R) ^ 2)) / 2 := by
    rw [e0, log_norm_add_mul_I, log_norm_add_mul_I, ← hu, hD,
      show s₀ + (s + R) = s₀ + s + R by ring]
    ring
  have hD' : D ≤ u + (s₀ + s + R) ^ 2 := by simp only [hD]; nlinarith
  -- Step A: `−T ≤ R(2s₀ + 2A + R)/(2D)`
  have hA' : -liftTerm A R w w₀ ≤ R * (2 * s₀ + 2 * A + R) / (2 * D) := by
    rw [e]
    have hlog : Real.log (u + (s₀ + s + R) ^ 2) - Real.log D ≤ (u + (s₀ + s + R) ^ 2 - D) / D := by
      rw [← Real.log_div (hD0.trans_le hD').ne' hD0.ne']
      have := Real.log_le_sub_one_of_pos (div_pos (hD0.trans_le hD') hD0)
      have e2 : (u + (s₀ + s + R) ^ 2) / D - 1 = (u + (s₀ + s + R) ^ 2 - D) / D := by
        field_simp
      linarith
    have hdiff : u + (s₀ + s + R) ^ 2 - D ≤ R * (2 * s₀ + 2 * A + R) := by
      simp only [hD]; nlinarith
    calc -((Real.log D - Real.log (u + (s₀ + s + R) ^ 2)) / 2)
        = (Real.log (u + (s₀ + s + R) ^ 2) - Real.log D) / 2 := by ring
      _ ≤ (u + (s₀ + s + R) ^ 2 - D) / D / 2 := by linarith
      _ ≤ R * (2 * s₀ + 2 * A + R) / D / 2 := by gcongr
      _ = R * (2 * s₀ + 2 * A + R) / (2 * D) := by rw [div_div, mul_comm D 2]
  -- Step B: `Q ≤ M D`
  have hQ : ‖w - (w₀.re : ℂ)‖ ^ 2 + T ^ 2 ≤ M * D := by
    rw [norm_sub_ofReal_sq_eq_re, ← hu, show w.im ^ 2 = s ^ 2 from (sq_abs _).symm]
    have hDδ : δ ^ 2 ≤ D := by
      have h1 : δ ^ 2 ≤ ‖w₀ - w‖ ^ 2 := pow_le_pow_left₀ hδ.le hsep 2
      rw [norm_sub_sq_eq] at h1
      have h2 : (w₀.im - w.im) ^ 2 ≤ (s₀ + s) ^ 2 := by
        rw [← sq_abs (w₀.im - w.im)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 2
      simp only [hD, hu]
      linarith
    have hDs : u + s₀ ^ 2 ≤ D := by simp only [hD]; nlinarith
    have hsA : s ^ 2 ≤ A ^ 2 := by nlinarith
    rw [hM, hT]
    exact aux_QD hu0 hδ hDδ hDs hsA
  have hP : R * (2 * s₀ + 2 * A + R) ≤ R * (R + 2 * A + 2) * T := by
    have : R * (R + 2 * A + 2) * T - R * (2 * s₀ + 2 * A + R) = R * (R + 2 * A) * s₀ + 2 * R := by
      rw [hT]; ring
    have : 0 ≤ R * (R + 2 * A) * s₀ + 2 * R := by positivity
    linarith
  have hQ0 : 0 < ‖w - (w₀.re : ℂ)‖ ^ 2 + T ^ 2 := by positivity
  have hM0 : 0 < M := by positivity
  have hT0 : 0 < T := by positivity
  clear_value M D T u s s₀
  calc -liftTerm A R w w₀ ≤ R * (2 * s₀ + 2 * A + R) / (2 * D) := hA'
    _ ≤ R * (R + 2 * A + 2) * T / (2 * D) := by gcongr
    _ = R * (R + 2 * A + 2) * M / 2 * (T / (M * D)) := by field_simp
    _ ≤ R * (R + 2 * A + 2) * M / 2 * (T / (‖w - (w₀.re : ℂ)‖ ^ 2 + T ^ 2)) := by gcongr
    _ ≤ R * (R + 2 * A + 2) * M / 2 *
          ((1 + s) * (T / (‖w - (w₀.re : ℂ)‖ ^ 2 + T ^ 2))) := by
        gcongr
        refine le_mul_of_one_le_left (by positivity) ?_
        linarith

/-- **Lower bound on `Λ`**: `Ψ(λ₀) ≥ log min(1, 2|Im λ₀|) − C`.  The self-term gives
`log(2|η₀|/(2|η₀| + R))`; the other terms are summed using `|λ₀ − λ*| ≥ |λ₀ − λ|` (Euclidean
separation) and the count of points with `|η| < A` in unit boxes.  (No uniform two-sided bound
`|Ψ| ≲ 1` holds when `inf |Im λ| = 0`.) -/
theorem suffPsi_ge {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) :
    ∃ C : ℝ, ∀ w₀ ∈ Λ, Real.log (min 1 (2 * |w₀.im|)) - C ≤ suffPsi τ ε A R Λ w₀ := by
  obtain ⟨δ, hδ, hΛδ⟩ := hsep.exists_pos_le_norm_sub
  obtain ⟨K, hK0, hK⟩ := exists_tsum_poisson_le hsep hC
  have hT0 := summable_liftTerm_zero hsep hC hreal A hR.le
  have hT0le : ∑' w : Λ, liftTerm A R w 0 ≤ 0 :=
    tsum_nonpos fun w ↦ liftTerm_nonpos A hR.le (hreal w w.property) 0
  set C₂ := R * (R + 2 * A + 2) * (2 * (2 + (A ^ 2 + 2) / δ ^ 2)) / 2 with hC₂_def
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨Real.log (1 + R) + C₂ * K, fun w₀ hw₀ ↦ ?_⟩
  set T := |w₀.im| + 1 with hT
  have hT1 : 1 ≤ T := by linarith [abs_nonneg w₀.im]
  set β₀ := Real.log (1 + R) - Real.log (min 1 (2 * |w₀.im|)) with hβ₀
  set g : Λ → ℝ := fun w ↦
    (1 + |(w : ℂ).im|) * (T / (‖(w : ℂ) - (w₀.re : ℂ)‖ ^ 2 + T ^ 2)) with hg
  obtain ⟨hgs, hgle⟩ := summable_and_tsum_le_of_ofReal (f := g) (fun w ↦ by positivity) hK0
    (hK w₀.re T hT1)
  set w₀' : Λ := ⟨w₀, hw₀⟩
  set b : Λ → ℝ := fun w ↦ (if w = w₀' then β₀ else 0) + C₂ * g w with hb_def
  have hb : HasSum b (β₀ + C₂ * ∑' w, g w) :=
    (hasSum_ite_eq w₀' β₀).add (hgs.hasSum.mul_left C₂)
  have hTb : ∀ w : Λ, -b w ≤ liftTerm A R w w₀ := by
    intro w
    have hg0 : 0 ≤ C₂ * g w := mul_nonneg hC₂ (by positivity)
    by_cases hww : w = w₀'
    · have hbw : b w = β₀ + C₂ * g w := by simp only [hb_def, hww, ↓reduceIte]
      have hself := liftTerm_self_ge A hR.le (hreal w₀ hw₀)
      subst hww
      have hw' : ((w₀' : Λ) : ℂ) = w₀ := rfl
      rw [hbw, hw']
      linarith
    · have hbw : b w = C₂ * g w := by simp only [hb_def, hww, ↓reduceIte, zero_add]
      have hne : (w : ℂ) ≠ w₀ := fun h ↦ hww (Subtype.ext h)
      have h := neg_liftTerm_le_poisson hA.le hR.le hδ (hreal w w.property)
        (hΛδ w₀ hw₀ w w.property (Ne.symm hne))
      rw [hbw]
      simp only [hg, hT, hC₂_def] at h ⊢
      linarith
  have hTsum : HasSum (fun w : Λ ↦ liftTerm A R w w₀)
      (suffPsi τ ε A R Λ w₀ + ∑' w : Λ, liftTerm A R w 0) := by
    have := (hasSum_suffPsi hsep hC hreal hA hR τ ε w₀).add hT0.hasSum
    simpa using this
  have hle := hasSum_le hTb hb.neg hTsum
  have hgK : C₂ * ∑' w, g w ≤ C₂ * K := mul_le_mul_of_nonneg_left hgle hC₂
  simp only [hβ₀] at hle
  linarith

/-! ## NOTEBOOK N-04: the paper's convergence factors -/

/-- For the paper's factor `Re(1/λ)` and the unlifted kernel `P_{|η|}`, the one-point contribution
to `h = Φ + U_m − (τ − ε)|Im z|` is `Re z · κ_λ`, `κ_λ = PV ∫_{−1}^{1} P_{|η|}(t − ξ) dt/t`. -/
theorem paperTerm_sub_multU_poissonKer {w : ℂ} (hw : w.im ≠ 0) (z : ℂ) :
    (Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ - Real.log ‖w‖ +
        z.re * (w⁻¹).re) - multU (poissonKer |w.im| w.re) 0 z =
      z.re * ∫ t in (0 : ℝ)..1, (poissonKer |w.im| w.re t - poissonKer |w.im| w.re (-t)) / t := by
  have hs : 0 < |w.im| := abs_pos.mpr hw
  rw [multU_poissonKer hs, poissonConv_eq hs]
  have hnorm : Real.log ‖w‖ = Real.log ‖(w.re : ℂ) + ((|w.im| : ℝ) : ℂ) * I‖ := by
    rw [log_norm_add_mul_I, sq_abs, ← log_norm_add_mul_I, Complex.re_add_im]
  have hinv : (w⁻¹).re = w.re / (w.re ^ 2 + |w.im| ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply, sq_abs]
    ring
  rw [hnorm, hinv]
  ring

/-- `κ_λ > 0` for `Re λ > 0` (e.g. `λ = 1 + i`): so for `Λ = {1 + i}` the paper's
`h(x) = κ_λ x` is unbounded on `ℝ` (NOTEBOOK N-04 confirmed). -/
theorem integral_poissonKer_sub_pos {s ξ : ℝ} (hs : 0 < s) (hξ : 0 < ξ) :
    0 < ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t :=
  integral_poissonKer_sub_div_pos hs hξ

end OCS
