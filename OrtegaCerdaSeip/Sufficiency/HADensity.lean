/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Sufficiency.HAAux

/-!
# M13 (Sufficiency) — the parameters `A` and `R`: Poisson sums over `Λ`

See `blueprint/M13_HA.md`, Lemmas 1.1 and 1.2.  The bounds are proved in `ℝ≥0∞`, which also gives
the summability of the real families (`summable_and_tsum_le_of_ennreal`).

* `ennreal_tsum_poissonKer_high_le` (`‖δ_A‖_∞ → 0`): by the Carleson condition
  (M03 `IsCarlesonLarge.lintegral_abs_im_ge_le`).
* `ennreal_tsum_poissonKer_low_le` (the density step): `n⁺_A(r) ≤ d r` for `r ≥ r₀`; the points
  with `|Im λ| < A` are grouped in blocks `nL ≤ |Re λ − t| < (n + 1)L`, each meeting two
  rectangles of length `L + 1`, and `Σ_n P_R(nL) ≤ 1/(πR) + 1/(2L)` (`arctan` bound).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-- `∫⁻_T g d(Σ c_λ δ_λ) = Σ_λ c_λ 1_T(λ) g(λ)`. -/
private theorem lintegral_diracSum_restrict (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) {T : Set ℂ}
    (hT : MeasurableSet T) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in T, g w ∂(diracSum Λ c) = ∑' w : Λ, c w * T.indicator g w := by
  rw [← lintegral_indicator hT, diracSum, lintegral_sum_measure]
  refine tsum_congr fun w ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Sums over `Λ ∩ T` as sums over `Λ` of indicators. -/
private theorem tsum_inter_eq_tsum_indicator (Λ T : Set ℂ) (f : ℂ → ℝ≥0∞) :
    ∑' w : ↥(Λ ∩ T), f w = ∑' w : Λ, T.indicator f w := by
  rw [tsum_subtype (Λ ∩ T) f, tsum_subtype Λ (T.indicator f), indicator_indicator]

/-- `P_{|η|}(t − ξ) = (1/π) |η| / |t − λ|²`. -/
private theorem poissonKer_abs_im_eq (w : ℂ) (t : ℝ) :
    poissonKer |w.im| w.re t = 1 / Real.pi * (|w.im| * (1 / ‖(t : ℂ) - w‖ ^ 2)) := by
  have h : ‖(t : ℂ) - w‖ ^ 2 = (t - w.re) ^ 2 + |w.im| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  rw [poissonKer, h]
  field_simp

/-- **`‖δ_A‖_∞ → 0`**, in `ℝ≥0∞`: `Σ_{|η| ≥ A} P_{|η|}(t − ξ) ≤ 6K/(πA)` with
`A = max(1, 6K/(πη))`. -/
theorem ennreal_tsum_poissonKer_high_le {Λ : Set ℂ} (hC : IsTwoSidedCarlesonSeq Λ) {η : ℝ}
    (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | A ≤ |v.im|}),
        ENNReal.ofReal (poissonKer |(w : ℂ).im| (w : ℂ).re t) ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK⟩ := (isTwoSidedCarlesonSeq_iff Λ).1 hC
  have hL := hK.isCarlesonLarge
  set A : ℝ := max 1 (6 * K / (Real.pi * η))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  refine ⟨A, hA0, fun t ↦ ?_⟩
  set T : Set ℂ := {v : ℂ | A ≤ |v.im|}
  have hTm : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_abs.comp Complex.continuous_im).measurable
  have hint := hL.lintegral_abs_im_ge_le t hA1
  rw [lintegral_diracSum_restrict Λ _ hTm] at hint
  rw [tsum_inter_eq_tsum_indicator Λ T (fun v ↦ ENNReal.ofReal (poissonKer |v.im| v.re t))]
  calc ∑' w : Λ, T.indicator (fun v ↦ ENNReal.ofReal (poissonKer |v.im| v.re t)) w
      = ∑' w : Λ, ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal |(w : ℂ).im| *
          T.indicator (fun v ↦ ENNReal.ofReal (1 / ‖(t : ℂ) - v‖ ^ 2)) w) := by
        refine tsum_congr fun w ↦ ?_
        by_cases hw : (w : ℂ) ∈ T
        · rw [indicator_of_mem hw, indicator_of_mem hw, poissonKer_abs_im_eq,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
        · simp [indicator_of_notMem hw]
    _ = ENNReal.ofReal (1 / Real.pi) * ∑' w : Λ, ENNReal.ofReal |(w : ℂ).im| *
          T.indicator (fun v ↦ ENNReal.ofReal (1 / ‖(t : ℂ) - v‖ ^ 2)) w :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal (6 / A) * K) := by gcongr
    _ = ENNReal.ofReal (6 * K / (Real.pi * A)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        have := Real.pi_pos
        have : (0 : ℝ) ≤ K := K.coe_nonneg
        have hA' : 6 * K / (Real.pi * η) ≤ A := le_max_right _ _
        rw [div_le_iff₀ (by positivity)] at hA' ⊢
        nlinarith

/-! ## The density step -/

/-- Counting: `Σ_{w ∈ S} c 1_T(w) = #(S ∩ T) c`. -/
private theorem tsum_indicator_const_eq (S T : Set ℂ) (c : ℝ≥0∞) :
    ∑' w : S, T.indicator (fun _ ↦ c) w = ((S ∩ T).encard : ℝ≥0∞) * c := by
  rw [← tsum_inter_eq_tsum_indicator S T (fun _ ↦ c), ENNReal.tsum_set_const]

/-- From `D⁺(Λ) < d`: `#(Λ ∩ rect s r A) ≤ d r` for `r ≥ r₀`. -/
private theorem exists_encard_inter_rect_le {Λ : Set ℂ} {A d : ℝ}
    (hd : upperDensity Λ < ENNReal.ofReal d) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ s : ℝ,
      ((Λ ∩ rect s r A).encard : ℝ≥0∞) ≤ ENNReal.ofReal (d * r) := by
  have hlim : limsup (fun r : ℝ ↦ nPlus Λ A r / ENNReal.ofReal r) atTop < ENNReal.ofReal d :=
    lt_of_le_of_lt
      (le_iSup (fun A : ℝ ↦ limsup (fun r : ℝ ↦ nPlus Λ A r / ENNReal.ofReal r) atTop) A) hd
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlim)
  refine ⟨max r₁ 1, lt_max_of_lt_right one_pos, fun r hr s ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (lt_max_of_lt_right one_pos) hr
  have h := hr₁ r (le_trans (le_max_left _ _) hr)
  rw [ENNReal.div_lt_iff (Or.inl (by simpa using hr0)) (Or.inl ENNReal.ofReal_ne_top)] at h
  calc ((Λ ∩ rect s r A).encard : ℝ≥0∞)
      ≤ nPlus Λ A r := le_iSup (fun t ↦ ((Λ ∩ rect t r A).encard : ℝ≥0∞)) s
    _ ≤ ENNReal.ofReal d * ENNReal.ofReal r := h.le
    _ = ENNReal.ofReal (d * r) := (ENNReal.ofReal_mul' hr0.le).symm

/-- The block index `n(w) = ⌊|Re w − t|/L⌋₊`. -/
private def densBlock (t L : ℝ) (w : ℂ) : ℕ :=
  ⌊|w.re - t| / L⌋₊

/-- A block meets two rectangles of length `L + 1`. -/
private theorem encard_inter_densBlock_le {Λ : Set ℂ} {A d L t : ℝ} (hL : 0 < L) (r₀ : ℝ)
    (hr₀ : r₀ ≤ L + 1)
    (hcount : ∀ r : ℝ, r₀ ≤ r → ∀ s : ℝ,
      ((Λ ∩ rect s r A).encard : ℝ≥0∞) ≤ ENNReal.ofReal (d * r)) (n : ℕ) :
    (((Λ ∩ {v : ℂ | |v.im| < A}) ∩ {w | densBlock t L w = n}).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (d * (L + 1)) + ENNReal.ofReal (d * (L + 1)) := by
  have hsub : (Λ ∩ {v : ℂ | |v.im| < A}) ∩ {w | densBlock t L w = n} ⊆
      (Λ ∩ rect (t + n * L - 1) (L + 1) A) ∪ (Λ ∩ rect (t - (n + 1) * L) (L + 1) A) := by
    rintro w ⟨⟨hwΛ, hwA⟩, hwn⟩
    simp only [mem_ofPred_eq, densBlock] at hwA hwn
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hL, div_lt_iff₀ hL] at hwn
    obtain ⟨h1, h2⟩ := hwn
    rcases le_or_gt t w.re with hwt | hwt
    · rw [abs_of_nonneg (by linarith)] at h1 h2
      left
      exact ⟨hwΛ, by linarith, by linarith, hwA⟩
    · rw [abs_of_neg (by linarith)] at h1 h2
      right
      exact ⟨hwΛ, by linarith, by linarith, hwA⟩
  calc (((Λ ∩ {v : ℂ | |v.im| < A}) ∩ {w | densBlock t L w = n}).encard : ℝ≥0∞)
      ≤ (((Λ ∩ rect (t + n * L - 1) (L + 1) A) ∪ (Λ ∩ rect (t - (n + 1) * L) (L + 1) A)).encard
          : ℝ≥0∞) := ENat.toENNReal_le.2 (encard_le_encard hsub)
    _ ≤ ((Λ ∩ rect (t + n * L - 1) (L + 1) A).encard : ℝ≥0∞) +
          ((Λ ∩ rect (t - (n + 1) * L) (L + 1) A).encard : ℝ≥0∞) := by
        rw [← ENat.toENNReal_add]; exact ENat.toENNReal_le.2 (encard_union_le _ _)
    _ ≤ _ := add_le_add (hcount _ hr₀ _) (hcount _ hr₀ _)

/-- The pointwise bound `P_{|η|+R}(t − ξ) ≤ (1 + A/R) R/(π((nL)² + R²))`, `n = n(w)`. -/
private theorem poissonKer_le_densBlock {A R L t : ℝ} (hR : 0 < R) (hL : 0 < L) {w : ℂ}
    (hw : |w.im| < A) :
    poissonKer (|w.im| + R) w.re t ≤
      (1 + A / R) * R / (Real.pi * (((densBlock t L w : ℝ) * L) ^ 2 + R ^ 2)) := by
  have := Real.pi_pos
  have hn : (densBlock t L w : ℝ) * L ≤ |w.re - t| := by
    have := Nat.floor_le (a := |w.re - t| / L) (by positivity)
    rw [densBlock]
    rwa [le_div_iff₀ hL] at this
  have hn0 : 0 ≤ (densBlock t L w : ℝ) * L := by positivity
  have hsq : ((densBlock t L w : ℝ) * L) ^ 2 ≤ (t - w.re) ^ 2 := by
    rw [← sq_abs (t - w.re), abs_sub_comm]
    exact pow_le_pow_left₀ hn0 hn 2
  have hnum : (1 + A / R) * R = A + R := by field_simp; ring
  rw [poissonKer, hnum]
  have h0 : 0 ≤ |w.im| := abs_nonneg _
  apply div_le_div₀ (by linarith) (by linarith) (by positivity)
  gcongr
  nlinarith

/-- The lattice sum `Σ_n (1 + A/R) R/(π((nL)² + R²)) ≤ (1 + A/R)(1/(πR) + 1/(2L))`. -/
private theorem summable_tsum_densBlock_le {A R L : ℝ} (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) :
    Summable (fun n : ℕ ↦ (1 + A / R) * R / (Real.pi * (((n : ℝ) * L) ^ 2 + R ^ 2))) ∧
      ∑' n : ℕ, (1 + A / R) * R / (Real.pi * (((n : ℝ) * L) ^ 2 + R ^ 2)) ≤
        (1 + A / R) * (1 / (Real.pi * R) + 1 / (2 * L)) := by
  have := Real.pi_pos
  obtain ⟨hs, hb⟩ := tsum_mul_div_sq_add_sq_le hL hR
  have heq : ∀ n : ℕ, (1 + A / R) * R / (Real.pi * ((((n + 1 : ℕ) : ℝ) * L) ^ 2 + R ^ 2)) =
      (1 + A / R) / (Real.pi * L) * (L * R / (L ^ 2 * ((n : ℝ) + 1) ^ 2 + R ^ 2)) := by
    intro n
    push_cast
    field_simp
  have hs' : Summable (fun n : ℕ ↦
      (1 + A / R) * R / (Real.pi * ((((n + 1 : ℕ) : ℝ) * L) ^ 2 + R ^ 2))) := by
    simp_rw [heq]
    exact hs.mul_left _
  have hsum : Summable (fun n : ℕ ↦ (1 + A / R) * R / (Real.pi * (((n : ℝ) * L) ^ 2 + R ^ 2))) :=
    (summable_nat_add_iff 1).1 hs'
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add]
  simp_rw [heq]
  rw [tsum_mul_left]
  have h0 : (1 + A / R) * R / (Real.pi * ((((0 : ℕ) : ℝ) * L) ^ 2 + R ^ 2)) =
      (1 + A / R) * (1 / (Real.pi * R)) := by
    push_cast; field_simp; ring
  rw [h0]
  have hc : 0 ≤ (1 + A / R) / (Real.pi * L) := by positivity
  have := mul_le_mul_of_nonneg_left hb hc
  have h2 : (1 + A / R) / (Real.pi * L) * (Real.pi / 2) = (1 + A / R) * (1 / (2 * L)) := by
    field_simp
  linarith

/-- The final choice of `L` and `R` (real arithmetic). -/
private theorem densBlock_arith {A d e L R : ℝ} (hA : 0 < A) (hd : 0 < d) (he : 0 < e) (hL1 : 1 ≤ L)
    (hLd : 2 * d / e ≤ L) (hRB : max A L ≤ R) (hRe : max A L * (3 * (2 * d + e) / e) ≤ R) :
    (1 + A / R) * (1 / (Real.pi * R) + 1 / (2 * L)) * (2 * (d * (L + 1))) ≤ d + e := by
  have hπ := Real.pi_gt_three
  have hL : 0 < L := by linarith
  have hB0 : 0 < max A L := lt_max_of_lt_left hA
  have hR : 0 < R := lt_of_lt_of_le hB0 hRB
  set β := max A L / R with hβ
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one hR]; exact hRB
  have hβ0 : 0 ≤ β := by positivity
  have hx : A / R ≤ β := div_le_div_of_nonneg_right (le_max_left _ _) hR.le
  have hy : 2 * L / (Real.pi * R) ≤ β := by
    rw [hβ, div_le_div_iff₀ (by positivity) hR]
    have h1 : 2 * L * R ≤ L * (Real.pi * R) := by nlinarith [mul_pos hL hR]
    have h2 : L * (Real.pi * R) ≤ max A L * (Real.pi * R) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  have hx0 : 0 ≤ A / R := by positivity
  have hy0 : 0 ≤ 2 * L / (Real.pi * R) := by positivity
  have hβe : 3 * β * (2 * d + e) ≤ e := by
    have h1 : 3 * β * (2 * d + e) = max A L * (3 * (2 * d + e) / e) * (e / R) := by
      rw [hβ]; field_simp
    rw [h1]
    calc max A L * (3 * (2 * d + e) / e) * (e / R) ≤ R * (e / R) :=
          mul_le_mul_of_nonneg_right hRe (by positivity)
      _ = e := by field_simp
  have hdL : d * (1 + 1 / L) ≤ d + e / 2 := by
    rw [div_le_iff₀ he] at hLd
    have : d / L ≤ e / 2 := by rw [div_le_iff₀ hL]; linarith
    have h' : d * (1 + 1 / L) = d + d / L := by ring
    linarith
  have hexp : (1 + A / R) * (1 / (Real.pi * R) + 1 / (2 * L)) * (2 * (d * (L + 1))) =
      d * (1 + 1 / L) * ((1 + A / R) * (1 + 2 * L / (Real.pi * R))) := by
    field_simp
    ring
  rw [hexp]
  have hprod : (1 + A / R) * (1 + 2 * L / (Real.pi * R)) ≤ 1 + 3 * β := by nlinarith
  have : 0 ≤ d * (1 + 1 / L) := by positivity
  calc d * (1 + 1 / L) * ((1 + A / R) * (1 + 2 * L / (Real.pi * R)))
      ≤ (d + e / 2) * (1 + 3 * β) := by
        apply mul_le_mul hdL hprod (by positivity) (by positivity)
    _ ≤ d + e := by nlinarith


/-- **The density estimate**, in `ℝ≥0∞`. -/
theorem ennreal_tsum_poissonKer_low_le {Λ : Set ℂ} {A d d' : ℝ} (hA : 0 < A)
    (hd : upperDensity Λ < ENNReal.ofReal d) (hdd' : d < d') :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | |v.im| < A}),
        ENNReal.ofReal (poissonKer (|(w : ℂ).im| + R) (w : ℂ).re t) ≤ ENNReal.ofReal d' := by
  have hd0 : 0 < d := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hd)
  obtain ⟨r₀, -, hcount⟩ := exists_encard_inter_rect_le (A := A) hd
  set e := d' - d with he_def
  have he : 0 < e := by linarith
  set L := max (max r₀ 1) (2 * d / e)
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL : 0 < L := by linarith
  have hLd : 2 * d / e ≤ L := le_max_right _ _
  have hr₀L : r₀ ≤ L + 1 := by
    have := le_trans (le_max_left r₀ 1) (le_max_left _ (2 * d / e)); linarith
  set B := max A L
  have hB0 : 0 < B := lt_max_of_lt_left hA
  refine ⟨B * (3 * (2 * d + e) / e) + B + 1, by positivity, fun R hR t ↦ ?_⟩
  have hBe : 0 ≤ B * (3 * (2 * d + e) / e) := by positivity
  have hRB : B ≤ R := by linarith
  have hRe : B * (3 * (2 * d + e) / e) ≤ R := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le hB0 hRB
  set S := Λ ∩ {v : ℂ | |v.im| < A}
  set q : ℕ → ℝ := fun n ↦ (1 + A / R) * R / (Real.pi * (((n : ℝ) * L) ^ 2 + R ^ 2))
  have hq0 : ∀ n, 0 ≤ q n := fun n ↦ by have := Real.pi_pos; positivity
  obtain ⟨hqs, hqb⟩ := summable_tsum_densBlock_le hA hR0 hL
  have harith := densBlock_arith hA hd0 he hL1 hLd hRB hRe
  have hdL : 0 ≤ d * (L + 1) := by positivity
  calc ∑' w : S, ENNReal.ofReal (poissonKer (|(w : ℂ).im| + R) (w : ℂ).re t)
      ≤ ∑' w : S, ∑' n : ℕ,
          {v : ℂ | densBlock t L v = n}.indicator (fun _ ↦ ENNReal.ofReal (q n)) w := by
        refine tsum_le_tsum fun w ↦ ?_
        refine le_trans ?_ (le_tsum _ (densBlock t L w))
        rw [indicator_of_mem (by simp : (w : ℂ) ∈ {v : ℂ | densBlock t L v = densBlock t L w})]
        exact ENNReal.ofReal_le_ofReal (poissonKer_le_densBlock hR0 hL w.property.2)
    _ = ∑' n : ℕ, ∑' w : S,
          {v : ℂ | densBlock t L v = n}.indicator (fun _ ↦ ENNReal.ofReal (q n)) w :=
        tsum_comm
    _ = ∑' n : ℕ, ((S ∩ {v | densBlock t L v = n}).encard : ℝ≥0∞) * ENNReal.ofReal (q n) := by
        refine tsum_congr fun n ↦ ?_
        exact tsum_indicator_const_eq S _ _
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal (d * (L + 1)) + ENNReal.ofReal (d * (L + 1))) *
          ENNReal.ofReal (q n) := by
        refine tsum_le_tsum fun n ↦ ?_
        gcongr
        exact encard_inter_densBlock_le hL r₀ hr₀L hcount n
    _ = ENNReal.ofReal (2 * (d * (L + 1)) * ∑' n, q n) := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hq0 hqs,
          ← ENNReal.ofReal_add hdL hdL, ← ENNReal.ofReal_mul (by positivity), two_mul]
    _ ≤ ENNReal.ofReal d' := by
        apply ENNReal.ofReal_le_ofReal
        have h2 : 0 ≤ 2 * (d * (L + 1)) := by positivity
        calc 2 * (d * (L + 1)) * ∑' n, q n
            ≤ 2 * (d * (L + 1)) * ((1 + A / R) * (1 / (Real.pi * R) + 1 / (2 * L))) :=
              mul_le_mul_of_nonneg_left hqb h2
          _ ≤ d + e := by linarith
          _ = d' := by rw [he_def]; ring

end OCS
