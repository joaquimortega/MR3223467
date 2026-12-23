/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Necessity.SepCarleson
public import OrtegaCerdaSeip.Carleson.Sequences

/-!
# M11 (Necessity) — An interpolating sequence has `D⁺(Λ) < τ/π`

See `blueprint/M11_NecessityDensity.md`.

Paper, §2, pp. 403–405.  The Carleson condition gives `D⁺(Λ ∖ S_A) ≤ K/(2A)`
(`upperDensity_diff_strip_le`), and for wide strips `S_A = {|Im z| < A}`

  (1)  `D⁺(Λ ∩ S_A) ≤ τ/π − (log A)/(4A)`        (`exists_upperDensity_inter_strip_le`).

Proof of (1):
* **Test functions** (Beurling's Lemmas 1 and 2, the latter as the hypothesis `BeurlingLemma2`):
  for every `x ∈ ℝ`, after removing the (at most one) point of `Λ` in `D(x, η/2)` and adding
  `Q + 2` real points within distance `1` of `x`, there is `f ∈ 𝓑_τ` with `f(x) = 1`, vanishing on
  the new sequence, `‖f‖_∞ ≤ M`, `M` independent of `x` (`exists_testFn`).
* **Jensen's formula** on `D(x, A)` (Mathlib `AnalyticOnNhd.circleAverage_log_norm`) and
  `circleAverage |Im| = 2A/π`: `Σ_{λ∈F} k_A(Re λ − x, |Im λ|) + (Q + 1) log A ≤ 2τA/π + log M`
  (`exists_sum_jensenKernel_le`), where `k_A(u, y) = log⁺(A / max(1, |u| + y))` is the paper's
  `∫_1^A m_Λ(x, s) ds/s` per point (the squares of Fig. 1 are `|u| + y < s`).
* **Averaging** over `x ∈ [t − A, t + r + A]` (the paper's convolution and Fubini):
  `∫ k_A(c − x, y) dx ≥ 2(A − 1) − 2y log A` (`integral_jensenKernel_ge`).
* **Carleson** (`Σ_{rect} |Im λ| ≤ Q(r/2 + A)`): `2(A − 1) #(Λ ∩ rect t r A) ≤ (r + 2A)(2τA/π +
  log M − log A)` (`exists_encard_inter_rect_le`).

`theorem1_necessity_density_of_beurlingLemma2` is exactly the statement of
`comparator/statements.lean`; the unconditional `theorem1_necessity_density` (M18) applies it to
`beurling_lemma2`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Densities -/

/-- `limsup (u + v) ≤ limsup u + limsup v` in `ℝ≥0∞`, for any filter.  (Mathlib's
`ENNReal.limsup_add_le` assumes `CountableInterFilter`, which `atTop : Filter ℝ` is not.) -/
theorem ennreal_limsup_add_le {α : Type*} (f : Filter α) (u v : α → ℝ≥0∞) :
    limsup (u + v) f ≤ limsup u f + limsup v f := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  have hu : limsup u f ≠ ⊤ := (lt_of_le_of_lt le_self_add hlt).ne
  have hv : limsup v f ≠ ⊤ := (lt_of_le_of_lt le_add_self hlt).ne
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  have h1 := eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2)
  have h2 := eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2)
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h1, h2] with x hx hy
  calc (u + v) x = u x + v x := rfl
    _ ≤ (limsup u f + (ε / 2 : ℝ≥0)) + (limsup v f + (ε / 2 : ℝ≥0)) := add_le_add hx.le hy.le
    _ = limsup u f + limsup v f + ε := by
      rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- An eventual linear bound `u(r) ≤ αr + β` gives `limsup u(r)/r ≤ α`. -/
theorem limsup_div_le_of_le {u : ℝ → ℝ≥0∞} {α β : ℝ}
    (h : ∀ r : ℝ, 0 < r → u r ≤ ENNReal.ofReal (α * r + β)) :
    limsup (fun r : ℝ ↦ u r / ENNReal.ofReal r) atTop ≤ ENNReal.ofReal α := by
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (α + β / r)) atTop (𝓝 (ENNReal.ofReal α)) := by
    have : Tendsto (fun r : ℝ ↦ α + β / r) atTop (𝓝 (α + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at this
    exact (ENNReal.continuous_ofReal.tendsto α).comp this
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  calc u r / ENNReal.ofReal r ≤ ENNReal.ofReal (α * r + β) / ENNReal.ofReal r :=
        ENNReal.div_le_div_right (h r hr) _
    _ = ENNReal.ofReal (α + β / r) := by
        rw [← ENNReal.ofReal_div_of_pos hr]
        congr 1
        field_simp

/-- Subadditivity of the upper uniform density. -/
theorem upperDensity_union_le (Λ₁ Λ₂ : Set ℂ) :
    upperDensity (Λ₁ ∪ Λ₂) ≤ upperDensity Λ₁ + upperDensity Λ₂ := by
  unfold upperDensity
  refine iSup_le fun A ↦ ?_
  have hn : ∀ r, nPlus (Λ₁ ∪ Λ₂) A r ≤ nPlus Λ₁ A r + nPlus Λ₂ A r := by
    intro r
    refine iSup_le fun t ↦ ?_
    calc (((Λ₁ ∪ Λ₂) ∩ rect t r A).encard : ℝ≥0∞)
        ≤ (((Λ₁ ∩ rect t r A).encard + (Λ₂ ∩ rect t r A).encard : ℕ∞) : ℝ≥0∞) := by
          rw [union_inter_distrib_right]
          exact_mod_cast encard_union_le _ _
      _ = ((Λ₁ ∩ rect t r A).encard : ℝ≥0∞) + ((Λ₂ ∩ rect t r A).encard : ℝ≥0∞) := by
          push_cast; rfl
      _ ≤ nPlus Λ₁ A r + nPlus Λ₂ A r :=
          add_le_add (le_iSup (fun t ↦ ((Λ₁ ∩ rect t r A).encard : ℝ≥0∞)) t)
            (le_iSup (fun t ↦ ((Λ₂ ∩ rect t r A).encard : ℝ≥0∞)) t)
  calc limsup (fun r ↦ nPlus (Λ₁ ∪ Λ₂) A r / ENNReal.ofReal r) atTop
      ≤ limsup ((fun r ↦ nPlus Λ₁ A r / ENNReal.ofReal r) +
          (fun r ↦ nPlus Λ₂ A r / ENNReal.ofReal r)) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)
        simp only [Pi.add_apply, ← ENNReal.add_div]
        exact ENNReal.div_le_div_right (hn r) _
    _ ≤ _ := ennreal_limsup_add_le _ _ _
    _ ≤ _ := add_le_add (le_iSup (fun A ↦ limsup (fun r ↦ nPlus Λ₁ A r / ENNReal.ofReal r) atTop) A)
          (le_iSup (fun A ↦ limsup (fun r ↦ nPlus Λ₂ A r / ENNReal.ofReal r) atTop) A)

/-- **`D⁺(Λ ∖ S_A) ≤ K/(2A)`** (p. 403) from the Carleson condition in the form of M03
(`IsTwoSidedCarlesonSeq.ofReal_mul_encard_le`): `rect t r A' ∖ S_A` lies in the disc
`D(t + r/2, r/2 + A')`, which has at most `K(r/2 + A')/A` points with `|Im| ≥ A`. -/
theorem upperDensity_diff_strip_le {Λ : Set ℂ} {K : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ A : ℝ,
      ENNReal.ofReal A * (Λ ∩ ball (x : ℂ) ρ ∩ {w | A ≤ |w.im|}).encard ≤ K * ENNReal.ofReal ρ)
    {A : ℝ} (hA : 0 < A) :
    upperDensity (Λ \ {z : ℂ | |z.im| < A}) ≤ ENNReal.ofReal (K / (2 * A)) := by
  refine iSup_le fun A' ↦ limsup_div_le_of_le (β := K * A' / A) fun r hr ↦ iSup_le fun t ↦ ?_
  rcases le_or_gt A' 0 with hA' | hA'
  · have : (Λ \ {z : ℂ | |z.im| < A}) ∩ rect t r A' = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      have := hz.2.2.2
      linarith [abs_nonneg z.im]
    simp [this]
  set ρ := r / 2 + A' with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : (Λ \ {z : ℂ | |z.im| < A}) ∩ rect t r A' ⊆
      Λ ∩ ball ((t + r / 2 : ℝ) : ℂ) ρ ∩ {w | A ≤ |w.im|} := by
    rintro z ⟨⟨hzΛ, hzA⟩, hz1, hz2, hz3⟩
    refine ⟨⟨hzΛ, ?_⟩, show A ≤ |z.im| from not_lt.1 hzA⟩
    rw [mem_ball, dist_eq_norm]
    calc ‖z - ((t + r / 2 : ℝ) : ℂ)‖ ≤ |(z - ((t + r / 2 : ℝ) : ℂ)).re| +
          |(z - ((t + r / 2 : ℝ) : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re - (t + r / 2)| + |z.im| := by simp
      _ < r / 2 + A' := by
          have : |z.re - (t + r / 2)| < r / 2 := by rw [abs_lt]; constructor <;> linarith
          linarith
  have h1 := hC (t + r / 2) ρ hρ0 A
  have h2 : (((Λ \ {z : ℂ | |z.im| < A}) ∩ rect t r A').encard : ℝ≥0∞) ≤
      ((Λ ∩ ball ((t + r / 2 : ℝ) : ℂ) ρ ∩ {w | A ≤ |w.im|}).encard : ℝ≥0∞) := by
    exact_mod_cast encard_le_encard hsub
  refine h2.trans ?_
  rw [mul_comm] at h1
  rw [← ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hA)) (Or.inl ENNReal.ofReal_ne_top)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
    ← ENNReal.ofReal_div_of_pos hA]
  congr 1
  rw [hρ]
  field_simp

/-! ## The Jensen kernel -/

/-- The kernel `k_A(u, y) = log⁺(A / max(1, |u| + y))`.  For a point `λ` and a centre `x`,
`k_A(Re λ − x, |Im λ|) = ∫_1^A χ(λ ∈ square(x, s)) ds/s`, where
`square(x, s) = {|Re z − x| + |Im z| < s}` is the square of Fig. 1 (p. 405) inscribed in
`D(x, s)`. -/
def jensenKernel (A u y : ℝ) : ℝ :=
  max 0 (Real.log (A / max 1 (|u| + y)))

theorem jensenKernel_nonneg (A u y : ℝ) : 0 ≤ jensenKernel A u y :=
  le_max_left _ _

theorem jensenKernel_le_log {A : ℝ} (hA : 1 ≤ A) (u y : ℝ) : jensenKernel A u y ≤ Real.log A := by
  have hm : 1 ≤ max 1 (|u| + y) := le_max_left _ _
  refine max_le (Real.log_nonneg hA) (Real.log_le_log (by positivity) ?_)
  exact div_le_self (by linarith) hm

theorem jensenKernel_eq_zero {A u y : ℝ} (hA : 0 < A) (h : A ≤ |u| + y) :
    jensenKernel A u y = 0 := by
  have hm : A ≤ max 1 (|u| + y) := h.trans (le_max_right _ _)
  have hm0 : 0 < max 1 (|u| + y) := hA.trans_le hm
  refine max_eq_left (Real.log_nonpos (div_nonneg hA.le hm0.le) ?_)
  exact (div_le_one hm0).2 hm

/-- The square is inscribed in the disc: `|x − z| ≤ |Re z − x| + |Im z|`. -/
theorem jensenKernel_le_log_div {A : ℝ} (hA : 1 ≤ A) {x : ℝ} {z : ℂ} (hz : 0 < ‖(x : ℂ) - z‖)
    (hzA : ‖(x : ℂ) - z‖ ≤ A) :
    jensenKernel A (z.re - x) |z.im| ≤ Real.log (A / ‖(x : ℂ) - z‖) := by
  have hd : ‖(x : ℂ) - z‖ ≤ max 1 (|z.re - x| + |z.im|) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_trans ?_ (le_max_right _ _))
    simp [abs_sub_comm]
  refine max_le (Real.log_nonneg ((one_le_div hz).2 hzA)) (Real.log_le_log ?_ ?_)
  · exact div_pos (by linarith) (by positivity)
  · exact div_le_div_of_nonneg_left (by linarith) hz hd

theorem continuous_jensenKernel (A y : ℝ) : Continuous fun u ↦ jensenKernel A u y := by
  unfold jensenKernel
  rcases eq_or_ne A 0 with rfl | hA
  · simp only [zero_div, Real.log_zero, max_self]
    exact continuous_const
  have hm : Continuous fun u : ℝ ↦ max 1 (|u| + y) :=
    continuous_const.max (continuous_abs.add continuous_const)
  have hpos : ∀ u : ℝ, max 1 (|u| + y) ≠ 0 := fun u ↦
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  refine continuous_const.max (Continuous.log (continuous_const.div hm hpos) fun u ↦ ?_)
  exact div_ne_zero hA (hpos u)

/-- `u ↦ k_A(u, y)` is integrable on every interval (it is continuous). -/
theorem intervalIntegrable_jensenKernel {A y : ℝ} (a b : ℝ) :
    IntervalIntegrable (fun u ↦ jensenKernel A u y) volume a b :=
  (continuous_jensenKernel A y).intervalIntegrable a b

/-- `∫₀^A k_A(v, 0) dv = A − 1`. -/
theorem integral_jensenKernel_zero {A : ℝ} (hA : 1 ≤ A) :
    ∫ v in (0 : ℝ)..A, jensenKernel A v 0 = A - 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (intervalIntegrable_jensenKernel _ _)
    (intervalIntegrable_jensenKernel _ _)]
  have h1 : ∫ v in (0 : ℝ)..1, jensenKernel A v 0 = ∫ _ in (0 : ℝ)..1, Real.log A := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    simp only [jensenKernel, add_zero, abs_of_nonneg hv.1, max_eq_left hv.2, div_one]
    exact max_eq_right (Real.log_nonneg hA)
  have h2 : ∫ v in (1 : ℝ)..A, jensenKernel A v 0 =
      ∫ v in (1 : ℝ)..A, (Real.log A - Real.log v) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hA] at hv
    have hv0 : 0 < v := by linarith [hv.1]
    simp only [jensenKernel, add_zero, abs_of_nonneg hv0.le, max_eq_right hv.1]
    rw [Real.log_div (by linarith) hv0.ne']
    exact max_eq_right (sub_nonneg.2 (Real.log_le_log hv0 hv.2))
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_log', integral_log]
  simp only [intervalIntegral.integral_const, smul_eq_mul, Real.log_one]
  ring

/-- `∫₀^A k_A(u, y) du ≥ A − 1 − y log A`. -/
theorem integral_jensenKernel_zero_ge {A y : ℝ} (hA : 1 ≤ A) (hy : 0 ≤ y) :
    A - 1 - y * Real.log A ≤ ∫ u in (0 : ℝ)..A, jensenKernel A u y := by
  have hshift : ∫ u in (0 : ℝ)..A, jensenKernel A u y =
      ∫ v in y..A + y, jensenKernel A v 0 := by
    have := intervalIntegral.integral_comp_add_right (fun v ↦ jensenKernel A v 0) y
      (a := 0) (b := A)
    rw [zero_add] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith)] at hu
    simp only [jensenKernel, add_zero, abs_of_nonneg hu.1, abs_of_nonneg (add_nonneg hu.1 hy)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_jensenKernel (A := A) (y := 0) 0 y)
    (intervalIntegrable_jensenKernel y (A + y))
  have hmono : ∫ v in (0 : ℝ)..A, jensenKernel A v 0 ≤ ∫ v in (0 : ℝ)..A + y, jensenKernel A v 0 :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Eventually.of_forall fun v ↦ jensenKernel_nonneg A v 0) (intervalIntegrable_jensenKernel _ _)
  have hle : ∫ v in (0 : ℝ)..y, jensenKernel A v 0 ≤ ∫ _ in (0 : ℝ)..y, Real.log A :=
    intervalIntegral.integral_mono_on hy (intervalIntegrable_jensenKernel _ _)
      intervalIntegrable_const
      fun v _ ↦ jensenKernel_le_log hA v 0
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  rw [integral_jensenKernel_zero hA] at hmono
  rw [hshift]
  linarith

/-- **The averaged kernel** (p. 405):
`∫ k_A(c − x, y) dx = ∫_1^A 2(s − y)⁺ ds/s ≥ 2(A − 1) − 2y log A`
over any interval containing `[c − A, c + A]`. -/
theorem integral_jensenKernel_ge {A y : ℝ} (hA : 1 ≤ A) (hy : 0 ≤ y) {a b c : ℝ}
    (ha : a ≤ c - A) (hb : c + A ≤ b) :
    2 * (A - 1) - 2 * y * Real.log A ≤ ∫ x in a..b, jensenKernel A (c - x) y := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ jensenKernel A u y)]
  have hmono : ∫ u in -A..A, jensenKernel A u y ≤ ∫ u in c - b..c - a, jensenKernel A u y :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun v ↦ jensenKernel_nonneg A v y) (intervalIntegrable_jensenKernel _ _)
  have hneg : ∫ u in -A..0, jensenKernel A u y = ∫ u in (0 : ℝ)..A, jensenKernel A u y := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := A) (fun u ↦ jensenKernel A u y)
    rw [neg_zero] at this
    rw [← this]
    simp [jensenKernel, abs_neg]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_jensenKernel (A := A) (y := y) (-A) 0) (intervalIntegrable_jensenKernel 0 A)
  have h0 := integral_jensenKernel_zero_ge hA hy
  linarith

/-! ## Jensen's formula -/

/-- `Im(x + Ae^{iθ}) = A sin θ` for a real centre `x`. -/
theorem circleMap_ofReal_im (x A θ : ℝ) : (circleMap (x : ℂ) A θ).im = A * Real.sin θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_im]

/-- `∫_0^{2π} |sin θ| dθ = 4`. -/
theorem integral_abs_sin_two_pi : ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.sin θ| = 4 := by
  have hc : Continuous fun θ : ℝ ↦ |Real.sin θ| := Real.continuous_sin.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have h2 : ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| =
      ∫ θ in Real.pi..2 * Real.pi, Real.sin (θ - Real.pi) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have : 0 ≤ Real.sin (θ - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    simp only [Real.sin_sub_pi] at this ⊢
    exact abs_of_nonpos (by linarith)
  rw [h1, h2, intervalIntegral.integral_comp_sub_right (fun θ ↦ Real.sin θ), integral_sin,
    integral_sin]
  have : 2 * Real.pi - Real.pi = Real.pi := by ring
  simp [this]
  norm_num

/-- `(1/2π) ∫_0^{2π} |Im(x + Ae^{iθ})| dθ = 2A/π`. -/
theorem circleAverage_abs_im (x : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    Real.circleAverage (fun z : ℂ ↦ |z.im|) (x : ℂ) A = 2 * A / Real.pi := by
  rw [Real.circleAverage_def]
  simp only [circleMap_ofReal_im, abs_mul, abs_of_nonneg hA, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_two_pi]
  field_simp
  ring

/-- At a zero `u` of an entire function `f` with `f c ≠ 0`, the divisor of `f` on a closed ball
containing `u` is `≥ 1`. -/
theorem one_le_divisor_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} (hfc : f c ≠ 0)
    (hfu : f u = 0) {U : Set ℂ} (hU : AnalyticOnNhd ℂ f U) (hu : u ∈ U) :
    1 ≤ MeromorphicOn.divisor f U u := by
  have han : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have hc0 : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).analyticOrderAt_eq_zero.mpr hfc]; simp
  have htop : analyticOrderAt f u ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c) (mem_univ u) hc0
  have hzero : analyticOrderAt f u ≠ 0 := by
    rw [Ne, analyticOrderAt_eq_zero]; simp [hf.analyticAt u, hfu]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hU hu, ← hn]
  rw [← hn] at hzero
  have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hzero)
  simpa using this

/-- **Jensen's inequality for a finite set of zeros** (from Mathlib's
`AnalyticOnNhd.circleAverage_log_norm`; each zero has divisor `≥ 1`, all terms are `≥ 0`). -/
theorem sum_log_div_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {A : ℝ} (hA : 0 < A) (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖c - u‖ ≤ A) :
    ∑ u ∈ Z, Real.log (A / ‖c - u‖) ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) c A - Real.log ‖f c‖ := by
  have hfa : AnalyticOnNhd ℂ f (closedBall c |A|) := fun z _ ↦ hf.analyticAt z
  rw [hfa.circleAverage_log_norm hfc, add_sub_cancel_right]
  set d := MeromorphicOn.divisor f (closedBall c |A|)
  set g : ℂ → ℝ := fun u ↦ (d u : ℝ) * Real.log (A * ‖c - u‖⁻¹) with hg
  have hfin : (Function.support d).Finite := d.finiteSupport (isCompact_closedBall c |A|)
  have hsupp : Function.support g ⊆ ↑(Z ∪ hfin.toFinset) := by
    intro u hu
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro hdu
    exact hu (by simp [g, hdu])
  rw [finsum_eq_sum_of_support_subset g hsupp]
  have hg0 : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ closedBall c |A|
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa u) ?_
      rcases eq_or_ne u c with rfl | huc
      · simp
      · rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub, abs_of_pos hA] at hu
        have hpos : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huc.symm)
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
        exact hu
    · simp [g, d, hu]
  calc ∑ u ∈ Z, Real.log (A / ‖c - u‖) ≤ ∑ u ∈ Z, g u := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        obtain ⟨hfu, hcu⟩ := hZ u hu
        have huc : u ≠ c := fun h ↦ hfc (h ▸ hfu)
        have hpos : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huc.symm)
        have hlog : 0 ≤ Real.log (A / ‖c - u‖) :=
          Real.log_nonneg (by rw [le_div_iff₀ hpos, one_mul]; exact hcu)
        have hmem : u ∈ closedBall c |A| := by
          rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub, abs_of_pos hA]; exact hcu
        have hd : (1 : ℝ) ≤ d u := by
          exact_mod_cast one_le_divisor_of_eq_zero hf hfc hfu hfa hmem
        simp only [g, ← div_eq_mul_inv]
        nlinarith
    _ ≤ ∑ u ∈ Z ∪ hfin.toFinset, g u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ ↦ hg0 u

/-- `circleAverage log|f| ≤ log M + 2τA/π` on circles centred on `ℝ`, for `f ∈ 𝓑_τ` with
`|f| ≤ M` on `ℝ` (Phragmén–Lindelöf and `circleAverage_abs_im`). -/
theorem MemBernstein.circleAverage_log_norm_le {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f)
    (hτ : 0 ≤ τ) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ y : ℝ, ‖f y‖ ≤ M) (x : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) (x : ℂ) A ≤ Real.log M + 2 * τ * A / Real.pi := by
  have hfa : AnalyticOnNhd ℂ f (sphere (x : ℂ) |A|) := fun z _ ↦ hf.1.analyticAt z
  have hint1 : CircleIntegrable (fun z ↦ Real.log ‖f z‖) (x : ℂ) A :=
    hfa.meromorphicOn.circleIntegrable_log_norm
  have hcont : Continuous fun z : ℂ ↦ |z.im| := continuous_im.abs
  have : CircleIntegrable (fun z : ℂ ↦ |z.im|) (x : ℂ) A :=
    hcont.continuousOn.circleIntegrable'
  have hint3 : CircleIntegrable (fun z : ℂ ↦ τ • |z.im|) (x : ℂ) A :=
    (continuous_const.mul hcont).continuousOn.circleIntegrable'
  have hint4 : CircleIntegrable (fun _ : ℂ ↦ Real.log M) (x : ℂ) A :=
    continuousOn_const.circleIntegrable'
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  calc Real.circleAverage (fun z ↦ Real.log ‖f z‖) (x : ℂ) A
      ≤ Real.circleAverage (fun z : ℂ ↦ Real.log M + τ • |z.im|) (x : ℂ) A := by
        refine Real.circleAverage_mono hint1 (hint4.add hint3) fun z _ ↦ ?_
        rw [smul_eq_mul]
        rcases eq_or_ne (f z) 0 with h0 | h0
        · rw [h0, norm_zero, Real.log_zero]; positivity
        · calc Real.log ‖f z‖ ≤ Real.log (M * Real.exp (τ * |z.im|)) :=
                Real.log_le_log (norm_pos_iff.2 h0) (hf.norm_le hτ hM z)
            _ = Real.log M + τ * |z.im| := by
                rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    _ = Real.log M + 2 * τ * A / Real.pi := by
        rw [Real.circleAverage_fun_add hint4 hint3, Real.circleAverage_const,
          Real.circleAverage_fun_smul, circleAverage_abs_im x hA, smul_eq_mul]
        ring

/-- **Jensen's inequality for `𝓑_τ`** (p. 404): `Σ_{u ∈ Z} log(A/|x − u|) ≤ log M + 2τA/π` for a
finite set `Z ⊆ D̄(x, A)` of zeros of `f`, `f(x) = 1`. -/
theorem MemBernstein.sum_log_div_le {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f) (hτ : 0 ≤ τ)
    {M : ℝ} (hM : ∀ y : ℝ, ‖f y‖ ≤ M) {x : ℝ} (hfx : f x = 1) {A : ℝ} (hA : 0 < A)
    (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖(x : ℂ) - u‖ ≤ A) :
    ∑ u ∈ Z, Real.log (A / ‖(x : ℂ) - u‖) ≤ Real.log M + 2 * τ * A / Real.pi := by
  have hM1 : 1 ≤ M := by simpa [hfx] using hM x
  have h1 := sum_log_div_le_circleAverage hf.1 (c := (x : ℂ)) (by rw [hfx]; exact one_ne_zero)
    hA Z hZ
  have h2 := hf.circleAverage_log_norm_le hτ hM1 hM x hA.le
  rw [hfx, norm_one, Real.log_one, sub_zero] at h1
  exact h1.trans h2

/-! ## Adding real points: Beurling's Lemmas 1 and 2 (pp. 403–404) -/

/-- An `η`-separated set has at most `N₀ = ⌈(4/η + 1)²⌉₊` points in a disc of radius `2`. -/
theorem card_inter_ball_two_le {η : ℝ} (hη : 0 < η) {Λ : Set ℂ}
    (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) (z : ℂ) :
    ∃ hS : (Λ ∩ ball z 2).Finite, hS.toFinset.card ≤ ⌈(2 * 2 / η + 1) ^ 2⌉₊ := by
  have h1 := encard_inter_ball_le hη hsep z 2
  have h2 : ENNReal.ofReal ((2 * 2 / η + 1) ^ 2) ≤ (⌈(2 * 2 / η + 1) ^ 2⌉₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
  have h3 : (Λ ∩ ball z 2).encard ≤ (⌈(2 * 2 / η + 1) ^ 2⌉₊ : ℕ∞) := by
    have := h1.trans h2
    exact_mod_cast this
  have hS : (Λ ∩ ball z 2).Finite := finite_of_encard_le_coe h3
  refine ⟨hS, ?_⟩
  rw [hS.encard_eq_coe_toFinset_card] at h3
  exact_mod_cast h3

open scoped Classical in
/-- The candidates `c i` (`i < m`) lying within `h` of the `η`-separated set `Λ` are at most
`⌈(2·2/η + 1)²⌉` in number (each is within `h` of a point of `Λ ∩ D(x, 2)`, and the `c i` are
`2h`-separated). -/
private theorem card_filter_near_le {η : ℝ} (hη : 0 < η) {Λ : Set ℂ}
    (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) {x h : ℝ} (hh14 : h ≤ 1 / 4) {m : ℕ}
    {c : ℕ → ℝ} (hcx : ∀ i, i < m → 1 / 2 ≤ c i - x ∧ c i - x ≤ 1)
    (hcsep : ∀ i j : ℕ, i ≠ j → 2 * h ≤ |c i - c j|) :
    ((Finset.range m).filter (fun i ↦ ∃ w ∈ Λ, ‖((c i : ℝ) : ℂ) - w‖ < h)).card ≤
      ⌈(2 * 2 / η + 1) ^ 2⌉₊ := by
  classical
  set B := (Finset.range m).filter (fun i ↦ ∃ w ∈ Λ, ‖((c i : ℝ) : ℂ) - w‖ < h)
  obtain ⟨hS, hScard⟩ := card_inter_ball_two_le hη hsep (x : ℂ)
  let g : ℕ → ℂ := fun i ↦
    if hi : ∃ w ∈ Λ, ‖((c i : ℝ) : ℂ) - w‖ < h then hi.choose else 0
  have hg : ∀ i ∈ B, g i ∈ Λ ∧ ‖((c i : ℝ) : ℂ) - g i‖ < h := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    simp only [g, hi', ↓reduceDIte]
    exact hi'.choose_spec
  refine (Finset.card_le_card_of_injOn g (t := hS.toFinset) ?_ ?_).trans hScard
  · intro i hi
    have hiB := hi
    obtain ⟨hgΛ, hgc⟩ := hg i hi
    have him : i < m := Finset.mem_range.1 (Finset.mem_filter.1 hiB).1
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨hgΛ, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hcx' := hcx i him
    calc ‖g i - x‖ ≤ ‖g i - ((c i : ℝ) : ℂ)‖ + ‖((c i : ℝ) : ℂ) - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖((c i : ℝ) : ℂ) - g i‖ + |c i - x| := by
          rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ < h + 1 := by
          rw [abs_of_pos (by linarith [hcx'.1])]
          linarith [hcx'.2]
      _ ≤ 2 := by linarith
  · intro i hi j hj hij
    by_contra hne
    obtain ⟨-, hgi⟩ := hg i hi
    obtain ⟨-, hgj⟩ := hg j hj
    have : |c i - c j| < 2 * h := by
      calc |c i - c j| = ‖((c i : ℝ) : ℂ) - ((c j : ℝ) : ℂ)‖ := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖((c i : ℝ) : ℂ) - g i‖ + ‖g j - ((c j : ℝ) : ℂ)‖ := by
            rw [show g i = g j from hij]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < h + h := by rw [norm_sub_rev (g j)]; exact add_lt_add hgi hgj
        _ = 2 * h := by ring
    linarith [hcsep i j hne]

/-- **Placing the new points** (pigeonhole): `N` real points in `[x + 1/2, x + 1]`, at distance
`≥ h` from each other, from `x` and from an `η`-separated `Λ`, with `h` depending only on `η, N`. -/
theorem exists_finset_real_near {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ h : ℝ, 0 < h ∧ ∀ Λ : Set ℂ, (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) → ∀ x : ℝ,
      ∃ P : Finset ℝ, P.card = N ∧ (∀ p ∈ P, h ≤ |p - x| ∧ |p - x| ≤ 1) ∧
        (∀ p ∈ P, ∀ w ∈ Λ, h ≤ ‖(p : ℂ) - w‖) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → h ≤ |p - q| := by
  classical
  set N₀ := ⌈(2 * 2 / η + 1) ^ 2⌉₊
  set m : ℕ := N + N₀ + 1
  have hm0 : (0 : ℝ) < m := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set h : ℝ := 1 / (4 * m) with hh
  have hh0 : 0 < h := by positivity
  have hh14 : h ≤ 1 / 4 := by
    rw [hh]; gcongr; linarith
  refine ⟨h, hh0, fun Λ hsep x ↦ ?_⟩
  set c : ℕ → ℝ := fun i ↦ x + 1 / 2 + i / (2 * m) with hc
  have hcx : ∀ i, i < m → 1 / 2 ≤ c i - x ∧ c i - x ≤ 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi.le
    have h0 : 0 ≤ (i : ℝ) / (2 * m) := by positivity
    have h1 : (i : ℝ) / (2 * m) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    simp only [hc]; constructor <;> linarith
  have hcsub : ∀ i j : ℕ, c i - c j = ((i : ℝ) - j) / (2 * m) := by
    intro i j; simp only [hc]; ring
  have hcsep : ∀ i j : ℕ, i ≠ j → 1 / (2 * m) ≤ |c i - c j| := by
    intro i j hij
    rw [hcsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m)]
    gcongr
    have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rw [le_abs]
      rcases lt_or_gt_of_ne hij with h' | h'
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
        right; linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
        left; linarith
    exact this
  have h2h : 2 * h ≤ 1 / (2 * m) := by
    rw [hh]; field_simp; norm_num
  -- the bad candidates
  set B := (Finset.range m).filter (fun i ↦ ∃ w ∈ Λ, ‖((c i : ℝ) : ℂ) - w‖ < h)
  have hBcard : B.card ≤ N₀ :=
    card_filter_near_le hη hsep hh14 hcx fun i j hij ↦ h2h.trans (hcsep i j hij)
  -- the good candidates
  have hGcard : N ≤ (Finset.range m \ B).card := by
    have := Finset.le_card_sdiff B (Finset.range m)
    rw [Finset.card_range] at this
    omega
  obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hGcard
  have hcinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have := hcsep i j hne
    rw [hij, sub_self, abs_zero] at this
    have : (0 : ℝ) < 1 / (2 * m) := by positivity
    linarith
  refine ⟨P'.image c, by rw [Finset.card_image_of_injective _ hcinj, hP'card], ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    have him : i < m := Finset.mem_range.1 (Finset.mem_sdiff.1 (hP'sub hi)).1
    obtain ⟨h1, h2⟩ := hcx i him
    rw [abs_of_pos (by linarith)]
    constructor <;> linarith
  · intro p hp w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    have hiB := (Finset.mem_sdiff.1 (hP'sub hi)).2
    have him := (Finset.mem_sdiff.1 (hP'sub hi)).1
    by_contra hlt
    exact hiB (Finset.mem_filter.2 ⟨him, w, hw, not_le.1 hlt⟩)
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
    have hij : i ≠ j := fun h' ↦ hpq (h' ▸ rfl)
    linarith [hcsep i j hij]

/-- The distance of two real points, seen in `ℂ`. -/
theorem norm_ofReal_sub_ofReal (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **Iterated Lemma 1** (with Lemma 2 at each step): adding `N` real points, `h`-separated from
each other and from `Λ`, gives an interpolation constant `K'` depending only on `τ, h, K, N`. -/
theorem exists_isInterpolatingWithConst_union (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {h : ℝ}
    (hh : 0 < h) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (Λ : Set ℂ) (P : Finset ℝ), IsInterpolatingWithConst τ Λ K →
      P.card = N → (∀ p ∈ P, ∀ w ∈ Λ, h ≤ ‖(p : ℂ) - w‖) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → h ≤ |p - q|) →
      IsInterpolatingWithConst τ (Λ ∪ (fun p : ℝ ↦ (p : ℂ)) '' ↑P) K' := by
  induction N with
  | zero =>
    refine ⟨K, hK, fun Λ P hΛ hP _ _ ↦ ?_⟩
    rw [Finset.card_eq_zero.1 hP]
    simpa using hΛ
  | succ n ih =>
    obtain ⟨K₀, hK₀, hind⟩ := ih
    obtain ⟨C, hC, hCφ⟩ := hB τ hτ h hh K₀
    refine ⟨(1 + 2 * K₀) / C, by positivity, fun Λ P hΛ hP hPΛ hPP ↦ ?_⟩
    obtain ⟨p, P₀, hpP₀, rfl, hP₀⟩ := Finset.card_eq_succ.1 hP
    have h₀ := hind Λ P₀ hΛ hP₀ (fun q hq w hw ↦ hPΛ q (Finset.mem_insert_of_mem hq) w hw)
      (fun q hq q' hq' hqq' ↦
        hPP q (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq') hqq')
    have hdist : ∀ w ∈ Λ ∪ (fun p : ℝ ↦ (p : ℂ)) '' ↑P₀, h ≤ ‖(p : ℂ) - w‖ := by
      rintro w (hw | ⟨q, hq, rfl⟩)
      · exact hPΛ p (Finset.mem_insert_self _ _) w hw
      · have hpq : p ≠ q := fun h' ↦ hpP₀ (h' ▸ hq)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hPP p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq) hpq
    obtain ⟨φ, hφ, hφ0, hφ1, hφx⟩ := hCφ _ p h₀ hdist
    have := beurling_lemma1 hC hK₀ h₀ hφ hφ0 hφ1 hφx
    rwa [Finset.coe_insert, Set.image_insert_eq, Set.union_insert]

/-- **The test function** (p. 404): `f ∈ 𝓑_τ`, `f(x) = 1`, `f = 0` on `Λ` and at `N` real points
within distance `1` of `x` (not in `Λ`), `‖f‖_∞ ≤ M` with `M` independent of `Λ` and `x`. -/
theorem exists_testFn (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) {K : ℝ}
    (hK : 0 ≤ K) (N : ℕ) :
    ∃ M : ℝ, ∀ Λ : Set ℂ, IsInterpolatingWithConst τ Λ K →
      (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) → ∀ x : ℝ, (∀ w ∈ Λ, η / 2 ≤ ‖(x : ℂ) - w‖) →
      ∃ (f : ℂ → ℂ) (P : Finset ℝ), MemBernstein τ f ∧ f x = 1 ∧ (∀ y : ℝ, ‖f y‖ ≤ M) ∧
        (∀ w ∈ Λ, f w = 0) ∧ P.card = N ∧ ∀ p ∈ P, |p - x| ≤ 1 ∧ f p = 0 ∧ (p : ℂ) ∉ Λ := by
  obtain ⟨h, hh, hP⟩ := exists_finset_real_near hη N
  obtain ⟨K', -, hU⟩ := exists_isInterpolatingWithConst_union hB hτ hh hK N
  have hδ : 0 < min h (η / 2) := lt_min hh (by positivity)
  obtain ⟨C, hC, hCφ⟩ := hB τ hτ _ hδ K'
  refine ⟨1 / C, fun Λ hΛ hsep x hx ↦ ?_⟩
  obtain ⟨P, hPcard, hPx, hPΛ, hPP⟩ := hP Λ hsep x
  have hΛP := hU Λ P hΛ hPcard hPΛ hPP
  have hdist : ∀ w ∈ Λ ∪ (fun p : ℝ ↦ (p : ℂ)) '' ↑P, min h (η / 2) ≤ ‖(x : ℂ) - w‖ := by
    rintro w (hw | ⟨p, hp, rfl⟩)
    · exact (min_le_right _ _).trans (hx w hw)
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact (min_le_left _ _).trans (hPx p hp).1
  obtain ⟨φ, hφ, hφ0, hφ1, hφx⟩ := hCφ _ x hΛP hdist
  have hφx0 : φ x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hφx
    linarith
  refine ⟨fun z ↦ (φ x)⁻¹ * φ z, P, hφ.const_mul _, inv_mul_cancel₀ hφx0, fun y ↦ ?_,
    fun w hw ↦ ?_, hPcard, fun p hp ↦ ⟨(hPx p hp).2, ?_, ?_⟩⟩
  · rw [norm_mul, norm_inv]
    calc ‖φ x‖⁻¹ * ‖φ y‖ ≤ ‖φ x‖⁻¹ * 1 := by gcongr; exact hφ1 y
      _ = ‖φ x‖⁻¹ := mul_one _
      _ ≤ 1 / C := by rw [one_div]; exact inv_anti₀ hC hφx
  · simp [hφ0 w (Or.inl hw)]
  · simp [hφ0 _ (Or.inr ⟨p, hp, rfl⟩)]
  · intro hpΛ
    have := hPΛ p hp _ hpΛ
    rw [sub_self, norm_zero] at this
    linarith

/-- **Jensen's formula with the kernel** (p. 404, first two displays): for every `x ∈ ℝ` and every
finite `F ⊆ Λ`, `Σ_{λ∈F} k_A(Re λ − x, |Im λ|) + (N − 1) log A ≤ 2τA/π + log M`.  The point of `Λ`
in `D(x, η/2)` (if any) is removed before applying `exists_testFn`; it costs one `log A`. -/
theorem exists_sum_jensenKernel_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    {K : ℝ} (hK : IsInterpolatingWithConst τ Λ K) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) (N : ℕ) :
    ∃ M : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ x : ℝ, ∀ F : Finset ℂ, ↑F ⊆ Λ →
      ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| + ((N : ℝ) - 1) * Real.log A ≤
        2 * τ * A / Real.pi + Real.log M := by
  classical
  obtain ⟨M₁, hM₁⟩ := exists_testFn hB hτ hη hK.nonneg N
  obtain ⟨M₀, hM₀⟩ := exists_testFn hB hτ hη le_rfl N
  refine ⟨max M₁ M₀, fun A hA x F hF ↦ ?_⟩
  have hA0 : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  set Λ' := Λ ∩ {w : ℂ | η / 2 ≤ ‖(x : ℂ) - w‖}
  have hsep' : ∀ a ∈ Λ', ∀ b ∈ Λ', a ≠ b → η ≤ ‖a - b‖ := fun a ha b hb hab ↦
    hsep a ha.1 b hb.1 hab
  have hx' : ∀ w ∈ Λ', η / 2 ≤ ‖(x : ℂ) - w‖ := fun w hw ↦ hw.2
  -- the test function, after removing the point of `Λ` in `D(x, η/2)`
  obtain ⟨f, P, hf, hfx, hfM, hf0, hPcard, hP⟩ : ∃ (f : ℂ → ℂ) (P : Finset ℝ), MemBernstein τ f ∧
      f x = 1 ∧ (∀ y : ℝ, ‖f y‖ ≤ max M₁ M₀) ∧ (∀ w ∈ Λ', f w = 0) ∧ P.card = N ∧
      ∀ p ∈ P, |p - x| ≤ 1 ∧ f p = 0 ∧ (p : ℂ) ∉ Λ' := by
    rcases Λ'.eq_empty_or_nonempty with hE | hne
    · obtain ⟨f, P, h1, h2, h3, h4, h5, h6⟩ :=
        hM₀ Λ' (hE ▸ isInterpolatingWithConst_empty τ) hsep' x hx'
      exact ⟨f, P, h1, h2, fun y ↦ (h3 y).trans (le_max_right _ _), h4, h5, h6⟩
    · obtain ⟨f, P, h1, h2, h3, h4, h5, h6⟩ :=
        hM₁ Λ' (hK.subset inter_subset_left hne) hsep' x hx'
      exact ⟨f, P, h1, h2, fun y ↦ (h3 y).trans (le_max_left _ _), h4, h5, h6⟩
  -- Jensen on the zero set `F' ∪ P`
  set F' := (F.filter fun w ↦ η / 2 ≤ ‖(x : ℂ) - w‖).filter fun w ↦ ‖(x : ℂ) - w‖ ≤ A with hF'
  set PC := P.image fun p : ℝ ↦ (p : ℂ)
  have hF'mem : ∀ w ∈ F', w ∈ Λ' ∧ ‖(x : ℂ) - w‖ ≤ A := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
    obtain ⟨hw3, hw4⟩ := Finset.mem_filter.1 hw1
    exact ⟨⟨hF hw3, hw4⟩, hw2⟩
  have hdisj : Disjoint F' PC := by
    rw [Finset.disjoint_left]
    intro w hw hwP
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hwP
    exact (hP p hp).2.2 (hF'mem _ hw).1
  have hJ := hf.sum_log_div_le hτ.le hfM hfx hA0 (F' ∪ PC) (by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · exact ⟨hf0 u (hF'mem u hu).1, (hF'mem u hu).2⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨(hP p hp).2.1, ?_⟩
      rw [norm_ofReal_sub_ofReal, abs_sub_comm]
      exact (hP p hp).1.trans hA)
  rw [Finset.sum_union hdisj, Finset.sum_image fun p _ q _ h ↦ Complex.ofReal_injective h] at hJ
  -- each added point contributes at least `log A`
  have hPsum : (N : ℝ) * Real.log A ≤ ∑ p ∈ P, Real.log (A / ‖(x : ℂ) - (p : ℂ)‖) := by
    rw [← hPcard, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum P (fun p : ℝ ↦ Real.log (A / ‖(x : ℂ) - (p : ℂ)‖)) (Real.log A)
      fun p hp ↦ ?_
    have hpx : p ≠ x := by
      intro h'
      have := (hP p hp).2.1
      rw [h', hfx] at this
      exact one_ne_zero this
    rw [norm_ofReal_sub_ofReal, abs_sub_comm]
    have hpos : 0 < |p - x| := abs_pos.2 (sub_ne_zero.2 hpx)
    exact Real.log_le_log hA0 (by rw [le_div_iff₀ hpos]; nlinarith [(hP p hp).1])
  -- the points of `F`
  have hFsum : ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| ≤
      ∑ w ∈ F', Real.log (A / ‖(x : ℂ) - w‖) + Real.log A := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun w ↦ η / 2 ≤ ‖(x : ℂ) - w‖)]
    refine add_le_add ?_ ?_
    · rw [hF', Finset.sum_filter (fun w ↦ ‖(x : ℂ) - w‖ ≤ A)]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hw1 := (Finset.mem_filter.1 hw).2
      split_ifs with hw2
      · exact jensenKernel_le_log_div hA (by linarith) hw2
      · rw [jensenKernel_eq_zero hA0]
        calc A ≤ ‖(x : ℂ) - w‖ := (not_le.1 hw2).le
          _ ≤ |((x : ℂ) - w).re| + |((x : ℂ) - w).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |w.re - x| + |w.im| := by simp [abs_sub_comm]
    · have hcard : (F.filter fun w ↦ ¬η / 2 ≤ ‖(x : ℂ) - w‖).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        by_contra hab
        have ha' := Finset.mem_filter.1 ha
        have hb' := Finset.mem_filter.1 hb
        have h1 := hsep a (hF ha'.1) b (hF hb'.1) hab
        have h2 : ‖a - b‖ < η :=
          calc ‖a - b‖ ≤ ‖a - x‖ + ‖(x : ℂ) - b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖(x : ℂ) - a‖ + ‖(x : ℂ) - b‖ := by rw [norm_sub_rev a]
            _ < η / 2 + η / 2 := add_lt_add (not_le.1 ha'.2) (not_le.1 hb'.2)
            _ = η := by ring
        linarith
      calc ∑ w ∈ F.filter (fun w ↦ ¬η / 2 ≤ ‖(x : ℂ) - w‖), jensenKernel A (w.re - x) |w.im|
          ≤ (F.filter fun w ↦ ¬η / 2 ≤ ‖(x : ℂ) - w‖).card • Real.log A :=
            Finset.sum_le_card_nsmul _ _ _ fun w _ ↦ jensenKernel_le_log hA _ _
        _ ≤ Real.log A := by
            rw [nsmul_eq_mul]
            exact mul_le_of_le_one_left hlogA (by exact_mod_cast hcard)
  linarith

/-! ## Averaging and the estimate (1) (pp. 404–405) -/

/-- **Averaging over `x`** (the convolution with `(r + 2A)⁻¹ χ_{[t−A, t+r+A]}` and Fubini). -/
theorem sum_le_of_forall_sum_jensenKernel_le {A B t r : ℝ} (hA : 1 ≤ A) (hr : 0 < r)
    (F : Finset ℂ) (hF : ∀ w ∈ F, w ∈ rect t r A)
    (hJ : ∀ x : ℝ, ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| ≤ B) :
    ∑ w ∈ F, (2 * (A - 1) - 2 * |w.im| * Real.log A) ≤ (r + 2 * A) * B := by
  have hc : ∀ w ∈ F, Continuous fun x ↦ jensenKernel A (w.re - x) |w.im| := fun w _ ↦
    (continuous_jensenKernel A _).comp (continuous_const.sub continuous_id)
  have hint : ∀ w ∈ F, IntervalIntegrable (fun x ↦ jensenKernel A (w.re - x) |w.im|) volume
      (t - A) (t + r + A) := fun w hw ↦ (hc w hw).intervalIntegrable _ _
  calc ∑ w ∈ F, (2 * (A - 1) - 2 * |w.im| * Real.log A)
      ≤ ∑ w ∈ F, ∫ x in (t - A)..(t + r + A), jensenKernel A (w.re - x) |w.im| := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨h1, h2, -⟩ := hF w hw
        exact integral_jensenKernel_ge hA (abs_nonneg _) (by linarith) (by linarith)
    _ = ∫ x in (t - A)..(t + r + A), ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| :=
        (intervalIntegral.integral_finsetSum hint).symm
    _ ≤ ∫ _ in (t - A)..(t + r + A), B :=
        intervalIntegral.integral_mono_on (by linarith)
          ((continuous_finsetSum F hc).intervalIntegrable _ _) intervalIntegrable_const
          fun x _ ↦ hJ x
    _ = (r + 2 * A) * B := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- The Carleson condition on a finite subset of a rectangle: `Σ_F |Im λ| ≤ C(r/2 + A)`. -/
theorem sum_abs_im_le_of_subset_rect {Λ : Set ℂ} {C : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r)
    {t r A : ℝ} (hr : 0 < r) (hA : 0 < A) (F : Finset ℂ) (hF : ∀ w ∈ F, w ∈ Λ ∩ rect t r A) :
    ∑ w ∈ F, |w.im| ≤ C * (r / 2 + A) := by
  set S := Λ ∩ ball ((t + r / 2 : ℝ) : ℂ) (r / 2 + A)
  have hFS : ∀ w ∈ F, w ∈ S := by
    intro w hw
    obtain ⟨hwΛ, hw1, hw2, hw3⟩ := hF w hw
    refine ⟨hwΛ, ?_⟩
    rw [mem_ball, dist_eq_norm]
    calc ‖w - ((t + r / 2 : ℝ) : ℂ)‖ ≤ |(w - ((t + r / 2 : ℝ) : ℂ)).re| +
          |(w - ((t + r / 2 : ℝ) : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |w.re - (t + r / 2)| + |w.im| := by simp
      _ < r / 2 + A := by
          have : |w.re - (t + r / 2)| < r / 2 := by rw [abs_lt]; constructor <;> linarith
          linarith
  have h1 := hC (t + r / 2) (r / 2 + A) (by positivity)
  rw [tsum_subtype S (fun w : ℂ ↦ ENNReal.ofReal |w.im|)] at h1
  have h2 : ENNReal.ofReal (∑ w ∈ F, |w.im|) ≤ ENNReal.ofReal (C * (r / 2 + A)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ abs_nonneg _, ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    calc ∑ w ∈ F, ENNReal.ofReal |w.im|
        = ∑ w ∈ F, S.indicator (fun w : ℂ ↦ ENNReal.ofReal |w.im|) w :=
          Finset.sum_congr rfl fun w hw ↦
            (indicator_of_mem (hFS w hw) (fun w : ℂ ↦ ENNReal.ofReal |w.im|)).symm
      _ ≤ ∑' w, S.indicator (fun w : ℂ ↦ ENNReal.ofReal |w.im|) w := sum_le_tsum F
      _ ≤ _ := h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- **The counting form of (1)**: `#(Λ ∩ rect t r A) ≤ (r + 2A)(2τA/π + log M − log A)/(2(A − 1))`,
with `M` independent of `A, t, r`. -/
theorem exists_encard_inter_rect_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    (h : IsInterpolating τ Λ) :
    ∃ M : ℝ, ∀ A : ℝ, 1 < A → ∀ t r : ℝ, 0 < r →
      (Λ ∩ rect t r A).encard ≤ ENNReal.ofReal
        ((r + 2 * A) * ((2 * τ * A / Real.pi + Real.log M - Real.log A) / (2 * (A - 1)))) := by
  obtain ⟨K, -, hK⟩ := exists_isInterpolatingWithConst hτ.le h
  obtain ⟨hS, C, hC⟩ := theorem1_necessity_separated_carleson hτ Λ h
  obtain ⟨η, hη, hsep⟩ := hS.exists_pos_le_norm_sub
  set N : ℕ := ⌈(C : ℝ)⌉₊ + 2 with hN
  have hNC : (C : ℝ) + 1 ≤ (N : ℝ) - 1 := by
    rw [hN]; push_cast; linarith [Nat.le_ceil (C : ℝ)]
  obtain ⟨M, hM⟩ := exists_sum_jensenKernel_le hB hτ hK hη hsep N
  refine ⟨M, fun A hA t r hr ↦ ?_⟩
  have hA0 : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA.le
  have hfin : (Λ ∩ rect t r A).Finite := by
    have h1 := encard_inter_rect_le hη hsep t r A
    have h2 : ((Λ ∩ rect t r A).encard : ℝ≥0∞) ≠ ⊤ := (h1.trans_lt ENNReal.ofReal_lt_top).ne
    exact encard_ne_top_iff.1 (by simpa using h2)
  set F := hfin.toFinset
  have hFmem : ∀ w ∈ F, w ∈ Λ ∩ rect t r A := fun w hw ↦ hfin.mem_toFinset.1 hw
  set B := 2 * τ * A / Real.pi + Real.log M - ((N : ℝ) - 1) * Real.log A
  have hJ : ∀ x : ℝ, ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| ≤ B := by
    intro x
    have := hM A hA.le x F (fun w hw ↦ (hFmem w hw).1)
    simp only [B]
    linarith
  have havg := sum_le_of_forall_sum_jensenKernel_le hA.le hr F (fun w hw ↦ (hFmem w hw).2) hJ
  have hcar := sum_abs_im_le_of_subset_rect hC hr hA0 F hFmem
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at havg
  have hsum : ∑ w ∈ F, 2 * |w.im| * Real.log A = 2 * Real.log A * ∑ w ∈ F, |w.im| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hsum] at havg
  have key : 2 * (A - 1) * (F.card : ℝ) ≤
      (r + 2 * A) * (2 * τ * A / Real.pi + Real.log M - Real.log A) := by
    have h3 : 2 * Real.log A * ∑ w ∈ F, |w.im| ≤ 2 * Real.log A * (C * (r / 2 + A)) :=
      mul_le_mul_of_nonneg_left hcar (by positivity)
    have h4 : (r + 2 * A) * (B + C * Real.log A) ≤
        (r + 2 * A) * (2 * τ * A / Real.pi + Real.log M - Real.log A) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [B]
      nlinarith
    nlinarith
  rw [hfin.encard_eq_coe_toFinset_card]
  simp only [ENat.toENNReal_coe]
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', le_div_iff₀ (by linarith)]
  linarith

/-- The elementary inequality behind (1): `β_A ≤ τ/π − (log A)/(4A)` once `log A ≥ 2c₀`. -/
theorem density_bound_le {p m A : ℝ} (hA : 2 ≤ A) (hL : 2 * (2 * p + m) ≤ Real.log A) :
    (2 * p * A + m - Real.log A) / (2 * (A - 1)) ≤ p - Real.log A / (4 * A) := by
  have hA1 : 0 < A - 1 := by linarith
  have : 0 < A := by linarith
  have hL0 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ (by positivity)]
  have hq : Real.log A / (4 * A) * (2 * (A - 1)) = Real.log A / 2 - Real.log A / (2 * A) := by
    field_simp
    ring
  have hq0 : 0 ≤ Real.log A / (2 * A) := by positivity
  nlinarith

/-- **Estimate (1)** (p. 403), with `C = 1/4`: `D⁺(Λ ∩ S_A) ≤ τ/π − (log A)/(4A)` for wide strips.
-/
theorem exists_upperDensity_inter_strip_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ)
    {Λ : Set ℂ} (h : IsInterpolating τ Λ) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      upperDensity (Λ ∩ {z : ℂ | |z.im| < A}) ≤
        ENNReal.ofReal (τ / Real.pi - Real.log A / (4 * A)) := by
  obtain ⟨M, hM⟩ := exists_encard_inter_rect_le hB hτ h
  set c₀ := 2 * (τ / Real.pi) + Real.log M
  refine ⟨max 2 (Real.exp (2 * c₀)), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun A hA ↦ ?_⟩
  have hA2 : 2 ≤ A := (le_max_left _ _).trans hA
  have hA0 : 0 < A := by linarith
  have hL : 2 * c₀ ≤ Real.log A :=
    (Real.le_log_iff_exp_le hA0).2 ((le_max_right _ _).trans hA)
  set β := (2 * τ * A / Real.pi + Real.log M - Real.log A) / (2 * (A - 1)) with hβ
  have hβle : β ≤ τ / Real.pi - Real.log A / (4 * A) := by
    have := density_bound_le (p := τ / Real.pi) (m := Real.log M) hA2 hL
    rw [hβ]
    convert this using 3
    ring
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hβle)
  refine iSup_le fun A' ↦ limsup_div_le_of_le (β := 2 * A * β) fun r hr ↦ iSup_le fun t ↦ ?_
  calc (((Λ ∩ {z : ℂ | |z.im| < A}) ∩ rect t r A').encard : ℝ≥0∞)
      ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞) := by
        have hsub : (Λ ∩ {z : ℂ | |z.im| < A}) ∩ rect t r A' ⊆ Λ ∩ rect t r A :=
          fun z hz ↦ ⟨hz.1.1, hz.2.1, hz.2.2.1, hz.1.2⟩
        exact_mod_cast encard_le_encard hsub
    _ ≤ _ := hM A (by linarith) t r hr
    _ = ENNReal.ofReal (β * r + 2 * A * β) := by congr 1; ring

/-- **Theorem 1, necessity of the density condition** (§2, pp. 403–405), assuming Beurling's
Lemma 2. -/
theorem theorem1_necessity_density_of_beurlingLemma2 (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ)
    (Λ : Set ℂ) (h : IsInterpolating τ Λ) : upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  obtain ⟨-, hC⟩ := theorem1_necessity_separated_carleson hτ Λ h
  obtain ⟨KC, hKC⟩ := hC.ofReal_mul_encard_le
  obtain ⟨A₀, hA₀1, hA₀⟩ := exists_upperDensity_inter_strip_le hB hτ h
  have hpi : 0 < τ / Real.pi := div_pos hτ Real.pi_pos
  -- choose `A` large
  set A := max A₀ (max (Real.exp (2 * KC + 1)) (KC / (τ / Real.pi) + 1))
  have hAA₀ : A₀ ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  have hlog : 2 * KC < Real.log A := by
    have : Real.exp (2 * KC + 1) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have := (Real.le_log_iff_exp_le hA0).2 this
    linarith
  have hsmall : (KC : ℝ) / (2 * A) < τ / Real.pi := by
    have h1 : KC / (τ / Real.pi) + 1 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (KC : ℝ) < τ / Real.pi * A := by
      have := (div_lt_iff₀' hpi).1 (show (KC : ℝ) / (τ / Real.pi) < A by linarith)
      linarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hsplit : Λ = (Λ ∩ {z : ℂ | |z.im| < A}) ∪ (Λ \ {z : ℂ | |z.im| < A}) :=
    (Set.inter_union_sdiff Λ _).symm
  calc upperDensity Λ ≤ upperDensity (Λ ∩ {z : ℂ | |z.im| < A}) +
        upperDensity (Λ \ {z : ℂ | |z.im| < A}) := by
          conv_lhs => rw [hsplit]
          exact upperDensity_union_le _ _
    _ ≤ ENNReal.ofReal (τ / Real.pi - Real.log A / (4 * A)) + ENNReal.ofReal (KC / (2 * A)) :=
          add_le_add (hA₀ A hAA₀) (upperDensity_diff_strip_le hKC hA0)
    _ < ENNReal.ofReal (τ / Real.pi) := by
          have hlt : (KC : ℝ) / (2 * A) < Real.log A / (4 * A) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
          rcases le_or_gt 0 (τ / Real.pi - Real.log A / (4 * A)) with h0 | h0
          · rw [← ENNReal.ofReal_add h0 (by positivity)]
            exact (ENNReal.ofReal_lt_ofReal_iff hpi).2 (by linarith)
          · rw [ENNReal.ofReal_of_nonpos h0.le, zero_add]
            exact (ENNReal.ofReal_lt_ofReal_iff hpi).2 hsmall

end OCS
