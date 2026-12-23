/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Sufficiency.HAAux

/-!
# M13 (Sufficiency) — the perturbed zeros: near/far bookkeeping

See `blueprint/M13_HA.md`, Lemma 1.9.  For `γ_j = multBary m j` and `γ̃_j = γ_j + iδ(γ_j)`
(`|δ| ≤ ½`), and `z` off both sets,
`Σ_j (log|z − γ̃_j| − log|z − γ_j|) = log min(1, dist(z, Γ̃)) − log min(1, dist(z, Γ)) + O(1)`
uniformly in `z` (`exists_abs_tsum_log_norm_sub_le`).

* *Far terms* (`|j − k| > M`, `k = multIdx m (Re z)`, or `|Im z| ≥ 3`):
  `|log|z − γ̃| − log|z − γ|| ≤ (¼ + |y|)/|z − γ|²`, and `|Re z − γ_j| ≥ (g/2)|j − k|`
  (`g = a/b²`), so their sum is bounded (`arctan` bound).
* *Near terms* (`|j − k| ≤ M`, `|Im z| < 3`): the point of the window nearest to `z` realises
  `min(1, dist(z, Γ))` (the points outside the window are at distance `≥ 1`), the other window
  points are at distance `≥ g/2` (separation), and all are within a bounded distance, so
  `Σ_{near} log|z − γ_j| = log min(1, dist(z, Γ)) + O(1)`, and the same for `Γ̃`
  (`abs_sum_log_norm_sub_log_min_infDist_le`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Geometry of `Γ` -/

section Geometry

variable {m : ℝ → ℝ} {a b : ℝ}

private theorem multSep_pos (hw : IsMultWeight m a b) : 0 < a / b ^ 2 := by
  have ha := hw.pos
  have hb : 0 < b := ha.trans_le hw.le_b
  positivity

/-- `γ_{j+n} − γ_j ≥ n a/b²`. -/
private theorem nat_mul_le_multBary_add_sub (hw : IsMultWeight m a b) (j : ℤ) (n : ℕ) :
    (n : ℝ) * (a / b ^ 2) ≤ multBary m (j + n) - multBary m j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := multBary_sub_ge hw (j := j + n) (k := j + ((n + 1 : ℕ) : ℤ)) (by push_cast; linarith)
    push_cast at h ih ⊢
    linarith

/-- `γ_j − γ_i ≥ (j − i) a/b²` for `i ≤ j`. -/
private theorem multBary_sub_ge_mul (hw : IsMultWeight m a b) {i j : ℤ} (hij : i ≤ j) :
    ((j - i : ℤ) : ℝ) * (a / b ^ 2) ≤ multBary m j - multBary m i := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
  have := nat_mul_le_multBary_add_sub hw i n
  rw [show i + (n : ℤ) = j by omega] at this
  rw [hn, Int.cast_natCast]
  exact this

/-- `|γ_i − γ_j| ≥ a/b²` for `i ≠ j`. -/
private theorem le_abs_multBary_sub (hw : IsMultWeight m a b) {i j : ℤ} (hij : i ≠ j) :
    a / b ^ 2 ≤ |multBary m i - multBary m j| := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [abs_sub_comm]; exact (multBary_sub_ge hw h).trans (le_abs_self _)
  · exact (multBary_sub_ge hw h).trans (le_abs_self _)

/-- **Far barycentres**: `|x − γ_j| ≥ (a/b²)/2 · |j − k|`, `k = multIdx m x`. -/
private theorem abs_sub_multBary_ge (hw : IsMultWeight m a b) (x : ℝ) (j : ℤ) :
    a / b ^ 2 / 2 * |((j - multIdx m x : ℤ) : ℝ)| ≤ |x - multBary m j| := by
  set k := multIdx m x with hk
  have hg := multSep_pos hw
  have hhalf : a / (2 * b ^ 2) = a / b ^ 2 / 2 := by ring
  obtain ⟨hk1, hk2⟩ := multIdx_mem hw x
  rw [← hk] at hk1 hk2
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · have hn : (0 : ℝ) ≤ ((k - 1 - j : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ k - 1 - j)
    have h1 := multBary_sub_ge_mul hw (show j ≤ k - 1 by omega)
    have h2 := (multBary_mem hw (k - 1)).2
    rw [sub_add_cancel, hhalf] at h2
    have habs : |((j - k : ℤ) : ℝ)| = ((k - 1 - j : ℤ) : ℝ) + 1 := by
      rw [show ((j - k : ℤ) : ℝ) = -(((k - 1 - j : ℤ) : ℝ) + 1) by push_cast; ring, abs_neg,
        abs_of_nonneg (by linarith)]
    rw [habs]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_nonneg hn hg.le]
  · simp
  · have hn : (0 : ℝ) ≤ ((j - (k + 1) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ j - (k + 1))
    have h1 := multBary_sub_ge_mul hw (show k + 1 ≤ j by omega)
    have h2 := (multBary_mem hw (k + 1)).1
    rw [hhalf] at h2
    have habs : |((j - k : ℤ) : ℝ)| = ((j - (k + 1) : ℤ) : ℝ) + 1 := by
      rw [show ((j - k : ℤ) : ℝ) = ((j - (k + 1) : ℤ) : ℝ) + 1 by push_cast; ring,
        abs_of_nonneg (by linarith)]
    rw [habs, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_nonneg hn hg.le]

/-- `x_l − x_i ≤ (l − i)/a` for `i ≤ l`. -/
private theorem multPt_sub_le (hw : IsMultWeight m a b) {i l : ℤ} (hil : i ≤ l) :
    multPt m l - multPt m i ≤ ((l - i : ℤ) : ℝ) / a := by
  have hmono := (strictMono_multPt hw).monotone hil
  have h := (multPrim_sub_bounds hw hmono).1
  rw [multPrim_multPt hw, multPrim_multPt hw] at h
  rw [le_div_iff₀ hw.pos]
  push_cast
  linarith

/-- **Near barycentres**: `|x − γ_j| ≤ (|j − k| + 1)/a`, `k = multIdx m x`. -/
private theorem abs_sub_multBary_le (hw : IsMultWeight m a b) (x : ℝ) (j : ℤ) :
    |x - multBary m j| ≤ (|((j - multIdx m x : ℤ) : ℝ)| + 1) / a := by
  set k := multIdx m x with hk
  obtain ⟨hk1, hk2⟩ := multIdx_mem hw x
  rw [← hk] at hk1 hk2
  have hb := hw.pos.trans_le hw.le_b
  have hg0 : 0 ≤ a / (2 * b ^ 2) := by have := hw.pos; positivity
  obtain ⟨hj1, hj2⟩ := multBary_mem hw j
  have hmono := (strictMono_multPt hw).monotone
  rcases le_or_gt j k with hjk | hjk
  · have e1 := hmono (show j + 1 ≤ k + 1 by omega)
    have e2 := hmono hjk
    have e3 := multPt_sub_le hw (show j ≤ k + 1 by omega)
    have habs : |((j - k : ℤ) : ℝ)| + 1 = ((k + 1 - j : ℤ) : ℝ) := by
      rw [abs_of_nonpos (by exact_mod_cast (by omega : j - k ≤ 0))]; push_cast; ring
    rw [habs, abs_sub_le_iff]
    constructor <;> linarith
  · have e1 := hmono (show k + 1 ≤ j + 1 by omega)
    have e2 := hmono hjk.le
    have e3 := multPt_sub_le hw (show k ≤ j + 1 by omega)
    have habs : |((j - k : ℤ) : ℝ)| + 1 = ((j + 1 - k : ℤ) : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ j - k))]; push_cast; ring
    rw [habs, abs_sub_le_iff]
    constructor <;> linarith

end Geometry

/-! ## One far term -/

/-- `|log(1 + u)| ≤ 2|u|` for `|u| ≤ ½`. -/
private theorem abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu' := abs_le.mp hu
  have hpos : 0 < 1 + u := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : -(2 * |u|) ≤ 1 - (1 + u)⁻¹ := by
    have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    rw [this, le_div_iff₀ hpos]
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_neg h]; nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self u]

private theorem norm_sub_ofReal_sq (z : ℂ) (γ : ℝ) :
    ‖z - (γ : ℂ)‖ ^ 2 = (z.re - γ) ^ 2 + z.im ^ 2 := by
  rw [norm_sub_sq_eq]
  simp

private theorem norm_sub_perturb_sq (z : ℂ) (γ d : ℝ) :
    ‖z - ((γ : ℂ) + (d : ℂ) * I)‖ ^ 2 = (z.re - γ) ^ 2 + (z.im - d) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
  ring

private theorem abs_re_sub_le_norm_sub_perturb (z : ℂ) (γ d : ℝ) :
    |z.re - γ| ≤ ‖z - ((γ : ℂ) + (d : ℂ) * I)‖ := by
  have := Complex.abs_re_le_norm (z - ((γ : ℂ) + (d : ℂ) * I))
  simpa using this

/-- **One far term**: if `|z − γ|² ≥ ½ + 2|Im z|` and `|d| ≤ ½`, then
`|log|z − (γ + id)| − log|z − γ|| ≤ (¼ + |Im z|)/|z − γ|²`. -/
private theorem abs_log_norm_sub_perturb_le {z : ℂ} {γ d : ℝ} (hd : |d| ≤ 1 / 2)
    (hfar : 1 / 2 + 2 * |z.im| ≤ ‖z - (γ : ℂ)‖ ^ 2) :
    |Real.log ‖z - ((γ : ℂ) + (d : ℂ) * I)‖ - Real.log ‖z - (γ : ℂ)‖| ≤
      (1 / 4 + |z.im|) / ‖z - (γ : ℂ)‖ ^ 2 := by
  set N := ‖z - (γ : ℂ)‖ ^ 2 with hN
  have hy := abs_nonneg z.im
  have hNpos : 0 < N := by linarith
  have hsq : ‖z - ((γ : ℂ) + (d : ℂ) * I)‖ ^ 2 = N * (1 + (d ^ 2 - 2 * z.im * d) / N) := by
    rw [norm_sub_perturb_sq, hN, norm_sub_ofReal_sq, mul_add, mul_one,
      mul_div_cancel₀ _ (by rw [← norm_sub_ofReal_sq]; exact hNpos.ne')]
    ring
  set u := (d ^ 2 - 2 * z.im * d) / N with hu
  have hnum : |d ^ 2 - 2 * z.im * d| ≤ 1 / 4 + |z.im| := by
    have hd2 : d ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp hd
      nlinarith
    have hyd : |z.im * d| ≤ |z.im| / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg d]
    have := abs_le.mp hyd
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg d]
  have hu_le : |u| ≤ (1 / 4 + |z.im|) / N := by
    rw [hu, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right hnum hNpos.le
  have hu_half : |u| ≤ 1 / 2 := by
    refine hu_le.trans ?_
    rw [div_le_iff₀ hNpos]; linarith
  have h1u : 0 < 1 + u := by linarith [(abs_le.mp hu_half).1]
  have : ‖z - (γ : ℂ)‖ ≠ 0 := by
    intro h; rw [hN, h] at hNpos; norm_num at hNpos
  have : 0 < ‖z - ((γ : ℂ) + (d : ℂ) * I)‖ := by
    rcases (norm_nonneg (z - ((γ : ℂ) + (d : ℂ) * I))).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ‖z - ((γ : ℂ) + (d : ℂ) * I)‖ ^ 2 = 0 := by rw [← h]; ring
      rw [hsq] at this
      have := mul_pos hNpos h1u
      linarith
  have key : Real.log ‖z - ((γ : ℂ) + (d : ℂ) * I)‖ - Real.log ‖z - (γ : ℂ)‖ =
      Real.log (1 + u) / 2 := by
    have e1 : Real.log (‖z - ((γ : ℂ) + (d : ℂ) * I)‖ ^ 2) =
        2 * Real.log ‖z - ((γ : ℂ) + (d : ℂ) * I)‖ := by
      rw [Real.log_pow]; norm_num
    have e2 : Real.log N = 2 * Real.log ‖z - (γ : ℂ)‖ := by
      rw [hN, Real.log_pow]; norm_num
    rw [hsq, Real.log_mul hNpos.ne' h1u.ne', e2] at e1
    linarith
  rw [key, abs_div, abs_two]
  have := abs_log_one_add_le hu_half
  linarith

/-! ## The bound for the far terms -/

/-- `Σ_{n ≥ 1} c s/(c²n² + s²) ≤ π/2`, also for `s = 0`. -/
private theorem summable_tsum_arctan_family {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    Summable (fun n : ℕ ↦ c * s / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + s ^ 2)) ∧
      ∑' n : ℕ, c * s / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + s ^ 2) ≤ Real.pi / 2 := by
  rcases hs.lt_or_eq with hs | hs
  · exact tsum_mul_div_sq_add_sq_le hc hs
  · subst hs
    simp only [mul_zero, zero_div, summable_zero, tsum_zero, true_and]
    exact (div_pos Real.pi_pos two_pos).le

/-- The far-term majorant on `ℕ`:
`Σ_{n ≥ 0} (¼ + |y|)/(c²(n+1)² + y²) ≤ π/(4c²) + π/(2c)`. -/
private theorem summable_tsum_farNat {c : ℝ} (hc : 0 < c) (y : ℝ) :
    Summable (fun n : ℕ ↦ (1 / 4 + |y|) / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2)) ∧
      ∑' n : ℕ, (1 / 4 + |y|) / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2) ≤
        1 / (2 * c ^ 2) * (Real.pi / 2) + 1 / c * (Real.pi / 2) := by
  obtain ⟨hs1, ht1⟩ := summable_tsum_arctan_family (c := 1) (s := 1) one_pos zero_le_one
  obtain ⟨hs2, ht2⟩ := summable_tsum_arctan_family hc (abs_nonneg y)
  set f1 := fun n : ℕ ↦ (1 : ℝ) * 1 / (1 ^ 2 * ((n : ℝ) + 1) ^ 2 + 1 ^ 2)
  set f2 := fun n : ℕ ↦ c * |y| / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + |y| ^ 2)
  have hle : ∀ n : ℕ, (1 / 4 + |y|) / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2) ≤
      1 / (2 * c ^ 2) * f1 n + 1 / c * f2 n := by
    intro n
    have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    simp only [f1, f2, one_pow, one_mul, mul_one, hy2]
    rw [add_div]
    gcongr ?_ + ?_
    · rw [div_le_iff₀ (by positivity)]
      rw [show 1 / (2 * c ^ 2) * (1 / (((n : ℝ) + 1) ^ 2 + 1)) *
          (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2) =
          (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2) / (2 * c ^ 2 * (((n : ℝ) + 1) ^ 2 + 1)) by
        field_simp]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg y, sq_nonneg c, mul_pos hc hc]
    · rw [show 1 / c * (c * |y| / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2)) =
          |y| / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2) by field_simp]
  have hnn : ∀ n : ℕ, 0 ≤ (1 / 4 + |y|) / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2) :=
    fun n ↦ by positivity
  have hsB : Summable fun n ↦ 1 / (2 * c ^ 2) * f1 n + 1 / c * f2 n :=
    (hs1.mul_left _).add (hs2.mul_left _)
  have hs : Summable fun n : ℕ ↦ (1 / 4 + |y|) / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2) :=
    Summable.of_nonneg_of_le hnn hle hsB
  refine ⟨hs, ?_⟩
  calc ∑' n : ℕ, (1 / 4 + |y|) / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2)
      ≤ ∑' n, (1 / (2 * c ^ 2) * f1 n + 1 / c * f2 n) := hs.tsum_le_tsum hle hsB
    _ = 1 / (2 * c ^ 2) * ∑' n, f1 n + 1 / c * ∑' n, f2 n := by
        rw [(hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
    _ ≤ 1 / (2 * c ^ 2) * (Real.pi / 2) + 1 / c * (Real.pi / 2) := by
        gcongr

/-- The far-term majorant on `ℤ` (`0` at `n = 0`). -/
private def farBound (c y : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else (1 / 4 + |y|) / (c ^ 2 * (n : ℝ) ^ 2 + y ^ 2)

private theorem farBound_nonneg (c y : ℝ) (n : ℤ) : 0 ≤ farBound c y n := by
  unfold farBound; split_ifs <;> positivity

private theorem summable_tsum_farBound {c : ℝ} (hc : 0 < c) (y : ℝ) :
    Summable (farBound c y) ∧
      ∑' n, farBound c y n ≤ 2 * (1 / (2 * c ^ 2) * (Real.pi / 2) + 1 / c * (Real.pi / 2)) := by
  obtain ⟨hs, ht⟩ := summable_tsum_farNat hc y
  set h := fun n : ℕ ↦ (1 / 4 + |y|) / (c ^ 2 * ((n : ℝ) + 1) ^ 2 + y ^ 2)
  have hneg : (fun n : ℕ ↦ farBound c y (-(n + 1))) = h := by
    funext n
    simp only [farBound, h]
    split_ifs with h0
    · omega
    · push_cast; ring_nf
  have hpos1 : (fun n : ℕ ↦ farBound c y ((n : ℤ) + 1)) = h := by
    funext n
    simp only [farBound, h]
    split_ifs with h0
    · omega
    · push_cast; ring_nf
  have hsp : Summable fun n : ℕ ↦ farBound c y n := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [hpos1]; exact hs
  have hsn : Summable fun n : ℕ ↦ farBound c y (-(n + 1)) := by rw [hneg]; exact hs
  refine ⟨Summable.of_nat_of_neg_add_one hsp hsn, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hsp hsn, hsp.tsum_eq_zero_add, hneg]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [hpos1]
  have h0 : farBound c y ((0 : ℕ) : ℤ) = 0 := by simp [farBound]
  rw [h0, zero_add]
  linarith

/-- The shifted majorant `j ↦ farBound c y (j − k)`. -/
private theorem summable_tsum_farBound_shift {c : ℝ} (hc : 0 < c) (y : ℝ) (k : ℤ) :
    Summable (fun j : ℤ ↦ farBound c y (j - k)) ∧
      ∑' j : ℤ, farBound c y (j - k) ≤
        2 * (1 / (2 * c ^ 2) * (Real.pi / 2) + 1 / c * (Real.pi / 2)) := by
  obtain ⟨hFs, hFt⟩ := summable_tsum_farBound hc y
  have e1 : (fun j : ℤ ↦ farBound c y (j - k)) = farBound c y ∘ (Equiv.subRight k) := rfl
  refine ⟨?_, ?_⟩
  · rw [e1]; exact (Equiv.subRight k).summable_iff.mpr hFs
  · have := (Equiv.subRight k).tsum_eq (farBound c y)
    rw [← this] at hFt
    exact hFt

/-! ## The near terms -/

/-- **Near terms** (generic): for a `g`-separated family `p`, a window `W` outside of which
`|z − p_j| ≥ 1` and inside of which `|z − p_j| ≤ C`,
`Σ_{j ∈ W} log|z − p_j| = log min(1, dist(z, p(ℤ))) + O(1)`. -/
private theorem abs_sum_log_norm_sub_log_min_infDist_le {p : ℤ → ℂ} {g C : ℝ} (hg : 0 < g)
    (hC : 1 ≤ C) (hsep : ∀ i j, i ≠ j → g ≤ ‖p i - p j‖) {W : Finset ℤ} (hW : W.Nonempty)
    {z : ℂ} (hz : ∀ j, z ≠ p j) (hnear : ∀ j ∈ W, ‖z - p j‖ ≤ C)
    (hfar : ∀ j ∉ W, 1 ≤ ‖z - p j‖) :
    |∑ j ∈ W, Real.log ‖z - p j‖ - Real.log (min 1 (infDist z (range p)))| ≤
      W.card * (Real.log C + |Real.log (g / 2)|) := by
  obtain ⟨j₀, hj₀W, hmin⟩ := W.exists_min_image (fun j ↦ ‖z - p j‖) hW
  set r₀ := ‖z - p j₀‖ with hr₀
  have hr₀pos : 0 < r₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz j₀))
  have hr₀C : r₀ ≤ C := hnear j₀ hj₀W
  have hD : min 1 (infDist z (range p)) = min 1 r₀ := by
    have h1 : infDist z (range p) ≤ r₀ := by
      rw [hr₀, ← dist_eq_norm]; exact infDist_le_dist_of_mem (mem_range_self j₀)
    have h2 : min 1 r₀ ≤ infDist z (range p) := by
      rw [le_infDist (range_nonempty p)]
      rintro _ ⟨j, rfl⟩
      rw [dist_eq_norm]
      by_cases hj : j ∈ W
      · exact (min_le_right _ _).trans (hmin j hj)
      · exact (min_le_left _ _).trans (hfar j hj)
    exact le_antisymm (min_le_min_left _ h1) (le_min (min_le_left _ _) h2)
  rw [hD, ← Finset.add_sum_erase W _ hj₀W]
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  set L := Real.log C + |Real.log (g / 2)| with hL
  have hterm : ∀ j ∈ W.erase j₀, |Real.log ‖z - p j‖| ≤ L := by
    intro j hj
    obtain ⟨hjj₀, hjW⟩ := Finset.mem_erase.mp hj
    have hlow : g / 2 ≤ ‖z - p j‖ := by
      have h1 := hsep j j₀ hjj₀
      have h2 : ‖p j - p j₀‖ ≤ ‖z - p j‖ + ‖z - p j₀‖ := by
        calc ‖p j - p j₀‖ = ‖(z - p j₀) - (z - p j)‖ := by congr 1; ring
          _ ≤ ‖z - p j₀‖ + ‖z - p j‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      have h3 := hmin j hjW
      linarith
    have hup := hnear j hjW
    have hpos : 0 < ‖z - p j‖ := by linarith
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by positivity) hlow
      have := neg_abs_le (Real.log (g / 2))
      linarith
    · have := Real.log_le_log hpos hup
      linarith [abs_nonneg (Real.log (g / 2))]
  have hsum : |∑ j ∈ W.erase j₀, Real.log ‖z - p j‖| ≤ (W.card - 1 : ℝ) * L := by
    calc |∑ j ∈ W.erase j₀, Real.log ‖z - p j‖|
        ≤ ∑ j ∈ W.erase j₀, |Real.log ‖z - p j‖| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ W.erase j₀, L := Finset.sum_le_sum hterm
      _ = (W.card - 1 : ℝ) * L := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hj₀W, nsmul_eq_mul,
            Nat.cast_sub (Finset.card_pos.mpr hW)]
          simp
  have hself : |Real.log r₀ - Real.log (min 1 r₀)| ≤ Real.log C := by
    rcases le_or_gt r₀ 1 with h | h
    · rw [min_eq_right h, sub_self, abs_zero]; exact hlogC
    · rw [min_eq_left h.le, Real.log_one, sub_zero, abs_of_nonneg (Real.log_nonneg h.le)]
      exact Real.log_le_log hr₀pos hr₀C
  have hL0 : Real.log C ≤ L := by rw [hL]; linarith [abs_nonneg (Real.log (g / 2))]
  have : (1 : ℝ) ≤ W.card := by exact_mod_cast Finset.card_pos.mpr hW
  calc |Real.log r₀ + ∑ j ∈ W.erase j₀, Real.log ‖z - p j‖ - Real.log (min 1 r₀)|
      = |(Real.log r₀ - Real.log (min 1 r₀)) + ∑ j ∈ W.erase j₀, Real.log ‖z - p j‖| := by
        ring_nf
    _ ≤ |Real.log r₀ - Real.log (min 1 r₀)| + |∑ j ∈ W.erase j₀, Real.log ‖z - p j‖| :=
        abs_add_le _ _
    _ ≤ Real.log C + (W.card - 1 : ℝ) * L := add_le_add hself hsum
    _ ≤ W.card * L := by nlinarith

/-! ## The window `|j − k| ≤ M` -/

section Window

variable {m : ℝ → ℝ} {a b : ℝ}

private theorem card_window (k : ℤ) (M : ℕ) : (Finset.Icc (k - M) (k + M)).card = 2 * M + 1 := by
  rw [Int.card_Icc]
  omega

private theorem abs_cast_sub_le_of_mem_window {k j : ℤ} {M : ℕ}
    (hj : j ∈ Finset.Icc (k - M) (k + M)) :
    |((j - k : ℤ) : ℝ)| ≤ M := by
  rw [Finset.mem_Icc] at hj
  rw [← Int.cast_abs, ← Int.cast_natCast (R := ℝ)]
  exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩

private theorem le_abs_cast_sub_of_notMem_window {k j : ℤ} {M : ℕ}
    (hj : j ∉ Finset.Icc (k - M) (k + M)) : (M : ℝ) + 1 ≤ |((j - k : ℤ) : ℝ)| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rw [← Int.cast_abs]
  have : (M : ℤ) + 1 ≤ |j - k| := by
    rcases hj with h | h
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  exact_mod_cast this

/-- Inside the window: `|x − γ_j| ≤ (M + 1)/a`. -/
private theorem abs_sub_multBary_le_of_mem (hw : IsMultWeight m a b) (x : ℝ) {M : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (multIdx m x - M) (multIdx m x + M)) :
    |x - multBary m j| ≤ ((M : ℝ) + 1) / a := by
  refine (abs_sub_multBary_le hw x j).trans ?_
  gcongr
  · exact hw.pos.le
  · exact abs_cast_sub_le_of_mem_window hj

/-- Outside the window (`M ≥ 4b²/a`): `|x − γ_j| ≥ 2`. -/
private theorem two_le_abs_sub_multBary_of_notMem (hw : IsMultWeight m a b) (x : ℝ) {M : ℕ}
    (hM : 4 / (a / b ^ 2) ≤ M) {j : ℤ}
    (hj : j ∉ Finset.Icc (multIdx m x - M) (multIdx m x + M)) :
    2 ≤ |x - multBary m j| := by
  have hg := multSep_pos hw
  have h1 := abs_sub_multBary_ge hw x j
  have h2 := le_abs_cast_sub_of_notMem_window hj
  have h3 : 2 ≤ a / b ^ 2 / 2 * ((M : ℝ) + 1) := by
    have : 4 ≤ a / b ^ 2 * M := by rwa [div_le_iff₀' hg] at hM
    nlinarith
  calc (2 : ℝ) ≤ a / b ^ 2 / 2 * ((M : ℝ) + 1) := h3
    _ ≤ a / b ^ 2 / 2 * |((j - multIdx m x : ℤ) : ℝ)| := by gcongr
    _ ≤ _ := h1

/-- **The far terms** are bounded by `farBound`. -/
private theorem abs_log_norm_sub_le_farBound (hw : IsMultWeight m a b) {δ : ℝ → ℝ}
    (hδ : ∀ t, |δ t| ≤ 1 / 2) (z : ℂ) {M : ℕ} (hM : 4 / (a / b ^ 2) ≤ M) {j : ℤ}
    (hj : j ∉ Finset.Icc (multIdx m z.re - M) (multIdx m z.re + M)) :
    |Real.log ‖z - ((multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I)‖ -
        Real.log ‖z - (multBary m j : ℂ)‖| ≤
      farBound (a / b ^ 2 / 2) z.im (j - multIdx m z.re) := by
  have hg := multSep_pos hw
  have hx2 := two_le_abs_sub_multBary_of_notMem hw z.re hM hj
  have hge := abs_sub_multBary_ge hw z.re j
  have hjk := le_abs_cast_sub_of_notMem_window hj
  have hne : j - multIdx m z.re ≠ 0 := by
    intro h; rw [h, Int.cast_zero, abs_zero] at hjk; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  have hsq := norm_sub_ofReal_sq z (multBary m j)
  have hx4 : 4 ≤ (z.re - multBary m j) ^ 2 := by
    have := sq_abs (z.re - multBary m j); nlinarith
  have hfar : 1 / 2 + 2 * |z.im| ≤ ‖z - (multBary m j : ℂ)‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_abs z.im, sq_nonneg (|z.im| - 1)]
  refine (abs_log_norm_sub_perturb_le (hδ _) hfar).trans ?_
  unfold farBound
  simp only [hne, ↓reduceIte]
  have hc2 : (a / b ^ 2 / 2) ^ 2 * ((j - multIdx m z.re : ℤ) : ℝ) ^ 2 ≤
      (z.re - multBary m j) ^ 2 := by
    rw [← mul_pow, ← sq_abs (z.re - multBary m j), ← sq_abs (_ * _), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < a / b ^ 2 / 2)]
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hpos : 0 < (a / b ^ 2 / 2) ^ 2 * ((j - multIdx m z.re : ℤ) : ℝ) ^ 2 + z.im ^ 2 := by
    have : (0 : ℝ) < ((j - multIdx m z.re : ℤ) : ℝ) ^ 2 := by
      have : ((j - multIdx m z.re : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
      positivity
    positivity
  apply div_le_div_of_nonneg_left (by positivity) hpos
  rw [hsq]; linarith

end Window

/-! ## Assembly -/

/-- The perturbed points `γ̃_j = γ_j + iδ(γ_j)`. -/
def pertPt (m δ : ℝ → ℝ) (j : ℤ) : ℂ :=
  (multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I

/-- The difference `log|z − γ̃_j| − log|z − γ_j|`. -/
private def logDiff (m δ : ℝ → ℝ) (z : ℂ) (j : ℤ) : ℝ :=
  Real.log ‖z - pertPt m δ j‖ - Real.log ‖z - (multBary m j : ℂ)‖

section Assembly

variable {m : ℝ → ℝ} {a b : ℝ} {δ : ℝ → ℝ}

/-- The far part: `Σ_{j ∉ W} |logDiff| ≤ K_f`. -/
private theorem far_part (hw : IsMultWeight m a b) (z : ℂ) (W : Finset ℤ)
    (hW : ∀ j ∉ W, |logDiff m δ z j| ≤ farBound (a / b ^ 2 / 2) z.im (j - multIdx m z.re)) :
    Summable (fun j ↦ if j ∈ W then 0 else logDiff m δ z j) ∧
      |∑' j, (if j ∈ W then 0 else logDiff m δ z j)| ≤
        2 * (1 / (2 * (a / b ^ 2 / 2) ^ 2) * (Real.pi / 2) +
          1 / (a / b ^ 2 / 2) * (Real.pi / 2)) := by
  have hc : 0 < a / b ^ 2 / 2 := by have := multSep_pos hw; positivity
  obtain ⟨hFs', hFt'⟩ := summable_tsum_farBound_shift hc z.im (multIdx m z.re)
  have hbd : ∀ j, |(if j ∈ W then 0 else logDiff m δ z j)| ≤
      farBound (a / b ^ 2 / 2) z.im (j - multIdx m z.re) := by
    intro j
    split_ifs with hj
    · rw [abs_zero]; exact farBound_nonneg _ _ _
    · exact hW j hj
  have hs' : Summable (fun j ↦ if j ∈ W then 0 else logDiff m δ z j) :=
    Summable.of_norm_bounded hFs' (fun j ↦ by rw [Real.norm_eq_abs]; exact hbd j)
  refine ⟨hs', ?_⟩
  have h1 := hs'.tsum_le_tsum (fun j ↦ (le_abs_self _).trans (hbd j)) hFs'
  have h2 := hFs'.neg.tsum_le_tsum
    (fun j ↦ by linarith [neg_abs_le (if j ∈ W then 0 else logDiff m δ z j), hbd j]) hs'
  rw [tsum_neg] at h2
  rw [abs_le]; constructor <;> linarith

/-- The near part, far from the axis (`|Im z| ≥ 3`): every term is at most `1` and both
minima are `1`. -/
private theorem near_part_of_three_le (hδ : ∀ t, |δ t| ≤ 1 / 2) {z : ℂ}
    (hy : 3 ≤ |z.im|) (W : Finset ℤ) :
    |∑ j ∈ W, logDiff m δ z j - Real.log (min 1 (infDist z (range (pertPt m δ)))) +
        Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))| ≤ W.card := by
  have hterm : ∀ j, |logDiff m δ z j| ≤ 1 := by
    intro j
    have hsq := norm_sub_ofReal_sq z (multBary m j)
    have hfar : 1 / 2 + 2 * |z.im| ≤ ‖z - (multBary m j : ℂ)‖ ^ 2 := by
      rw [hsq]; nlinarith [sq_abs z.im, sq_nonneg (z.re - multBary m j)]
    refine (abs_log_norm_sub_perturb_le (hδ _) hfar).trans ?_
    rw [div_le_one (by linarith [abs_nonneg z.im])]
    rw [hsq]; nlinarith [sq_abs z.im, sq_nonneg (z.re - multBary m j)]
  have hq1 : min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))) = 1 := by
    refine min_eq_left ?_
    rw [le_infDist (range_nonempty _)]
    rintro _ ⟨j, rfl⟩
    rw [dist_eq_norm]
    have := Complex.abs_im_le_norm (z - (multBary m j : ℂ))
    simp only [sub_im, ofReal_im, sub_zero] at this
    linarith
  have hp1 : min 1 (infDist z (range (pertPt m δ))) = 1 := by
    refine min_eq_left ?_
    rw [le_infDist (range_nonempty _)]
    rintro _ ⟨j, rfl⟩
    rw [dist_eq_norm]
    have := Complex.abs_im_le_norm (z - pertPt m δ j)
    simp only [pertPt, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero,
      mul_one, zero_add, add_zero] at this ⊢
    have h1 := abs_sub_abs_le_abs_sub z.im (δ (multBary m j))
    have h2 := hδ (multBary m j)
    linarith
  rw [hq1, hp1, Real.log_one, sub_zero, add_zero]
  calc |∑ j ∈ W, logDiff m δ z j| ≤ ∑ j ∈ W, |logDiff m δ z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ W, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = W.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The near part, near the axis (`|Im z| < 3`): the generic near-term lemma for `Γ̃` and `Γ`. -/
private theorem near_part_of_lt_three (hw : IsMultWeight m a b) (hδ : ∀ t, |δ t| ≤ 1 / 2) {z : ℂ}
    (hy : |z.im| < 3) {M : ℕ} (hM : 4 / (a / b ^ 2) ≤ M)
    (hz1 : ∀ j : ℤ, z ≠ (multBary m j : ℂ)) (hz2 : ∀ j : ℤ, z ≠ pertPt m δ j) :
    |∑ j ∈ Finset.Icc (multIdx m z.re - M) (multIdx m z.re + M), logDiff m δ z j -
        Real.log (min 1 (infDist z (range (pertPt m δ)))) +
        Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))| ≤
      2 * ((2 * M + 1) * (Real.log (((M : ℝ) + 1) / a + 4) + |Real.log (a / b ^ 2 / 2)|)) := by
  have hg := multSep_pos hw
  have ha := hw.pos
  set W := Finset.Icc (multIdx m z.re - M) (multIdx m z.re + M) with hW
  have hcard : (W.card : ℝ) = 2 * M + 1 := by rw [hW, card_window]; push_cast; ring
  have hWne : W.Nonempty := ⟨multIdx m z.re, by rw [hW, Finset.mem_Icc]; omega⟩
  set Cm : ℝ := ((M : ℝ) + 1) / a + 4 with hCm
  have hCm1 : 1 ≤ Cm := by
    rw [hCm]; have : 0 ≤ ((M : ℝ) + 1) / a := by positivity
    linarith
  have hsepq : ∀ i j, i ≠ j → a / b ^ 2 ≤ ‖(multBary m i : ℂ) - (multBary m j : ℂ)‖ := by
    intro i j hij
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact le_abs_multBary_sub hw hij
  have hsepp : ∀ i j, i ≠ j → a / b ^ 2 ≤ ‖pertPt m δ i - pertPt m δ j‖ := by
    intro i j hij
    refine (le_abs_multBary_sub hw hij).trans ?_
    have := Complex.abs_re_le_norm (pertPt m δ i - pertPt m δ j)
    simpa [pertPt] using this
  have hnq : ∀ j ∈ W, ‖z - (multBary m j : ℂ)‖ ≤ Cm := by
    intro j hj
    have h1 := abs_sub_multBary_le_of_mem hw z.re hj
    have h2 := Complex.norm_le_abs_re_add_abs_im (z - (multBary m j : ℂ))
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h2
    rw [hCm]; linarith
  have hnp : ∀ j ∈ W, ‖z - pertPt m δ j‖ ≤ Cm := by
    intro j hj
    rw [pertPt]
    have h1 := abs_sub_multBary_le_of_mem hw z.re hj
    have h2 := Complex.norm_le_abs_re_add_abs_im (z - pertPt m δ j)
    simp only [pertPt, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add] at h2
    have h3 := abs_sub z.im (δ (multBary m j))
    have h4 := hδ (multBary m j)
    rw [hCm]; linarith
  have hfq : ∀ j ∉ W, 1 ≤ ‖z - (multBary m j : ℂ)‖ := by
    intro j hj
    have h1 := two_le_abs_sub_multBary_of_notMem hw z.re hM hj
    have h2 := Complex.abs_re_le_norm (z - (multBary m j : ℂ))
    simp only [sub_re, ofReal_re] at h2
    linarith
  have hfp : ∀ j ∉ W, 1 ≤ ‖z - pertPt m δ j‖ := by
    intro j hj
    have h1 := two_le_abs_sub_multBary_of_notMem hw z.re hM hj
    have h2 := abs_re_sub_le_norm_sub_perturb z (multBary m j) (δ (multBary m j))
    rw [pertPt]
    linarith
  have Gp := abs_sum_log_norm_sub_log_min_infDist_le hg hCm1 hsepp hWne hz2 hnp hfp
  have Gq := abs_sum_log_norm_sub_log_min_infDist_le (p := fun j : ℤ ↦ (multBary m j : ℂ))
    hg hCm1 hsepq hWne hz1 hnq hfq
  rw [hcard] at Gp Gq
  have hsplitW : ∑ j ∈ W, logDiff m δ z j =
      ∑ j ∈ W, Real.log ‖z - pertPt m δ j‖ - ∑ j ∈ W, Real.log ‖z - (multBary m j : ℂ)‖ :=
    Finset.sum_sub_distrib _ _
  rw [hsplitW]
  set A1 := ∑ j ∈ W, Real.log ‖z - pertPt m δ j‖ -
    Real.log (min 1 (infDist z (range (pertPt m δ))))
  set A2 := ∑ j ∈ W, Real.log ‖z - (multBary m j : ℂ)‖ -
    Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))
  have : ∑ j ∈ W, Real.log ‖z - pertPt m δ j‖ - ∑ j ∈ W, Real.log ‖z - (multBary m j : ℂ)‖ -
      Real.log (min 1 (infDist z (range (pertPt m δ)))) +
      Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ)))) = A1 - A2 := by
    simp only [A1, A2]; ring
  rw [this]
  calc |A1 - A2| ≤ |A1| + |A2| := abs_sub _ _
    _ ≤ _ := by linarith

end Assembly

/-- **The perturbation changes `log|F|` by the expected amount** (blueprint Lemma 1.9, the
geometric part).  The constant does not depend on the perturbation. -/
theorem exists_abs_tsum_log_norm_sub_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    ∃ K : ℝ, ∀ δ : ℝ → ℝ, (∀ t, |δ t| ≤ 1 / 2) → ∀ z : ℂ,
      (∀ j : ℤ, z ≠ (multBary m j : ℂ)) →
      (∀ j : ℤ, z ≠ (multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I) →
      Summable (fun j : ℤ ↦ Real.log ‖z - ((multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I)‖ -
          Real.log ‖z - (multBary m j : ℂ)‖) ∧
      |(∑' j : ℤ, (Real.log ‖z - ((multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I)‖ -
          Real.log ‖z - (multBary m j : ℂ)‖)) -
        Real.log (min 1 (infDist z (range fun j : ℤ ↦
          (multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I))) +
        Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))| ≤ K := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 4 / (a / b ^ 2) ≤ M := ⟨_, Nat.le_ceil _⟩
  have ha := hw.pos
  have hL0 : 0 ≤ Real.log (((M : ℝ) + 1) / a + 4) + |Real.log (a / b ^ 2 / 2)| := by
    have : 1 ≤ ((M : ℝ) + 1) / a + 4 := by
      have : 0 ≤ ((M : ℝ) + 1) / a := by positivity
      linarith
    have := Real.log_nonneg this
    positivity
  refine ⟨2 * (1 / (2 * (a / b ^ 2 / 2) ^ 2) * (Real.pi / 2) + 1 / (a / b ^ 2 / 2) * (Real.pi / 2))
    + ((2 * M + 1) + 2 * ((2 * M + 1) *
      (Real.log (((M : ℝ) + 1) / a + 4) + |Real.log (a / b ^ 2 / 2)|))), fun δ hδ z hz1 hz2 ↦ ?_⟩
  change Summable (logDiff m δ z) ∧
    |∑' j, logDiff m δ z j - Real.log (min 1 (infDist z (range (pertPt m δ)))) +
      Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))| ≤ _
  set W := Finset.Icc (multIdx m z.re - M) (multIdx m z.re + M) with hW
  obtain ⟨hs', hfar⟩ := far_part (δ := δ) hw z W
    (fun j hj ↦ abs_log_norm_sub_le_farBound hw hδ z hM hj)
  have hsW : Summable (fun j ↦ if j ∈ W then logDiff m δ z j else 0) :=
    summable_of_ne_finset_zero (s := W) (fun j hj ↦ by simp [hj])
  have hsplit : logDiff m δ z = fun j ↦ (if j ∈ W then logDiff m δ z j else 0) +
      (if j ∈ W then 0 else logDiff m δ z j) := by
    funext j; split_ifs <;> simp
  have hsum : Summable (logDiff m δ z) := by rw [hsplit]; exact hsW.add hs'
  have htsum : ∑' j, logDiff m δ z j =
      ∑ j ∈ W, logDiff m δ z j + ∑' j, (if j ∈ W then 0 else logDiff m δ z j) := by
    conv_lhs => rw [hsplit]
    rw [hsW.tsum_add hs', tsum_eq_sum (s := W) (fun j hj ↦ by simp [hj])]
    congr 1
    exact Finset.sum_congr rfl (fun j hj ↦ by simp [hj])
  refine ⟨hsum, ?_⟩
  rw [htsum]
  have hnear : |∑ j ∈ W, logDiff m δ z j - Real.log (min 1 (infDist z (range (pertPt m δ)))) +
      Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))| ≤
      (2 * M + 1) + 2 * ((2 * M + 1) *
        (Real.log (((M : ℝ) + 1) / a + 4) + |Real.log (a / b ^ 2 / 2)|)) := by
    by_cases hy : 3 ≤ |z.im|
    · have h := near_part_of_three_le (m := m) hδ hy W
      have hcard : (W.card : ℝ) = 2 * M + 1 := by rw [hW, card_window]; push_cast; ring
      rw [hcard] at h
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M + 1) hL0
      linarith
    · push Not at hy
      have h := near_part_of_lt_three hw hδ hy hM hz1 hz2
      rw [← hW] at h
      linarith
  set S := ∑' j, (if j ∈ W then 0 else logDiff m δ z j)
  set N := ∑ j ∈ W, logDiff m δ z j - Real.log (min 1 (infDist z (range (pertPt m δ)))) +
      Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))
  have : ∑ j ∈ W, logDiff m δ z j + S - Real.log (min 1 (infDist z (range (pertPt m δ)))) +
      Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ)))) = N + S := by
    simp only [N]; ring
  rw [this]
  calc |N + S| ≤ |N| + |S| := abs_add_le _ _
    _ ≤ _ := by linarith

end OCS
