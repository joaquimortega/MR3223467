/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Bernstein.PhragmenLindelof

/-!
# M09 (Interpolation) — Interpolation constants, Beurling's Lemma 1, shifts, half-planes

See `blueprint/M09_InterpBasics.md`, §1.1–§1.5.

* Elementary facts about `IsInterpolatingWithConst τ Λ K` (p. 403): `K ≥ 0`, `K ≥ 1` for non-empty
  `Λ`, the Lean junk value `K(∅) = 0`, monotonicity in `K` and in `Λ` (for non-empty sets).
* **`beurling_lemma1`** (Beurling's Lemma 1, p. 403; quoted without proof in the paper): add
  `(a(x) − f(x)) φ/φ(x)` to an interpolant on `Λ`.  Statement exactly as in
  `comparator/statements.lean`.
* Reflection `z ↦ z̄` and vertical shifts `Λ ↦ Λ + ia` (pp. 403, 407), with explicit constants.
* Restriction to `H^∞` of the half-planes `ℂ⁺_a = {Im z > a}`, `ℂ⁻_a = {Im z < a}` (p. 403):
  `g = f e^{iτz}` (resp. `f e^{-iτz}`), bounded by `K e^{2τ|a|} sup|c|`.

The existence of an interpolation constant (open mapping theorem) is in
`Interpolation/OpenMapping.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## Two facts about `𝓑_τ` that belong to M02 -/

/-- The zero function lies in every `𝓑_τ`, for every real `τ` (M02's `memBernstein_const` needs
`0 ≤ τ`).  Used for the junk value `K(∅) = 0`. -/
theorem memBernstein_zero (τ : ℝ) : MemBernstein τ (fun _ ↦ (0 : ℂ)) :=
  ⟨differentiable_const _, fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp⟩⟩

/-- Reflection: `f ∈ 𝓑_τ ⇒ f*(z) = conj (f (conj z)) ∈ 𝓑_τ` (`DifferentiableAt.conj_conj`;
`|f*(z)| = |f(z̄)|`, `|z̄| = |z|`, `f*(x) = conj (f x)` on `ℝ`). -/
theorem MemBernstein.conj_comp_conj {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f) :
    MemBernstein τ (fun z ↦ conj (f (conj z))) := by
  obtain ⟨hd, he, M, hM⟩ := hf
  refine ⟨fun z ↦ ?_, fun ε hε ↦ ?_, ⟨M, fun x ↦ ?_⟩⟩
  · have := (hd (conj z)).conj_conj
    simpa [Function.comp_def] using this
  · obtain ⟨C, hC⟩ := he ε hε
    exact ⟨C, fun z ↦ by simpa using hC (conj z)⟩
  · simpa using hM x

/-! ## Beurling's Lemma 1 (p. 403) -/

/-- **Beurling's Lemma 1** (p. 403; quoted without proof in the paper, proved here):
`K(Λ ∪ {x}) ≤ (1 + 2K(Λ)) / ρ(x, Λ)`, with `ρ(x, Λ) ≥ c` witnessed by `φ`. -/
theorem beurling_lemma1 {τ K c : ℝ} (hc : 0 < c) (hK : 0 ≤ K) {Λ : Set ℂ} {x : ℝ}
    (hΛ : IsInterpolatingWithConst τ Λ K) {φ : ℂ → ℂ} (hφ : MemBernstein τ φ)
    (hφ0 : ∀ w ∈ Λ, φ w = 0) (hφ1 : ∀ y : ℝ, ‖φ y‖ ≤ 1) (hφx : c ≤ ‖φ x‖) :
    IsInterpolatingWithConst τ (insert (x : ℂ) Λ) ((1 + 2 * K) / c) := by
  intro a M ha
  have hax : ‖a x‖ ≤ M := by simpa using ha x (mem_insert _ _)
  have hM : 0 ≤ M := (norm_nonneg _).trans hax
  obtain ⟨f, hf, hfa, hfb⟩ := hΛ a M (fun w hw ↦ ha w (mem_insert_of_mem _ hw))
  have hφx0 : φ x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hφx
    linarith
  set k : ℂ := (a x - f x) / φ x
  refine ⟨f + fun z ↦ k * φ z, hf.add (hφ.const_mul k), ?_, ?_⟩
  · intro w hw
    rcases mem_insert_iff.1 hw with rfl | hw
    · simp [k, div_mul_cancel₀ _ hφx0]
    · simp [hfa w hw, hφ0 w hw]
  · intro y
    have hpos : 0 < ‖φ x‖ := lt_of_lt_of_le hc hφx
    have hk : ‖k‖ ≤ (M + K * M) / c := by
      simp only [k, norm_div]
      rw [div_le_div_iff₀ hpos hc]
      have : ‖a x - f x‖ ≤ M + K * M := (norm_sub_le _ _).trans (add_le_add hax (hfb x))
      nlinarith [norm_nonneg (a x - f x)]
    have hKM : K * M ≤ K * M / c := by
      have hc1 : c ≤ 1 := hφx.trans (hφ1 x)
      rw [le_div_iff₀ hc]
      nlinarith [mul_nonneg hK hM]
    calc ‖(f + fun z ↦ k * φ z) y‖ ≤ ‖f y‖ + ‖k‖ * ‖φ y‖ := by
          simpa [norm_mul] using norm_add_le (f y) (k * φ y)
      _ ≤ K * M + (M + K * M) / c * 1 := by
          gcongr
          · exact hfb y
          · exact hφ1 y
      _ ≤ K * M / c + (M + K * M) / c := by linarith
      _ = (1 + 2 * K) / c * M := by field_simp; ring

section Const

variable {τ K : ℝ} {Λ : Set ℂ}

/-! ## Elementary properties of the interpolation constant -/

theorem IsInterpolatingWithConst.isInterpolating (h : IsInterpolatingWithConst τ Λ K) :
    IsInterpolating τ Λ := fun a ⟨M, hM⟩ ↦
  let ⟨f, hf, hfa, _⟩ := h a M hM
  ⟨f, hf, hfa⟩

/-- An interpolation constant is nonnegative (apply the definition to `a = 0`, `M = 1`). -/
theorem IsInterpolatingWithConst.nonneg (h : IsInterpolatingWithConst τ Λ K) : 0 ≤ K := by
  obtain ⟨f, -, -, hf⟩ := h 0 1 (fun _ _ ↦ by simp)
  exact (norm_nonneg _).trans ((hf 0).trans (mul_one K).le)

/-- For non-empty `Λ`, `K ≥ 1`: interpolate `1` at one point `w`, with `M = e^{-τ|Im w|}`, and
apply Phragmén–Lindelöf at `w`. -/
theorem IsInterpolatingWithConst.one_le (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K)
    (hne : Λ.Nonempty) : 1 ≤ K := by
  classical
  obtain ⟨w, hw⟩ := hne
  obtain ⟨f, hf, hfa, hfb⟩ := h (fun z ↦ if z = w then 1 else 0) (Real.exp (-τ * |w.im|))
    (fun v _ ↦ by
      split_ifs with hv
      · simp [hv]
      · simp only [norm_zero, zero_mul]
        positivity)
  have h1 : f w = 1 := by simp [hfa w hw]
  have := hf.norm_le hτ hfb w
  rwa [h1, norm_one, mul_assoc, ← Real.exp_add, show -τ * |w.im| + τ * |w.im| = 0 by ring,
    Real.exp_zero, mul_one] at this

/-- The junk value: `∅` is interpolating with constant `0` (and only with `0`). -/
theorem isInterpolatingWithConst_empty (τ : ℝ) : IsInterpolatingWithConst τ ∅ 0 :=
  fun _ _ _ ↦ ⟨fun _ ↦ 0, memBernstein_zero τ, fun _ h ↦ h.elim, fun _ ↦ by simp⟩

/-- `0` is the only interpolation constant of `∅` (take `M = -1`; referee rv3, `T1.lean`). -/
theorem isInterpolatingWithConst_empty_iff : IsInterpolatingWithConst τ ∅ K ↔ K = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isInterpolatingWithConst_empty τ⟩
  obtain ⟨f, -, -, hf⟩ := h 0 (-1) (fun _ h ↦ h.elim)
  have := (norm_nonneg _).trans (hf 0)
  linarith [h.nonneg]

/-- Monotonicity in the constant (for non-empty `Λ`, where every admissible `M` is `≥ 0`). -/
theorem IsInterpolatingWithConst.mono (h : IsInterpolatingWithConst τ Λ K) (hne : Λ.Nonempty)
    {K' : ℝ} (hKK' : K ≤ K') : IsInterpolatingWithConst τ Λ K' := by
  intro a M ha
  obtain ⟨w, hw⟩ := hne
  have hM : 0 ≤ M := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (ha w hw)
  obtain ⟨f, hf, hfa, hfb⟩ := h a M ha
  exact ⟨f, hf, hfa, fun x ↦ (hfb x).trans (mul_le_mul_of_nonneg_right hKK' hM)⟩

/-- A non-empty subset of an interpolating set is interpolating with the same constant (extend the
data by `0`). -/
theorem IsInterpolatingWithConst.subset (h : IsInterpolatingWithConst τ Λ K) {Λ' : Set ℂ}
    (hsub : Λ' ⊆ Λ) (hne : Λ'.Nonempty) : IsInterpolatingWithConst τ Λ' K := by
  intro a M ha
  obtain ⟨w, hw⟩ := hne
  have hM : 0 ≤ M := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (ha w hw)
  obtain ⟨f, hf, hfa, hfb⟩ := h (Λ'.indicator a) M (fun v _ ↦ by
    by_cases hv' : v ∈ Λ'
    · simpa [Set.indicator_of_mem hv'] using ha v hv'
    · simpa [Set.indicator_of_notMem hv'] using hM)
  exact ⟨f, hf, fun v hv ↦ by rw [hfa v (hsub hv), Set.indicator_of_mem hv], hfb⟩

/-! ## Reflection and vertical shifts (pp. 403, 407) -/

/-- Reflection: `conj '' Λ` is interpolating with the same constant (`f ↦ conj ∘ f ∘ conj`). -/
theorem IsInterpolatingWithConst.image_conj (h : IsInterpolatingWithConst τ Λ K) :
    IsInterpolatingWithConst τ (conj '' Λ) K := by
  intro a M ha
  obtain ⟨f, hf, hfa, hfb⟩ := h (fun w ↦ conj (a (conj w))) M (fun w hw ↦ by
    simpa using ha (conj w) ⟨w, hw, rfl⟩)
  refine ⟨fun z ↦ conj (f (conj z)), hf.conj_comp_conj, ?_, fun x ↦ by simpa using hfb x⟩
  rintro _ ⟨w, hw, rfl⟩
  simp [hfa w hw]

/-- The weights under a vertical shift: `e^{-τ|Im w|} ≤ e^{-τ|Im (w + ia)|} e^{τ|a|}`. -/
theorem norm_mul_exp_le_of_add_ofReal_mul_I (hτ : 0 ≤ τ) {c w : ℂ} {a M : ℝ}
    (h : ‖c‖ * Real.exp (-τ * |(w + (a : ℂ) * I).im|) ≤ M) :
    ‖c‖ * Real.exp (-τ * |w.im|) ≤ M * Real.exp (τ * |a|) := by
  have him : (w + (a : ℂ) * I).im = w.im + a := by simp
  rw [him] at h
  have h2 : -τ * |w.im| ≤ -τ * |w.im + a| + τ * |a| := by
    nlinarith [abs_add_le w.im a]
  calc ‖c‖ * Real.exp (-τ * |w.im|)
      ≤ ‖c‖ * (Real.exp (-τ * |w.im + a|) * Real.exp (τ * |a|)) := by
        rw [← Real.exp_add]
        gcongr
    _ = ‖c‖ * Real.exp (-τ * |w.im + a|) * Real.exp (τ * |a|) := by ring
    _ ≤ M * Real.exp (τ * |a|) := by gcongr

/-- **Vertical shifts.**  `Λ + ia` is interpolating with constant `K e^{2τ|a|}`: the data on `Λ`
grow by at most `e^{τ|a|}` in the weighted norm, and `f(· − ia)` loses another `e^{τ|a|}` on `ℝ`
(M02 `MemBernstein.norm_comp_sub_I_mul_le`). -/
theorem IsInterpolatingWithConst.image_add_ofReal_mul_I (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) :
    IsInterpolatingWithConst τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) (K * Real.exp (2 * τ * |a|)) := by
  intro d M hd
  obtain ⟨f, hf, hfa, hfb⟩ := h (fun w ↦ d (w + a * I)) (M * Real.exp (τ * |a|)) fun w hw ↦
    norm_mul_exp_le_of_add_ofReal_mul_I hτ (hd _ ⟨w, hw, rfl⟩)
  refine ⟨fun z ↦ f (z - a * I), hf.comp_sub hτ _, ?_, fun x ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    simp [hfa w hw]
  · have h2 : Real.exp (2 * τ * |a|) = Real.exp (τ * |a|) * Real.exp (τ * |a|) := by
      rw [← Real.exp_add]
      ring_nf
    calc ‖f (x - a * I)‖ = ‖f (x - I * a)‖ := by rw [mul_comm]
      _ ≤ K * (M * Real.exp (τ * |a|)) * Real.exp (τ * |a|) := hf.norm_comp_sub_I_mul_le hτ hfb a x
      _ = K * Real.exp (2 * τ * |a|) * M := by rw [h2]; ring

theorem IsInterpolating.image_add_ofReal_mul_I (hτ : 0 ≤ τ) (h : IsInterpolating τ Λ) (a : ℝ) :
    IsInterpolating τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) := by
  rintro d ⟨M, hd⟩
  obtain ⟨f, hf, hfa⟩ := h (fun w ↦ d (w + a * I)) ⟨M * Real.exp (τ * |a|), fun w hw ↦
    norm_mul_exp_le_of_add_ofReal_mul_I hτ (hd _ ⟨w, hw, rfl⟩)⟩
  refine ⟨fun z ↦ f (z - a * I), hf.comp_sub hτ _, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  simp [hfa w hw]

/-- `Λ` is interpolating iff `Λ + ia` is. -/
theorem isInterpolating_image_add_ofReal_mul_I_iff (hτ : 0 ≤ τ) (a : ℝ) :
    IsInterpolating τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) ↔ IsInterpolating τ Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_ofReal_mul_I hτ a⟩
  have := h.image_add_ofReal_mul_I hτ (-a)
  rwa [Set.image_image, show (fun w ↦ w + (a : ℂ) * I + ((-a : ℝ) : ℂ) * I) = id by
    ext w; simp, Set.image_id] at this

/-! ## Restriction to `H^∞` of half-planes (p. 403) -/

/-- **Restriction to `H^∞(ℂ⁺_a)`** (p. 403).  Bounded data `c` on `Λ ∩ ℂ⁺_a` are interpolated by
an entire `g` (namely `g = f e^{iτz}`, `f ∈ 𝓑_τ` interpolating `c(λ) e^{-iτλ}`), bounded by
`K e^{2τ|a|} M` on the closed half-plane `Im z ≥ a`. -/
theorem IsInterpolatingWithConst.exists_hInf_upper (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) (c : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ w ∈ Λ, a < w.im → ‖c w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z : ℂ, a ≤ z.im → ‖g z‖ ≤ K * Real.exp (2 * τ * |a|) * M) ∧
      ∀ w ∈ Λ, a < w.im → g w = c w := by
  classical
  obtain ⟨f, hf, hfa, hfb⟩ := h
    (fun w ↦ if a < w.im then c w * Complex.exp (-(I * τ * w)) else 0) M (fun w hw ↦ by
      split_ifs with hw'
      · have he : Real.exp (τ * w.im) * Real.exp (-τ * |w.im|) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          nlinarith [le_abs_self w.im]
        rw [norm_mul, show ‖Complex.exp (-(I * τ * w))‖ = Real.exp (τ * w.im) by
          simp [Complex.norm_exp], mul_assoc]
        calc ‖c w‖ * (Real.exp (τ * w.im) * Real.exp (-τ * |w.im|)) ≤ ‖c w‖ * 1 := by gcongr
          _ ≤ M := by rw [mul_one]; exact hc w hw hw'
      · simpa using hM)
  refine ⟨fun z ↦ f z * Complex.exp (I * τ * z), hf.1.mul (by fun_prop), fun z hz ↦ ?_,
    fun w hw hw' ↦ ?_⟩
  · calc ‖f z * Complex.exp (I * τ * z)‖ ≤ K * M * Real.exp (2 * τ * |a|) :=
          hf.norm_mul_cexp_le_of_le_im hτ hfb a hz
      _ = K * Real.exp (2 * τ * |a|) * M := by ring
  · simp only [hfa w hw, hw', ↓reduceIte, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]

/-- **Restriction to `H^∞(ℂ⁻_a)`** (p. 403): `g = f e^{-iτz}`. -/
theorem IsInterpolatingWithConst.exists_hInf_lower (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) (c : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ w ∈ Λ, w.im < a → ‖c w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z : ℂ, z.im ≤ a → ‖g z‖ ≤ K * Real.exp (2 * τ * |a|) * M) ∧
      ∀ w ∈ Λ, w.im < a → g w = c w := by
  classical
  obtain ⟨f, hf, hfa, hfb⟩ := h
    (fun w ↦ if w.im < a then c w * Complex.exp (I * τ * w) else 0) M (fun w hw ↦ by
      split_ifs with hw'
      · have he : Real.exp (-τ * w.im) * Real.exp (-τ * |w.im|) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          nlinarith [neg_abs_le w.im]
        rw [norm_mul, norm_cexp_I_mul_ofReal_mul, mul_assoc]
        calc ‖c w‖ * (Real.exp (-τ * w.im) * Real.exp (-τ * |w.im|)) ≤ ‖c w‖ * 1 := by gcongr
          _ ≤ M := by rw [mul_one]; exact hc w hw hw'
      · simpa using hM)
  refine ⟨fun z ↦ f z * Complex.exp (-(I * τ * z)), hf.1.mul (by fun_prop), fun z hz ↦ ?_,
    fun w hw hw' ↦ ?_⟩
  · calc ‖f z * Complex.exp (-(I * τ * z))‖ ≤ K * M * Real.exp (2 * τ * |a|) :=
          hf.norm_mul_cexp_le_of_im_le hτ hfb a hz
      _ = K * Real.exp (2 * τ * |a|) * M := by ring
  · simp only [hfa w hw, hw', ↓reduceIte, mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, mul_one]

end Const

end OCS
