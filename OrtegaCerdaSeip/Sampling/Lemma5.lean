/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Bernstein.Estimate

/-!
# M08 (Sampling) — Lemma 5: a sampling sequence contains a separated sampling subsequence

See `blueprint/M08_Sampling.md`, §1.1–§1.3.

Paper, p. 413.  Let `C` be a sampling constant of `Λ` for `𝓑_τ`, and
`σ(z, w) = |z − w|/(1 + |z − w̄|)`.  Take a maximal subset `Λ' ⊆ Λ` whose points are at mutual
`σ`-distance `≥ η` (Zorn; only the symmetry `sigmaDist_comm` and `σ(w, w) = 0` are needed).  Every
point of `Λ` is then within `σ`-distance `< η` of `Λ'`, and `Λ'` is `IsSeparated` by definition.
By the Bernstein-type inequality in `σ`-form (M02, `MemBernstein.abs_sub_le_sigmaDist`),
`sup_Λ |f| e^{-τ|Im|} ≤ sup_{Λ'} |f| e^{-τ|Im|} + 8 e^{2τ} η ‖f‖`, and
`‖f‖ = sup_ℂ |f| e^{-τ|Im z|}` (M02, `MemBernstein.iSup_eq`).  So for `8 C e^{2τ} η ≤ 1/2` the set
`Λ'` is sampling with constant `2C`.  `lemma5` takes `η = 1/(16 (C + 1) e^{2τ})`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-- `Λ` is a sampling sequence for `𝓑_τ` with constant `C` (the body of `IsSampling`). -/
def IsSamplingConst (τ : ℝ) (Λ : Set ℂ) (C : ℝ≥0) : Prop :=
  ∀ f : ℂ → ℂ, MemBernstein τ f →
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) ≤
      C * ⨆ w ∈ Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))

theorem isSampling_iff_exists_isSamplingConst {τ : ℝ} {Λ : Set ℂ} :
    IsSampling τ Λ ↔ ∃ C, IsSamplingConst τ Λ C :=
  Iff.rfl

/-- Real-valued form of the sampling inequality. -/
theorem IsSamplingConst.norm_mul_exp_le {τ : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (h : IsSamplingConst τ Λ C) {f : ℂ → ℂ} (hf : MemBernstein τ f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) (z : ℂ) :
    ‖f z‖ * Real.exp (-τ * |z.im|) ≤ C * B := by
  have h1 : (⨆ w ∈ Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))) ≤ ENNReal.ofReal B :=
    iSup₂_le fun w hw ↦ ENNReal.ofReal_le_ofReal (hB w hw)
  have h2 : ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|)) ≤ ENNReal.ofReal (C * B) :=
    calc ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))
        ≤ ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|)) :=
          le_iSup (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) z
      _ ≤ C * ⨆ w ∈ Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|)) := h f hf
      _ ≤ C * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal (C * B) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- `σ` is symmetric: `|z − w̄| = |w − z̄|`. -/
theorem sigmaDist_comm (z w : ℂ) : sigmaDist z w = sigmaDist w z := by
  unfold sigmaDist
  rw [norm_sub_rev z w, ← Complex.norm_conj (z - conj w), map_sub, Complex.conj_conj,
    norm_sub_rev (conj z) w]

/-- `σ(w, w) = 0`. -/
theorem sigmaDist_self (w : ℂ) : sigmaDist w w = 0 := by
  simp [sigmaDist]

/-- A maximal `η`-separated subset for `σ` (Zorn): its points are `σ`-separated by `η`, and every
point of `Λ` is within `σ`-distance `η` of it. -/
theorem exists_maximal_separated_subset (Λ : Set ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ Λ' ⊆ Λ, (∀ a ∈ Λ', ∀ b ∈ Λ', a ≠ b → η ≤ sigmaDist a b) ∧
      ∀ w ∈ Λ, ∃ w' ∈ Λ', sigmaDist w w' < η := by
  set S : Set (Set ℂ) :=
    {T | T ⊆ Λ ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → η ≤ sigmaDist a b}
  obtain ⟨M, hM⟩ := zorn_subset S fun c hcS hc ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro x ⟨T, hT, hx⟩
      exact (hcS hT).1 hx
    · rintro a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hab
      rcases hc.total hT₁ hT₂ with h | h
      · exact (hcS hT₂).2 a (h ha) b hb hab
      · exact (hcS hT₁).2 a ha b (h hb) hab
  refine ⟨M, hM.prop.1, hM.prop.2, fun w hw ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hwM : w ∉ M := fun hwM ↦ by
    have := hcon w hwM
    rw [sigmaDist_self] at this
    linarith
  have hins : insert w M ∈ S := by
    refine ⟨insert_subset hw hM.prop.1, ?_⟩
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact hcon b hb
    · rw [sigmaDist_comm]; exact hcon a ha
    · exact hM.prop.2 a ha b hb hab
  have := hM.eq_of_subset hins (subset_insert w M)
  exact hwM (this ▸ mem_insert w M)

/-- If every point of a sampling set `Λ` is `σ`-close (within `η`) to `Λ'` and
`8 C e^{2τ} η ≤ 1/2`, then `Λ'` is sampling with constant `2C` (uses
`MemBernstein.abs_sub_le_sigmaDist`). -/
theorem IsSamplingConst.of_forall_exists_near {τ η : ℝ} (hτ : 0 ≤ τ) {C : ℝ≥0} {Λ Λ' : Set ℂ}
    (h : IsSamplingConst τ Λ C) (hη : 0 ≤ η) (hCη : (C : ℝ) * (8 * Real.exp (2 * τ)) * η ≤ 1 / 2)
    (hnear : ∀ w ∈ Λ, ∃ w' ∈ Λ', sigmaDist w w' < η) : IsSamplingConst τ Λ' (2 * C) := by
  intro f hf
  set hfun : ℂ → ℝ := fun z ↦ ‖f z‖ * Real.exp (-τ * |z.im|) with hfun_def
  set S := ⨆ z : ℂ, ENNReal.ofReal (hfun z)
  set T' := ⨆ w ∈ Λ', ENNReal.ofReal (hfun w)
  have hS : S ≠ ⊤ := hf.iSup_ne_top hτ
  set M := S.toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hzM : ∀ z, hfun z ≤ M := fun z ↦
    (ENNReal.ofReal_le_iff_le_toReal hS).1 (le_iSup (fun z ↦ ENNReal.ofReal (hfun z)) z)
  have hRM : ∀ x : ℝ, ‖f x‖ ≤ M := fun x ↦ by
    simpa [hfun_def] using hzM x
  have hTS : T' ≤ S := iSup₂_le fun w _ ↦ le_iSup (fun z ↦ ENNReal.ofReal (hfun z)) w
  have hT' : T' ≠ ⊤ := ne_top_of_le_ne_top hS hTS
  set T := T'.toReal
  have : 0 ≤ T := ENNReal.toReal_nonneg
  have hwT : ∀ w ∈ Λ', hfun w ≤ T := fun w hw ↦
    (ENNReal.ofReal_le_iff_le_toReal hT').1
      (le_iSup₂ (f := fun w (_ : w ∈ Λ') ↦ ENNReal.ofReal (hfun w)) w hw)
  set K := 8 * Real.exp (2 * τ)
  have hK0 : 0 ≤ K := by positivity
  -- every point of `Λ` is controlled by the nearby point of `Λ'`
  have hΛ : ∀ w ∈ Λ, hfun w ≤ T + K * M * η := by
    intro w hw
    obtain ⟨w', hw', hσ⟩ := hnear w hw
    have h1 := hf.abs_sub_le_sigmaDist hτ hRM w w'
    have h2 : K * M * sigmaDist w w' ≤ K * M * η :=
      mul_le_mul_of_nonneg_left hσ.le (mul_nonneg hK0 hM0)
    have h3 := hwT w' hw'
    have h4 := (abs_le.1 h1).2
    simp only [hfun_def] at h3 ⊢
    linarith
  have hB0 : 0 ≤ T + K * M * η := by positivity
  -- the sampling inequality for `Λ`, and `C · 8e^{2τ} · η ≤ 1/2`
  have hz : ∀ z, hfun z ≤ C * T + M / 2 := by
    intro z
    have h1 := h.norm_mul_exp_le hf hB0 hΛ z
    have h2 : (C : ℝ) * (K * M * η) ≤ M / 2 := by
      have : (C : ℝ) * (K * M * η) = ((C : ℝ) * K * η) * M := by ring
      rw [this]
      nlinarith
    simp only [hfun_def] at h1 ⊢
    nlinarith
  -- take the supremum over `z`: `M ≤ C T + M/2`, so `M ≤ 2 C T`
  have hMle : M ≤ C * T + M / 2 := by
    have : S ≤ ENNReal.ofReal (C * T + M / 2) :=
      iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hz z)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  calc S = ENNReal.ofReal M := (ENNReal.ofReal_toReal hS).symm
    _ ≤ ENNReal.ofReal (((2 * C : ℝ≥0) : ℝ) * T) :=
        ENNReal.ofReal_le_ofReal (by push_cast; linarith)
    _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * T' := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hT']

/-- **Lemma 5** (p. 413). A sampling sequence contains a separated sampling subsequence. -/
theorem lemma5 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ IsSampling τ Λ' := by
  obtain ⟨C, hC⟩ := h
  have hC' : IsSamplingConst τ Λ C := hC
  set η : ℝ := 1 / (16 * ((C : ℝ) + 1) * Real.exp (2 * τ)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨Λ', hsub, hsep, hnear⟩ := exists_maximal_separated_subset Λ hη0
  refine ⟨Λ', hsub, ⟨η, hη0, hsep⟩, 2 * C,
    hC'.of_forall_exists_near hτ.le hη0.le ?_ hnear⟩
  rw [hη]
  have : (0 : ℝ) < Real.exp (2 * τ) := Real.exp_pos _
  have : (0 : ℝ) ≤ C := C.property
  field_simp
  nlinarith

end OCS
