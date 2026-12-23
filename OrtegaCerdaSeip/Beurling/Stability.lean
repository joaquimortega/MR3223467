/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaSeip.Beurling.Representation
public import OrtegaCerdaSeip.Beurling.WeakLimits
public import OrtegaCerdaSeip.Sampling.Density

/-!
# M17 (Stability) — Beurling's stability theorem for complex sequences

See `blueprint/M17_Stability.md`, §§3–6, and `blueprint/PHASE2.md`.

Source: A. Beurling, *Collected Works* vol. 2, Ch. IV §1 (pp. 341–345): Theorem 1
(`K(E, Λ) ≤ liminf K(E, Λ_n)`) and Theorem 4 (stability).  The paper (p. 413) quotes the
complex-sequence form of Theorem 4 without proof; it is the `Prop` `BeurlingStability` of
`Defs.lean`, proved here as `beurling_stability`.

* §3. **The sampling constant passes to weak limits** (`isSamplingConst_ulimSet`), by the route
  of the referee report rv5 (finding F2), which replaces the blueprint's limit coefficients along
  partners:
  - (A) for *decaying* `f ∈ 𝓑_τ` the sampling inequality passes to the limit set directly, by
    suprema: W2 and the Lipschitz bound (`isDecayingSamplingConst_ulimSet`; no separation, no
    Hahn–Banach);
  - (B) Hahn–Banach once, on the limit set, over the submodule of decaying functions
    (`exists_coeff_of_submodule`): coefficients `b ∈ ℓ¹(Λ*)`, `‖b‖₁ ≤ C`, representing
    `f ↦ f(x₀)` on decaying `f` (`IsDecayingSamplingConst.exists_representation`);
  - (C) decaying approximants (`decayApprox`) and dominated convergence for series extend the
    representation, hence the bound `|f(x₀)| ≤ C sup_{Λ*} |f| e^{-τ|Im|}`, to all of `𝓑_τ`
    (`IsDecayingSamplingConst.isSamplingConst`).  The limit `j → ∞` is taken with the
    coefficients `b` fixed: this is why the linear representation is needed (with suprema, `f_j`
    and `f` differ on `Λ*` far away).

  A sampling set is a uniqueness set (`IsSamplingConst.eq_zero_of_eq_zero_on`).
* §4. `beurling_stability`: if `Λ` is separated and sampling for `𝓑_τ`, it is sampling for
  `𝓑_{τ+δ}` for some `δ > 0`.  Otherwise the witnesses of non-sampling at types `τ + 1/(m+1)`,
  translated, have a normal-family limit `g ∈ 𝓑_τ`, `|g(0)| ≥ 1/2`, vanishing on a weak limit of
  translates of `Λ` (`exists_memBernstein_eq_zero_on_ulimSet`); by §3 that limit set is
  sampling, so `g = 0`.
* §5. Removing a point keeps a sampling set sampling, at a slightly smaller type
  (`IsSamplingConst.diff_singleton`), hence, with stability, at the same type
  (`IsSampling.diff_singleton`).
* §6. The unconditional `theorem2_necessity`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OCS

/-! ## §3. The sampling constant passes to weak limits -/

section Sampling

variable {τ : ℝ} {Λ : Set ℂ} {C : ℝ≥0}

/-- A sampling set is a uniqueness set: `g ∈ 𝓑_τ` vanishing on `Λ` vanishes identically.
(`IsSamplingConst.norm_mul_exp_le` with `B = 0`; the hypothesis `0 ≤ τ` of the blueprint is not
needed, and is kept as `_hτ`.) -/
theorem IsSamplingConst.eq_zero_of_eq_zero_on (hS : IsSamplingConst τ Λ C) {g : ℂ → ℂ}
    (hg : MemBernstein τ g) (h0 : ∀ w ∈ Λ, g w = 0) : ∀ z, g z = 0 := by
  intro z
  have h := hS.norm_mul_exp_le hg le_rfl (fun w hw ↦ by simp [h0 w hw]) z
  rw [mul_zero] at h
  have := le_antisymm h (by positivity)
  rwa [mul_eq_zero, norm_eq_zero, or_iff_left (Real.exp_pos _).ne'] at this

/-- **Real form of the sampling inequality.**  If `|f(x)| ≤ C B` at every real `x` whenever
`f ∈ 𝓑_τ` satisfies `|f| e^{-τ|Im|} ≤ B` on `Λ`, then `Λ` is sampling with constant `C`
(`sup_ℂ |f| e^{-τ|Im|} = sup_ℝ |f|`, `MemBernstein.iSup_eq`). -/
theorem isSamplingConst_of_norm_le (hτ : 0 ≤ τ)
    (h : ∀ f, MemBernstein τ f → ∀ B : ℝ, 0 ≤ B →
      (∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) → ∀ x : ℝ, ‖f x‖ ≤ C * B) :
    IsSamplingConst τ Λ C := by
  intro f hf
  set S := ⨆ w ∈ Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))
  obtain ⟨M, -, hM⟩ := hf.exists_bound
  have hS : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iSup₂_le fun w _ ↦ ENNReal.ofReal_le_ofReal (hf.norm_mul_exp_le hτ hM w))
  have hB : ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ S.toReal := fun w hw ↦
    (ENNReal.ofReal_le_iff_le_toReal hS).1
      (le_iSup₂ (f := fun w (_ : w ∈ Λ) ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))) w hw)
  have hx := h f hf S.toReal ENNReal.toReal_nonneg hB
  rw [hf.iSup_eq hτ]
  refine iSup_le fun x ↦ ?_
  calc ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal (C * S.toReal) := ENNReal.ofReal_le_ofReal (hx x)
    _ = C * S := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hS]

/-- The sampling inequality with constant `C`, restricted to the **decaying** functions of
`𝓑_τ` (in the real form of `isSamplingConst_of_norm_le`). -/
def IsDecayingSamplingConst (τ : ℝ) (Λ : Set ℂ) (C : ℝ≥0) : Prop :=
  ∀ f : ℂ → ℂ, MemBernstein τ f → IsDecaying τ f → ∀ B : ℝ, 0 ≤ B →
    (∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) → ∀ x : ℝ, ‖f x‖ ≤ C * B

theorem IsSamplingConst.isDecayingSamplingConst (h : IsSamplingConst τ Λ C) :
    IsDecayingSamplingConst τ Λ C := fun _ hf _ _ hB0 hB x ↦ by
  simpa using h.norm_mul_exp_le hf hB0 hB x

/-- The decaying functions of `𝓑_τ`, as a `ℂ`-submodule of `ℂ → ℂ`. -/
def decayingSubmodule (τ : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | MemBernstein τ f ∧ IsDecaying τ f}
  add_mem' := by
    rintro f g ⟨hf, hfd⟩ ⟨hg, hgd⟩
    refine ⟨hf.add hg, ?_⟩
    have h := hfd.add hgd
    rw [zero_add] at h
    refine squeeze_zero (fun z ↦ by positivity) (fun z ↦ ?_) h
    rw [Pi.add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le (f z) (g z)) (Real.exp_pos _).le
  zero_mem' := ⟨memBernstein_zero τ, by
    change Tendsto (fun z : ℂ ↦ ‖(0 : ℂ)‖ * Real.exp (-τ * |z.im|)) (cocompact ℂ) (𝓝 0)
    simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hfd⟩
    refine ⟨hf.const_mul c, ?_⟩
    have := hfd.const_mul ‖c‖
    rw [mul_zero] at this
    refine this.congr fun z ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]

/-- **Lemma 2.1 for the decaying sampling inequality** (Hahn–Banach on `ℓ^∞(Λ)` over the
decaying functions, `exists_coeff_of_submodule`).  For locally finite `Λ` there are
`a : Λ → ℂ` with `∑_{λ ∈ F} |a(λ)| ≤ C` for every finite `F`, and
`f(x₀) = ∑_{λ ∈ Λ} a(λ) f(λ) e^{-τ|Im λ|}` for every decaying `f ∈ 𝓑_τ`. -/
theorem IsDecayingSamplingConst.exists_representation (hτ : 0 ≤ τ)
    (hfin : ∀ R : ℝ, (Λ ∩ closedBall 0 R).Finite) (hC : IsDecayingSamplingConst τ Λ C)
    (x₀ : ℝ) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      ∀ f, MemBernstein τ f → IsDecaying τ f →
        HasSum (fun w : Λ ↦ a w * (f w * Real.exp (-τ * |(w : ℂ).im|))) (f x₀) := by
  obtain ⟨a, ha, hest⟩ := exists_coeff_of_submodule hτ (decayingSubmodule τ) (fun _ hf ↦ hf.1)
    x₀ fun f hf B hB0 hB ↦ hC f hf.1 hf.2 B hB0 hB x₀
  exact ⟨a, ha, fun f hf hdec ↦ hasSum_of_truncation hfin hdec fun F _ hε hF ↦
    hest f ⟨hf, hdec⟩ F hε hF⟩

/-- **Step (C): decaying sampling implies sampling** (locally finite `Λ`).  The representation of
`f ↦ f(x₀)` on decaying functions extends to all of `𝓑_τ`: `f_j = decayApprox τ f j` is
decaying, `|f_j| e^{-τ|Im|} ≤ sup_ℝ |f|`, `f_j → f` pointwise, and dominated convergence for
series (`tendsto_tsum_of_dominated_convergence`, domination `|a(λ)| sup_ℝ |f|`) gives
`f(x₀) = ∑ a(λ) f(λ) e^{-τ|Im λ|}`, so `|f(x₀)| ≤ C sup_Λ |f| e^{-τ|Im|}`. -/
theorem IsDecayingSamplingConst.isSamplingConst (hτ : 0 < τ)
    (hfin : ∀ R : ℝ, (Λ ∩ closedBall 0 R).Finite) (hC : IsDecayingSamplingConst τ Λ C) :
    IsSamplingConst τ Λ C := by
  refine isSamplingConst_of_norm_le hτ.le fun f hf B hB0 hB x₀ ↦ ?_
  obtain ⟨M, -, hM⟩ := hf.exists_bound
  obtain ⟨a, ha, hrep⟩ := hC.exists_representation hτ.le hfin x₀
  set e : ℂ → ℝ := fun z ↦ Real.exp (-τ * |z.im|)
  have hsa : Summable (fun w ↦ ‖a w‖) := summable_of_sum_le (fun _ ↦ norm_nonneg _) ha
  have htsa : ∑' w, ‖a w‖ ≤ C := Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) ha
  -- the series for the approximants `f_j`, and their limit
  have hj : ∀ j, decayApprox τ f j x₀ = ∑' w : Λ, a w * (decayApprox τ f j w * e w) := fun j ↦
    ((hrep _ (memBernstein_decayApprox hτ.le hf j) (isDecaying_decayApprox hτ hf j)).tsum_eq).symm
  have hlim : Tendsto (fun j ↦ ∑' w : Λ, a w * (decayApprox τ f j w * e w)) atTop
      (𝓝 (∑' w : Λ, a w * (f w * e w))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun w ↦ ‖a w‖ * M) (hsa.mul_right M)
      (fun w ↦ ((tendsto_decayApprox hf (w : ℂ)).mul_const _).const_mul _)
      (Eventually.of_forall fun j w ↦ ?_)
    rw [norm_mul, norm_mul_ofReal_exp]
    gcongr
    exact norm_decayApprox_mul_exp_le hτ.le hf hM j w
  have heq : f x₀ = ∑' w : Λ, a w * (f w * e w) := by
    refine tendsto_nhds_unique (tendsto_decayApprox hf (x₀ : ℂ)) ?_
    simpa only [← hj] using hlim
  rw [heq]
  calc ‖∑' w : Λ, a w * (f w * e w)‖ ≤ ∑' w : Λ, ‖a w‖ * B := by
        refine tsum_of_norm_bounded (hsa.mul_right B).hasSum fun w ↦ ?_
        rw [norm_mul, norm_mul_ofReal_exp]
        gcongr
        exact hB w w.property
    _ = (∑' w : Λ, ‖a w‖) * B := tsum_mul_right
    _ ≤ C * B := by gcongr

end Sampling

section ULim

variable {ι : Type*} {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ} {τ : ℝ}

/-- **Step (A): the decaying sampling inequality passes to the limit set**, by suprema (no
separation, no Hahn–Banach).  Let `f ∈ 𝓑_τ` be decaying with `|f| e^{-τ|Im|} ≤ B` on the limit
set, and `ε > 0`.  Off a disc of radius `R`, `|f| e^{-τ|Im|} ≤ ε`.  By W2, for some `i` every point
of `Λ i` in that disc is close to the limit set, so `|f| e^{-τ|Im|} ≤ B + ε` there (Lipschitz
bound `MemBernstein.abs_sub_le`).  Sampling for `Λ i` gives `|f(x)| ≤ C (B + ε)`. -/
theorem isDecayingSamplingConst_ulimSet (hτ : 0 ≤ τ) {C : ℝ≥0}
    (hS : ∀ i, IsSamplingConst τ (Λ i) C) : IsDecayingSamplingConst τ (ulimSet 𝒰 Λ) C := by
  intro f hf hdec B hB0 hB x
  obtain ⟨M, hM0, hM⟩ := hf.exists_bound
  have : (0 : ℝ) ≤ C := C.coe_nonneg
  -- it suffices that `|f(x)| ≤ C (B + ε)` for every `ε > 0`
  refine le_of_forall_pos_lt_add fun ε' hε' ↦ ?_
  set ε : ℝ := ε' / (2 * (C + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR⟩ := hdec.exists_norm_mul_exp_le hε
  set η : ℝ := ε / (Real.exp (2 * τ) * M + 1) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨i, hi⟩ := (eventually_forall_exists_ulimSet (𝒰 := 𝒰) (Λ := Λ) R hη).exists
  have hbound : ∀ w ∈ Λ i, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B + ε := by
    intro w hw
    by_cases hwR : ‖w‖ ≤ R
    · obtain ⟨z, hz, hwz⟩ := hi w hw hwR
      have h1 := (abs_le.1 (hf.abs_sub_le hτ hM w z)).2
      have h2 : Real.exp (2 * τ) * M * ‖w - z‖ ≤ ε := by
        calc Real.exp (2 * τ) * M * ‖w - z‖ ≤ (Real.exp (2 * τ) * M + 1) * η := by
              gcongr
              linarith
          _ = ε := by rw [hηdef]; field_simp
      linarith [hB z hz]
    · exact (hR w (not_le.1 hwR)).trans (by linarith)
  have h := (hS i).norm_mul_exp_le hf (by positivity) hbound x
  simp only [ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h
  have hCε : (C : ℝ) * ε < ε' := by
    rw [hεdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith [mul_add (C : ℝ) B ε]

/-- **Theorem 3.1 (Beurling Ch. IV, Theorem 1 via Lemma 2).**  If the sets `Λ i` are uniformly
`s`-separated and sampling for `𝓑_τ` with constant `C`, so is their limit set along `𝒰`. -/
theorem isSamplingConst_ulimSet (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) {C : ℝ≥0}
    (hsep : ∀ i, IsESep (Λ i) s) (hS : ∀ i, IsSamplingConst τ (Λ i) C) :
    IsSamplingConst τ (ulimSet 𝒰 Λ) C :=
  (isDecayingSamplingConst_ulimSet hτ.le hS).isSamplingConst hτ
    fun R ↦ (isESep_ulimSet hsep).finite_inter_ball hs 0 R

end ULim

/-! ## §4. The stability theorem (Beurling Ch. IV, Theorem 4) -/

/-- **Beurling's stability theorem** for complex sequences (Ch. IV, Theorem 4; quoted on p. 413
of the paper): a separated sampling set for `𝓑_τ` is sampling for `𝓑_{τ+δ}` for some `δ > 0`.

If not, for every `m` there is a witness of non-sampling for type `τ_m = τ + 1/(m+1)` and constant
`m + 1`, normalised at `0` after translating `Λ` (`exists_witness_zero_of_not_isSamplingConst`).
Along an ultrafilter `𝒰 ≥ atTop`, `τ_m → τ`, and a normal-family limit `g ∈ 𝓑_τ` with
`|g(0)| ≥ 1/2` vanishes on the limit set of the translates
(`exists_memBernstein_eq_zero_on_ulimSet`).  The translates are uniformly separated and sampling
for `𝓑_τ` with the same constant (`IsESep.translate`, `IsSamplingConst.translate`), so the limit
set is sampling (`isSamplingConst_ulimSet`), hence a uniqueness set, and `g = 0`. -/
theorem beurling_stability : BeurlingStability := by
  intro τ hτ Λ hsep hsamp
  obtain ⟨C, hC⟩ := isSampling_iff_exists_isSamplingConst.1 hsamp
  obtain ⟨s, hs, hsE⟩ := hsep.exists_isESep
  by_contra hcon
  push Not at hcon
  -- witnesses of non-sampling at type `τ + 1/(m+1)` with constant `m + 1`
  have hw : ∀ m : ℕ, ∃ (F : ℂ → ℂ) (x₀ : ℝ), MemBernstein (τ + 1 / ((m : ℝ) + 1)) F ∧
      (∀ x : ℝ, ‖F x‖ ≤ 1) ∧ 1 / 2 ≤ ‖F 0‖ ∧
      ∀ w ∈ (· - (x₀ : ℂ)) '' Λ,
        ‖F w‖ * Real.exp (-(τ + 1 / ((m : ℝ) + 1)) * |w.im|) ≤ 2 / ((m : ℝ) + 1) := by
    intro m
    have hns : ¬ IsSamplingConst (τ + 1 / ((m : ℝ) + 1)) Λ ((m : ℝ≥0) + 1) := fun h ↦
      hcon _ (by positivity) (isSampling_iff_exists_isSamplingConst.2 ⟨_, h⟩)
    obtain ⟨F, x₀, h1, h2, h3, h4⟩ :=
      exists_witness_zero_of_not_isSamplingConst (by positivity) (by positivity) hns
    refine ⟨F, x₀, h1, h2, h3, fun w hw ↦ (h4 w hw).trans_eq ?_⟩
    push_cast
    rfl
  choose F x hF hF1 hF0 hFsmall using hw
  -- an ultrafilter finer than `atTop`
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hlim : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) (𝒰 : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h𝒰
  have hτi : ∀ m : ℕ, τ ≤ τ + 1 / ((m : ℝ) + 1) ∧ τ + 1 / ((m : ℝ) + 1) ≤ τ + 1 := by
    intro m
    refine ⟨le_add_of_nonneg_right (by positivity), (add_le_add_iff_left τ).2 ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hsmall : ∀ η > 0, ∀ᶠ m in (𝒰 : Filter ℕ), ∀ w ∈ (· - (x m : ℂ)) '' Λ,
      ‖F m w‖ * Real.exp (-(τ + 1 / ((m : ℝ) + 1)) * |w.im|) ≤ η := by
    intro η hη
    have h2 : Tendsto (fun m : ℕ ↦ 2 * (1 / ((m : ℝ) + 1))) (𝒰 : Filter ℕ) (𝓝 0) := by
      simpa using hlim.const_mul 2
    filter_upwards [h2.eventually (Iic_mem_nhds hη)] with m hm w hw
    refine (hFsmall m w hw).trans ?_
    have : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
    rw [this]
    exact hm
  obtain ⟨g, hg, -, hg0, hgz⟩ := exists_memBernstein_eq_zero_on_ulimSet (𝒰 := 𝒰)
    (Λ := fun m ↦ (· - (x m : ℂ)) '' Λ) hτ.le (T := τ + 1) hτi
    (by simpa using hlim.const_add τ) hF hF1 hF0 hsmall
  -- the limit set of the translates is sampling, hence a uniqueness set
  have hS := isSamplingConst_ulimSet (𝒰 := 𝒰) hτ hs (fun m ↦ hsE.translate (x m))
    (fun m ↦ hC.translate (x m))
  have := hS.eq_zero_of_eq_zero_on hg hgz 0
  rw [this, norm_zero] at hg0
  norm_num at hg0

/-! ## §5. Removing a point -/

section RemovePoint

variable {τ δ : ℝ} {Λ : Set ℂ}

/-- The test function of §5: for real `x₁ ≠ w₁`, `T(z) = csinc(δ(z − x₁)) (z − w₁)/(x₁ − w₁)`
satisfies `|T(z)| ≤ (1/(δ |x₁ − w₁|) + 1) e^{δ|Im z|}` (`|csinc u| |u| ≤ e^{|Im u|}` and
`|csinc u| ≤ e^{|Im u|}`). -/
theorem norm_csinc_mul_sub_div_le (hδ : 0 < δ) (x₁ : ℝ) {w₁ : ℂ} (hd : 0 < ‖(x₁ : ℂ) - w₁‖)
    (z : ℂ) :
    ‖csinc (δ * (z - x₁)) * ((z - w₁) / (x₁ - w₁))‖ ≤
      (1 / (δ * ‖(x₁ : ℂ) - w₁‖) + 1) * Real.exp (δ * |z.im|) := by
  set d := ‖(x₁ : ℂ) - w₁‖ with hd_def
  set u : ℂ := δ * (z - x₁) with hu
  have hu_im : |u.im| = δ * |z.im| := by simp [hu, abs_mul, abs_of_pos hδ]
  have hnu : ‖u‖ = δ * ‖z - x₁‖ := by
    rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have h1 : ‖csinc u‖ * (δ * ‖z - x₁‖) ≤ Real.exp (δ * |z.im|) := by
    rw [← hnu, ← hu_im]
    exact norm_csinc_mul_norm_le u
  have h2 : ‖csinc u‖ ≤ Real.exp (δ * |z.im|) := hu_im ▸ norm_csinc_le_exp_abs_im u
  have h3 : ‖z - w₁‖ ≤ ‖z - x₁‖ + d := by
    rw [hd_def, show z - w₁ = (z - x₁) + ((x₁ : ℂ) - w₁) by ring]
    exact norm_add_le _ _
  rw [norm_mul, norm_div, ← hd_def]
  have := norm_nonneg (csinc u)
  calc ‖csinc u‖ * (‖z - w₁‖ / d) ≤ ‖csinc u‖ * ((‖z - x₁‖ + d) / d) := by gcongr
    _ = ‖csinc u‖ * (δ * ‖z - x₁‖) / (δ * d) + ‖csinc u‖ := by
        field_simp
    _ ≤ Real.exp (δ * |z.im|) / (δ * d) + Real.exp (δ * |z.im|) := by gcongr
    _ = (1 / (δ * d) + 1) * Real.exp (δ * |z.im|) := by ring

/-- **Lemma 5.1 (removing a point).**  If `Λ` is sampling for `𝓑_{τ+δ}`, `δ > 0`, then `Λ ∖ {w₁}`
is sampling for `𝓑_τ`.  Given a normalised witness `f` of non-sampling (`|f| ≤ 1` on `ℝ`,
`|f(x₀)| ≥ 1/2`), pick a real `x₁` with `|x₁ − x₀| ≤ η = e^{-2τ}/4` (so `|f(x₁)| ≥ 1/4` by the
Lipschitz bound) and `|x₁ − w₁| ≥ η/2`.  Then `h = f T`, with `T` as in
`norm_csinc_mul_sub_div_le`, lies in `𝓑_{τ+δ}`, `h(x₁) = f(x₁)`, `h(w₁) = 0`, and the sampling
inequality for `h` contradicts the smallness of `f` on `Λ ∖ {w₁}`.  The constant obtained is
`16 (C + 1) (2/(δη) + 1)`. -/
theorem IsSamplingConst.diff_singleton (hτ : 0 ≤ τ) (hδ : 0 < δ) {C : ℝ≥0}
    (h : IsSamplingConst (τ + δ) Λ C) (w₁ : ℂ) : IsSampling τ (Λ \ {w₁}) := by
  set η : ℝ := Real.exp (-(2 * τ)) / 4 with hη_def
  have hη : 0 < η := by positivity
  set K : ℝ := 2 / (δ * η) + 1
  have hK : 0 < K := by positivity
  have : (0 : ℝ) ≤ C := C.coe_nonneg
  set C' : ℝ≥0 := Real.toNNReal (16 * (C + 1) * K)
  have hC'R : (C' : ℝ) = 16 * (C + 1) * K := Real.coe_toNNReal _ (by positivity)
  have hC' : 0 < C' := by rw [← NNReal.coe_pos, hC'R]; positivity
  refine isSampling_iff_exists_isSamplingConst.2 ⟨C', ?_⟩
  by_contra hns
  obtain ⟨f, x₀, hf, hf1, hfx₀, hfΛ⟩ := exists_witness_of_not_isSamplingConst hτ hC' hns
  -- a real point `x₁` within `η` of `x₀` and at distance `≥ η/2` from `w₁`
  obtain ⟨x₁, hx₁, hd⟩ : ∃ x₁ : ℝ, |x₁ - x₀| ≤ η ∧ η / 2 ≤ ‖(x₁ : ℂ) - w₁‖ := by
    have key : ∀ x : ℝ, η / 2 ≤ |x - w₁.re| → η / 2 ≤ ‖(x : ℂ) - w₁‖ := fun x hx ↦
      hx.trans (by simpa using Complex.abs_re_le_norm ((x : ℂ) - w₁))
    by_cases h0 : η / 2 ≤ |x₀ - w₁.re|
    · exact ⟨x₀, by simp [hη.le], key x₀ h0⟩
    · refine ⟨x₀ + η, by simp [abs_of_pos hη], key _ ?_⟩
      have h0' := (abs_lt.1 (not_le.1 h0)).1
      exact le_abs.2 (Or.inl (by linarith))
  have hd0 : 0 < ‖(x₁ : ℂ) - w₁‖ := by linarith
  -- `|f(x₁)| ≥ 1/4`
  have hfx₁ : 1 / 4 ≤ ‖f x₁‖ := by
    have h1 := hf.abs_sub_le hτ hf1 (x₁ : ℂ) (x₀ : ℂ)
    simp only [ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h1
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : Real.exp (2 * τ) * |x₁ - x₀| ≤ 1 / 4 := by
      calc _ ≤ Real.exp (2 * τ) * η := by gcongr
        _ = 1 / 4 := by
            rw [hη_def, mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [(abs_le.1 h1).1]
  -- the test function `T ∈ 𝓑_δ`
  set T : ℂ → ℂ := fun z ↦ csinc (δ * (z - x₁)) * ((z - w₁) / (x₁ - w₁)) with hT_def
  have hTle : ∀ z, ‖T z‖ ≤ K * Real.exp (δ * |z.im|) := by
    intro z
    refine (norm_csinc_mul_sub_div_le hδ x₁ hd0 z).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hle : 1 / (δ * ‖(x₁ : ℂ) - w₁‖) ≤ 2 / (δ * η) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd hδ.le]
    linarith
  have hT : MemBernstein δ T := memBernstein_of_norm_le
    ((differentiable_csinc.comp ((differentiable_id.sub_const _).const_mul _)).mul
      ((differentiable_id.sub_const _).div_const _)) hδ.le hTle
  have hne : (x₁ : ℂ) - w₁ ≠ 0 := norm_pos_iff.1 hd0
  have hT1 : T x₁ = 1 := by simp [hT_def, div_self hne]
  have hTw : T w₁ = 0 := by simp [hT_def]
  -- `h = f T` and the sampling inequality for `𝓑_{τ+δ}`
  have hbound : ∀ w ∈ Λ, ‖(f * T) w‖ * Real.exp (-(τ + δ) * |w.im|) ≤ 2 / C' * K := by
    intro w hw
    by_cases hw1 : w = w₁
    · subst hw1
      simp only [Pi.mul_apply, hTw, mul_zero, norm_zero, zero_mul]
      positivity
    · have h1 := hfΛ w ⟨hw, hw1⟩
      have h2 : ‖T w‖ * Real.exp (-δ * |w.im|) ≤ K := by
        calc _ ≤ K * Real.exp (δ * |w.im|) * Real.exp (-δ * |w.im|) := by
              gcongr
              exact hTle w
          _ = K := by rw [mul_assoc, ← Real.exp_add]; simp
      calc ‖(f * T) w‖ * Real.exp (-(τ + δ) * |w.im|)
          = (‖f w‖ * Real.exp (-τ * |w.im|)) * (‖T w‖ * Real.exp (-δ * |w.im|)) := by
            rw [Pi.mul_apply, norm_mul,
              show -(τ + δ) * |w.im| = -τ * |w.im| + -δ * |w.im| by ring, Real.exp_add]
            ring
        _ ≤ 2 / C' * K := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hx := h.norm_mul_exp_le (hf.mul hT) (by positivity) hbound (x₁ : ℂ)
  simp only [Pi.mul_apply, hT1, mul_one, ofReal_im, abs_zero, mul_zero, Real.exp_zero] at hx
  rw [hC'R] at hx
  -- `1/4 ≤ |f(x₁)| ≤ C · 2/(16 (C + 1) K) · K = C/(8(C + 1)) < 1/8`
  have hlt : (C : ℝ) * (2 / (16 * (C + 1) * K) * K) < 1 / 4 := by
    rw [show (C : ℝ) * (2 / (16 * (C + 1) * K) * K) = C / (8 * (C + 1)) by
      field_simp; ring, div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- **Removing a point from a separated sampling set** (with `beurling_stability`): if `Λ` is
separated and sampling for `𝓑_τ`, so is `Λ ∖ {w₁}`. -/
theorem IsSampling.diff_singleton (hτ : 0 < τ) (hsep : IsSeparated Λ) (h : IsSampling τ Λ)
    (w₁ : ℂ) : IsSampling τ (Λ \ {w₁}) := by
  obtain ⟨δ, hδ, hs⟩ := beurling_stability τ hτ Λ hsep h
  obtain ⟨C, hC⟩ := isSampling_iff_exists_isSamplingConst.1 hs
  exact hC.diff_singleton hτ.le hδ w₁

end RemovePoint

/-! ## §6. Theorem 2, necessity (unconditional) -/

/-- **Theorem 2, necessity** (§6), as printed: `D⁻(Λ') > τ/π`. -/
theorem theorem2_necessity {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' :=
  theorem2_necessity_of_beurlingStability beurling_stability hτ Λ h

end OCS
