/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BandlimitedLipschitz.Defs
import AnalysisToolkit.PaleyWiener.Zeros
import BandlimitedLipschitz.BernsteinInequality
import OrtegaCerdaSeip.Bernstein.NormalFamily

/-!
# The spaces `B_τ` and `B¹_τ`

Working forms with real constants (`LipOn`, `SampWith`, `InterpWith`), Bernstein's inequality,
divided differences, normal families. See `blueprint/M01_Basic.md`.
-/

open Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BandLip

variable {τ K M ε : ℝ} {F f : ℂ → ℂ} {Λ : Set ℝ} {a : ℝ → ℂ}

/-- `a` is Lipschitz on `Λ` with constant `M`; for `M ≥ 0` this is `‖a‖ ≤ M` in `ℓ^∞_1(Λ)`. -/
def LipOn (Λ : Set ℝ) (a : ℝ → ℂ) (M : ℝ) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, ‖a x - a y‖ ≤ M * |x - y|

/-- `Λ` is sampling for `B¹_τ` with constant `K`. -/
def SampWith (τ : ℝ) (Λ : Set ℝ) (K : ℝ) : Prop :=
  ∀ F : ℂ → ℂ, MemLip τ F → ∀ M : ℝ, 0 ≤ M → LipOn Λ (fun x ↦ F x) M →
    ∀ x : ℝ, ‖deriv F x‖ ≤ K * M

/-- `Λ` is interpolating for `B¹_τ` with constant `K`. -/
def InterpWith (τ : ℝ) (Λ : Set ℝ) (K : ℝ) : Prop :=
  ∀ (a : ℝ → ℂ) (M : ℝ), 0 ≤ M → LipOn Λ a M →
    ∃ F : ℂ → ℂ, MemLip τ F ∧ (∀ x ∈ Λ, F x = a x) ∧ ∀ x : ℝ, ‖deriv F x‖ ≤ K * M

/-- An interpolation constant is not negative. -/
theorem InterpWith.nonneg {K : ℝ} (h : InterpWith τ Λ K) : 0 ≤ K := by
  obtain ⟨F, -, -, hF⟩ := h 0 1 zero_le_one (fun x _ y _ ↦ by simp)
  simpa using (norm_nonneg _).trans (hF 0)

/-! ### Auxiliary facts -/

/-- The derivative of an entire function is entire. -/
private lemma differentiable_deriv (hF : Differentiable ℂ F) : Differentiable ℂ (deriv F) :=
  differentiableOn_univ.1 (hF.differentiableOn.deriv isOpen_univ)

/-- The mean value inequality on the real line. -/
private lemma norm_sub_le_of_deriv_le (hF : Differentiable ℂ F)
    (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) (x y : ℝ) : ‖F x - F y‖ ≤ M * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (f := fun t : ℝ ↦ F t) (f' := fun t : ℝ ↦ deriv F t) (C := M)
    (fun t _ ↦ (hF t).hasDerivAt.comp_ofReal.hasDerivWithinAt) (fun t _ ↦ hM t) convex_univ
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- A constant belongs to `B_τ`. -/
private lemma memBernstein_const (hτ : 0 ≤ τ) (c : ℂ) : MemBernstein τ (fun _ ↦ c) :=
  ⟨differentiable_const c, isExpTypeLE_const hτ c, ‖c‖, fun _ ↦ le_rfl⟩

/-- An entire function with `|F'(z)| ≤ C e^{τ |Im z|}` grows at most like `C |z| e^{τ |z|}`. -/
private lemma norm_sub_apply_zero_le (hF : Differentiable ℂ F) (hτ : 0 ≤ τ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w, ‖deriv F w‖ ≤ C * Real.exp (τ * |w.im|)) (z : ℂ) :
    ‖F z - F 0‖ ≤ C * Real.exp (τ * ‖z‖) * ‖z‖ := by
  have h : ‖F z - F 0‖ ≤ C * Real.exp (τ * ‖z‖) * ‖z - 0‖ := by
    refine (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ hF w) (fun w hw ↦ (hb w).trans ?_)
      (Metric.mem_closedBall_self (norm_nonneg z)) (by simp)
    gcongr
    exact (Complex.abs_im_le_norm w).trans (by simpa using hw)
  rwa [sub_zero] at h

/-! ### The norms -/

/-- `‖F‖ ≤ M` if and only if `|F'| ≤ M` on `ℝ`. -/
theorem lipNorm_le_ofReal_iff (hM : 0 ≤ M) :
    lipNorm F ≤ ENNReal.ofReal M ↔ ∀ x : ℝ, ‖deriv F x‖ ≤ M := by
  simp only [lipNorm, iSup_le_iff, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM]

/-- The norm of `a` in `ℓ^∞_1(Λ)` is at most `M` if and only if `a` is `M`-Lipschitz on `Λ`. -/
theorem divDiffNorm_le_ofReal_iff (hM : 0 ≤ M) :
    divDiffNorm Λ a ≤ ENNReal.ofReal M ↔ LipOn Λ a M := by
  have key : ∀ x y : ℝ, x ≠ y →
      (‖(a y - a x) / ((y : ℂ) - x)‖ₑ ≤ ENNReal.ofReal M ↔ ‖a x - a y‖ ≤ M * |x - y|) := by
    intro x y hxy
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM, norm_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hxy.symm)),
      norm_sub_rev, abs_sub_comm]
  simp only [divDiffNorm, iSup_le_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy hxy ↦ (key x y hxy).2 (h x hx y hy)⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (key x y hxy).1 (h x hx y hy hxy)

/-- A function of `B¹_τ` has a finite norm. -/
theorem MemLip.lipNorm_ne_top (hF : MemLip τ F) : lipNorm F ≠ ∞ := by
  obtain ⟨C, hC⟩ := hF.2.2.2
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((lipNorm_le_ofReal_iff (le_max_right C 0)).2 fun x ↦ (hC x).trans (le_max_left _ _))

/-- The norm of `ℓ^∞_1(Λ)` is monotone in `Λ`. -/
theorem divDiffNorm_mono {Γ : Set ℝ} (h : Λ ⊆ Γ) : divDiffNorm Λ a ≤ divDiffNorm Γ a := by
  exact iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦
    le_iSup₂_of_le x (h hx) (le_iSup₂_of_le y (h hy) (le_iSup_of_le hxy le_rfl))

/-- The two definitions of `ℓ^∞_1(Λ)` (pp. 308–309) agree for an increasing sequence. -/
theorem seqDivDiffNorm_eq_divDiffNorm {l : ℤ → ℝ} (hl : StrictMono l) (a : ℝ → ℂ) :
    seqDivDiffNorm l (fun n ↦ a (l n)) = divDiffNorm (range l) a := by
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · exact le_iSup₂_of_le (l n) (mem_range_self n) (le_iSup₂_of_le (l (n + 1))
      (mem_range_self (n + 1)) (le_iSup_of_le (hl (lt_add_one n)).ne le_rfl))
  rcases eq_or_ne (seqDivDiffNorm l (fun n ↦ a (l n))) ∞ with h | h
  · simp [h]
  set M := (seqDivDiffNorm l (fun n ↦ a (l n))).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMe : ENNReal.ofReal M = seqDivDiffNorm l (fun n ↦ a (l n)) := ENNReal.ofReal_toReal h
  have step : ∀ n : ℤ, ‖a (l (n + 1)) - a (l n)‖ ≤ M * (l (n + 1) - l n) := by
    intro n
    have hpos : 0 < l (n + 1) - l n := sub_pos.2 (hl (lt_add_one n))
    have h1 : ‖(a (l (n + 1)) - a (l n)) / ((l (n + 1) : ℂ) - l n)‖ₑ ≤ ENNReal.ofReal M :=
      hMe ▸ le_iSup (fun n : ℤ ↦ ‖(a (l (n + 1)) - a (l n)) / ((l (n + 1) : ℂ) - l n)‖ₑ) n
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM, norm_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos] at h1
  have chain : ∀ m n : ℤ, m ≤ n → ‖a (l n) - a (l m)‖ ≤ M * (l n - l m) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Int.le.dest hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (a (l (m + k + 1))) (a (l (m + k))) (a (l m))
      linarith [step (m + k)]
  rw [← hMe, divDiffNorm_le_ofReal_iff hM]
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  rcases le_total m n with hmn | hmn
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hl.monotone hmn))]
    exact chain m n hmn
  · rw [abs_of_nonneg (sub_nonneg.2 (hl.monotone hmn))]
    exact chain n m hmn

/-- A function of `B¹_τ` has a finite norm in `ℓ^∞_1(Λ)`. -/
private lemma divDiffNorm_ne_top (hF : MemLip τ F) (Λ : Set ℝ) :
    divDiffNorm Λ (fun x ↦ F x) ≠ ∞ := by
  obtain ⟨C, hC⟩ := hF.2.2.2
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((divDiffNorm_le_ofReal_iff (le_max_right C 0)).2 fun x _ y _ ↦ ?_)
  exact norm_sub_le_of_deriv_le hF.1 (fun t ↦ (hC t).trans (le_max_left _ _)) x y

/-- The sampling inequality in `[0, ∞]`. -/
private lemma SampWith.lipNorm_le (h : SampWith τ Λ K) (hK : 0 ≤ K) (hF : MemLip τ F) :
    lipNorm F ≤ ENNReal.ofReal K * divDiffNorm Λ (fun x ↦ F x) := by
  have hd := ENNReal.ofReal_toReal (divDiffNorm_ne_top hF Λ)
  set M := (divDiffNorm Λ (fun x ↦ F x)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  rw [← hd, ← ENNReal.ofReal_mul hK, lipNorm_le_ofReal_iff (mul_nonneg hK hM)]
  exact h F hF M hM ((divDiffNorm_le_ofReal_iff hM).1 hd.ge)

/-- `Λ` is sampling if and only if it is sampling with some real constant. -/
theorem isSampling_iff_exists_sampWith : IsSampling τ Λ ↔ ∃ K : ℝ, 0 ≤ K ∧ SampWith τ Λ K := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, C.coe_nonneg, fun F hF M hM hL ↦ ?_⟩
    refine (lipNorm_le_ofReal_iff (mul_nonneg C.coe_nonneg hM)).1 ?_
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact (hC F hF).trans (by gcongr; exact (divDiffNorm_le_ofReal_iff hM).2 hL)
  · rintro ⟨K, hK, h⟩
    exact ⟨K.toNNReal, fun F hF ↦ h.lipNorm_le hK hF⟩

/-- The sampling constant is at most `K` if and only if `Λ` is sampling with constant `K`; the
infimum is attained. -/
theorem samplingConst_le_ofReal_iff (hK : 0 ≤ K) :
    samplingConst τ Λ ≤ ENNReal.ofReal K ↔ SampWith τ Λ K := by
  refine ⟨fun h F hF M hM hL x ↦ ?_, fun h ↦ sInf_le fun F hF ↦ h.lipNorm_le hK hF⟩
  have key : ∀ K' : ℝ, K < K' → ‖deriv F x‖ ≤ K' * M := by
    intro K' hK'
    have hK'0 : 0 ≤ K' := hK.trans hK'.le
    obtain ⟨C, hC, hCK⟩ := sInf_lt_iff.1
      (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hK.trans_lt hK')).2 hK'))
    refine (lipNorm_le_ofReal_iff (mul_nonneg hK'0 hM)).1 ?_ x
    rw [ENNReal.ofReal_mul hK'0]
    exact (hC F hF).trans (mul_le_mul' hCK.le ((divDiffNorm_le_ofReal_iff hM).2 hL))
  have hlim : Tendsto (fun K' : ℝ ↦ K' * M) (𝓝[>] K) (𝓝 (K * M)) :=
    (tendsto_id.mul_const M).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- `Λ` is sampling if and only if its sampling constant is finite. -/
theorem isSampling_iff_samplingConst_ne_top : IsSampling τ Λ ↔ samplingConst τ Λ ≠ ∞ := by
  constructor
  · intro h
    obtain ⟨K, hK, hS⟩ := isSampling_iff_exists_sampWith.1 h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((samplingConst_le_ofReal_iff hK).2 hS)
  · intro h
    exact isSampling_iff_exists_sampWith.2 ⟨_, ENNReal.toReal_nonneg,
      (samplingConst_le_ofReal_iff ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal h).ge⟩

/-- A set which is interpolating with a constant is interpolating. -/
theorem InterpWith.isInterpolating (h : InterpWith τ Λ K) : IsInterpolating τ Λ := by
  intro a ha
  have hM : 0 ≤ (divDiffNorm Λ a).toReal := ENNReal.toReal_nonneg
  obtain ⟨F, hF, hFa, -⟩ := h a _ hM
    ((divDiffNorm_le_ofReal_iff hM).1 (ENNReal.ofReal_toReal ha).ge)
  exact ⟨F, hF, hFa⟩

/-! ### Algebra of the spaces -/

/-- The derivative of a function of `B_τ` belongs to `B_τ`. -/
protected theorem MemBernstein.deriv (hτ : 0 ≤ τ) (hf : MemBernstein τ f) :
    MemBernstein τ (deriv f) := by
  obtain ⟨hd, ht, M, hM⟩ := hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨differentiable_deriv hd, ht.deriv hd, M * Real.exp τ, fun x ↦ ?_⟩
  have h : ∀ z ∈ Metric.sphere (x : ℂ) 1, ‖f z‖ ≤ M * Real.exp τ := by
    intro z hz
    refine (ht.norm_le_mul_exp_abs_im hd hM z).trans ?_
    have him : |z.im| ≤ 1 := by
      have h1 := Complex.abs_im_le_norm (z - x)
      rw [← dist_eq_norm, Metric.mem_sphere.1 hz] at h1
      simpa using h1
    gcongr
    exact mul_le_of_le_one_right hτ him
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd.diffContOnCl h

/-- p. 308: `B_τ ⊆ B¹_τ`. -/
theorem MemBernstein.memLip (hτ : 0 ≤ τ) (hf : MemBernstein τ f) : MemLip τ f :=
  ⟨hf.1, hf.deriv hτ⟩

/-- p. 308: `f(x) = x` belongs to `B¹_τ`. -/
theorem memLip_id (hτ : 0 ≤ τ) : MemLip τ (fun z ↦ z) := by
  refine ⟨differentiable_id, ?_⟩
  rw [deriv_id'']
  exact memBernstein_const hτ 1

/-- p. 308: `f(x) = x` does not belong to `B_τ`. -/
theorem not_memBernstein_id : ¬ MemBernstein τ (fun z ↦ z) := by
  rintro ⟨-, -, M, hM⟩
  have h := hM (|M| + 1)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  linarith [le_abs_self M]

/-- Constants belong to `B¹_τ`. -/
theorem memLip_const (hτ : 0 ≤ τ) (c : ℂ) : MemLip τ (fun _ ↦ c) := by
  refine ⟨differentiable_const c, ?_⟩
  rw [deriv_const']
  exact memBernstein_const hτ 0

/-- `B¹_τ` is closed under addition. -/
theorem MemLip.add {G : ℂ → ℂ} (hF : MemLip τ F) (hG : MemLip τ G) :
    MemLip τ (fun z ↦ F z + G z) := by
  have h : deriv (fun z ↦ F z + G z) = fun z ↦ deriv F z + deriv G z :=
    funext fun z ↦ deriv_fun_add (hF.1 z) (hG.1 z)
  obtain ⟨hFd, hFt, C, hC⟩ := hF.2
  obtain ⟨hGd, hGt, D, hD⟩ := hG.2
  refine ⟨hF.1.add hG.1, ?_⟩
  rw [h]
  exact ⟨hFd.add hGd, hFt.add hGt, C + D,
    fun x ↦ (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

/-- `B¹_τ` is closed under multiplication by constants. -/
theorem MemLip.const_mul (hF : MemLip τ F) (c : ℂ) : MemLip τ (fun z ↦ c * F z) := by
  have h : deriv (fun z ↦ c * F z) = fun z ↦ c * deriv F z :=
    funext fun z ↦ deriv_const_mul c (hF.1 z)
  obtain ⟨hFd, hFt, C, hC⟩ := hF.2
  refine ⟨hF.1.const_mul c, ?_⟩
  rw [h]
  refine ⟨hFd.const_mul c, hFt.const_smul c, ‖c‖ * C, fun x ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- Translations and dilations: `z ↦ F (r z + s)` is in `B¹_{r τ}`. -/
theorem MemLip.comp_affine (hF : MemLip τ F) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MemLip (r * τ) (fun z ↦ F (r * z + s)) := by
  have hd : ∀ z : ℂ, HasDerivAt (fun z ↦ F (r * z + s)) (r * deriv F (r * z + s)) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ ↦ (r : ℂ) * z + s) r z := by
      simpa using ((hasDerivAt_id z).const_mul (r : ℂ)).add_const (s : ℂ)
    rw [mul_comm]
    exact (hF.1 _).hasDerivAt.comp z h1
  have h : deriv (fun z ↦ F (r * z + s)) = fun z ↦ (r : ℂ) * deriv F (r * z + s) :=
    funext fun z ↦ (hd z).deriv
  obtain ⟨hFd, hFt, C, hC⟩ := hF.2
  refine ⟨fun z ↦ (hd z).differentiableAt, ?_⟩
  rw [h]
  have ht := ((hFt.comp_add_const (s : ℂ)).comp_const_mul (r : ℂ)).const_smul (r : ℂ)
  rw [Complex.norm_of_nonneg hr.le] at ht
  refine ⟨(hFd.comp ((differentiable_id.const_mul _).add_const _)).const_mul _, ht, r * C,
    fun x ↦ ?_⟩
  rw [norm_mul, Complex.norm_of_nonneg hr.le, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact mul_le_mul_of_nonneg_left (hC _) hr.le

/-- `z ↦ conj (F (conj z))` is in `B¹_τ`. -/
theorem MemLip.conj_conj (hF : MemLip τ F) :
    MemLip τ (fun z ↦ (starRingEnd ℂ) (F ((starRingEnd ℂ) z))) := by
  have hd : ∀ z : ℂ, HasDerivAt (fun z ↦ (starRingEnd ℂ) (F ((starRingEnd ℂ) z)))
      ((starRingEnd ℂ) (deriv F ((starRingEnd ℂ) z))) z := by
    intro z
    have h := (hF.1 ((starRingEnd ℂ) z)).hasDerivAt.conj_conj
    rwa [Complex.conj_conj] at h
  have h : deriv (fun z ↦ (starRingEnd ℂ) (F ((starRingEnd ℂ) z))) =
      fun z ↦ (starRingEnd ℂ) (deriv F ((starRingEnd ℂ) z)) := funext fun z ↦ (hd z).deriv
  obtain ⟨hFd, hFt, C, hC⟩ := hF.2
  refine ⟨fun z ↦ (hd z).differentiableAt, ?_⟩
  rw [h]
  refine ⟨fun z ↦ ?_, hFt.conj_conj, C, fun x ↦ ?_⟩
  · have h2 := (hFd ((starRingEnd ℂ) z)).hasDerivAt.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.differentiableAt
  · rw [Complex.norm_conj, Complex.conj_ofReal]
    exact hC x

/-- `B¹_τ` increases with the type `τ`. -/
theorem MemLip.mono {σ : ℝ} (hF : MemLip τ F) (h : τ ≤ σ) : MemLip σ F :=
  ⟨hF.1, hF.2.1, hF.2.2.1.mono h, hF.2.2.2⟩

/-- A function of `B¹_τ` has exponential type at most `τ`. -/
theorem MemLip.isExpTypeLE (hτ : 0 ≤ τ) (hF : MemLip τ F) : IsExpTypeLE τ F := by
  obtain ⟨hFd, hFt, C, hC⟩ := hF.2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  intro ε hε
  refine ⟨‖F 0‖ + C / ε, fun z ↦ ?_⟩
  have h1 := norm_sub_apply_zero_le hF.1 hτ hC0 (hFt.norm_le_mul_exp_abs_im hFd hC) z
  have h2 : ‖z‖ ≤ Real.exp (ε * ‖z‖) / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    linarith [Real.add_one_le_exp (ε * ‖z‖)]
  have h3 : 1 ≤ Real.exp ((τ + ε) * ‖z‖) := Real.one_le_exp (by positivity)
  calc ‖F z‖ ≤ ‖F 0‖ + ‖F z - F 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖F 0‖ * Real.exp ((τ + ε) * ‖z‖) +
        C * Real.exp (τ * ‖z‖) * (Real.exp (ε * ‖z‖) / ε) :=
      add_le_add (le_mul_of_one_le_right (norm_nonneg _) h3)
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    _ = (‖F 0‖ + C / ε) * Real.exp ((τ + ε) * ‖z‖) := by
      rw [add_mul τ, Real.exp_add]
      ring

/-- An entire function of type at most `τ` with bounded derivative on `ℝ` is in `B¹_τ`. -/
theorem memLip_of_isExpTypeLE (hd : Differentiable ℂ F) (ht : IsExpTypeLE τ F)
    (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) : MemLip τ F := by
  exact ⟨hd, differentiable_deriv hd, ht.deriv hd, M, hM⟩

/-! ### Inequalities -/

/-- **Bernstein's inequality**, with the sharp constant. -/
theorem MemBernstein.norm_deriv_le (hτ : 0 ≤ τ) (hf : MemBernstein τ f)
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) : ‖_root_.deriv f x‖ ≤ τ * M := by
  obtain ⟨hd, ht, -⟩ := hf
  rcases hτ.eq_or_lt with rfl | hτ'
  · have hb : ∀ z, ‖f z‖ ≤ M := fun z ↦ by
      simpa using ht.norm_le_mul_exp_abs_im hd hM z
    have hc : f = fun _ ↦ f 0 := funext fun z ↦ hd.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨M, forall_mem_range.2 hb⟩) z 0
    rw [hc]
    simp
  have hπ := Real.pi_pos
  set r : ℝ := Real.pi / τ with hr
  have hr0 : 0 < r := div_pos hπ hτ'
  have hg : Differentiable ℂ (fun z ↦ f (r * z)) := hd.comp (differentiable_id.const_mul _)
  have hgt : IsExpTypeLE Real.pi (fun z ↦ f (r * z)) := by
    have h := ht.comp_const_mul (r : ℂ)
    rwa [Complex.norm_of_nonneg hr0.le, hr, div_mul_cancel₀ _ hτ'.ne', ← hr] at h
  have h := BernsteinPi.norm_deriv_le hg hgt (M := M)
    (fun y ↦ by rw [← Complex.ofReal_mul]; exact hM _) (x / r)
  have hder : _root_.deriv (fun z ↦ f (r * z)) ((x / r : ℝ) : ℂ) = r * _root_.deriv f x := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [deriv_comp_mul_left, smul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ hr']
  rw [hder, norm_mul, Complex.norm_of_nonneg hr0.le] at h
  have e : r * (τ * M) = Real.pi * M := by
    rw [hr]
    field_simp
  exact le_of_mul_le_mul_left (e ▸ h) hr0

/-- If `|F'| ≤ M` on `ℝ`, then `|F'(z)| ≤ M e^{τ |Im z|}`. -/
theorem MemLip.norm_deriv_le (hF : MemLip τ F) (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) (z : ℂ) :
    ‖deriv F z‖ ≤ M * Real.exp (τ * |z.im|) := by
  exact hF.2.2.1.norm_le_mul_exp_abs_im hF.2.1 hM z

/-- If `|F'| ≤ M` on `ℝ`, then `F` is `M`-Lipschitz on `ℝ`. -/
theorem MemLip.norm_sub_le (hF : MemLip τ F) (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) (x y : ℝ) :
    ‖F x - F y‖ ≤ M * |x - y| := by
  exact norm_sub_le_of_deriv_le hF.1 hM x y

/-- If `|F'| ≤ M` on `ℝ`, then `F` is Lipschitz on the strip `|Im z| ≤ A`, with constant `M e^{τ
A}`. -/
theorem MemLip.norm_sub_le_strip (hτ : 0 ≤ τ) (hF : MemLip τ F) (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M)
    {A : ℝ} {z w : ℂ} (hz : |z.im| ≤ A) (hw : |w.im| ≤ A) :
    ‖F z - F w‖ ≤ M * Real.exp (τ * A) * ‖z - w‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hs : Convex ℝ (Complex.imLm ⁻¹' Icc (-A) A) := (convex_Icc _ _).linear_preimage _
  refine hs.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hF.1 u) (fun u hu ↦ ?_)
    (abs_le.1 hw) (abs_le.1 hz)
  refine (hF.norm_deriv_le hM u).trans ?_
  gcongr
  exact abs_le.2 hu

/-- p. 309: the restriction to `Λ` of `F ∈ B¹_τ` is in `ℓ^∞_1(Λ)`. -/
theorem MemLip.divDiffNorm_le (hF : MemLip τ F) (Λ : Set ℝ) :
    divDiffNorm Λ (fun x ↦ F x) ≤ lipNorm F := by
  have hL := ENNReal.ofReal_toReal hF.lipNorm_ne_top
  have hM : 0 ≤ (lipNorm F).toReal := ENNReal.toReal_nonneg
  refine le_of_le_of_eq ((divDiffNorm_le_ofReal_iff hM).2 fun x _ y _ ↦ ?_) hL
  exact hF.norm_sub_le ((lipNorm_le_ofReal_iff hM).1 hL.ge) x y

/-- **Perturbation of a divided difference**: if the two points move at most `ε`, the divided
difference of `F` moves at most `τ ε ‖F‖`. This is the common core of Claims 3, 4 and 6. -/
theorem MemLip.norm_divDiff_sub_divDiff_le (hτ : 0 ≤ τ) (hF : MemLip τ F)
    (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M) {x y x' y' : ℝ} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (hx : |x - x'| ≤ ε) (hy : |y - y'| ≤ ε) :
    ‖(F y - F x) / ((y : ℂ) - x) - (F y' - F x') / ((y' : ℂ) - x')‖ ≤ τ * ε * M := by
  have hF' : Differentiable ℂ (deriv F) := hF.2.1
  have hlip : ∀ u v : ℝ, ‖deriv F u - deriv F v‖ ≤ τ * M * |u - v| :=
    norm_sub_le_of_deriv_le hF' (hF.2.norm_deriv_le hτ hM)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hc : ∀ u v : ℝ, Continuous fun t : ℝ ↦ deriv F ((u + t * (v - u) : ℝ) : ℂ) :=
    fun u v ↦ hF'.continuous.comp (by fun_prop)
  have rep : ∀ u v : ℝ, u ≠ v → (F v - F u) / ((v : ℂ) - u) =
      ∫ t in (0 : ℝ)..1, deriv F ((u + t * (v - u) : ℝ) : ℂ) := by
    intro u v huv
    have hne : (v : ℂ) - u ≠ 0 := sub_ne_zero.2 (by exact_mod_cast huv.symm)
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ F ((u + t * (v - u) : ℝ) : ℂ))
        (deriv F ((u + t * (v - u) : ℝ) : ℂ) * ((v : ℂ) - u)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ ↦ ((u + t * (v - u) : ℝ) : ℂ)) ((v : ℂ) - u) t := by
        simpa using (((hasDerivAt_id t).mul_const (v - u)).const_add u).ofReal_comp
      exact (hF.1 _).hasDerivAt.comp t h1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ ↦ hd t)
      (((hc u v).mul continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const] at h
    rw [div_eq_iff hne, h]
    simp
  rw [rep x y hxy, rep x' y' hxy', ← intervalIntegral.integral_sub
    ((hc x y).intervalIntegrable _ _) ((hc x' y').intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := τ * ε * M)
    fun t ht ↦ ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  have hb : |(x + t * (y - x)) - (x' + t * (y' - x'))| ≤ ε := by
    have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    calc |(x + t * (y - x)) - (x' + t * (y' - x'))|
        = |(1 - t) * (x - x') + t * (y - y')| := by congr 1; ring
      _ ≤ (1 - t) * |x - x'| + t * |y - y'| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg ht.1.le]
      _ ≤ (1 - t) * ε + t * ε := by gcongr; exact ht.1.le
      _ = ε := by ring
  refine (hlip _ _).trans ?_
  rw [mul_right_comm τ ε M]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg hτ hM0)

/-- Division by a zero: `F(z) / (z - t)` is in `B_τ`, bounded by `‖F‖` on `ℝ`. -/
theorem MemLip.dslope_memBernstein (hτ : 0 ≤ τ) (hF : MemLip τ F) (hM : ∀ x : ℝ, ‖deriv F x‖ ≤ M)
    {t : ℝ} (ht : F t = 0) :
    MemBernstein τ (dslope F t) ∧ ∀ x : ℝ, ‖dslope F t x‖ ≤ M := by
  have hb : ∀ x : ℝ, ‖_root_.dslope F t x‖ ≤ M := by
    intro x
    rcases eq_or_ne x t with rfl | hxt
    · rw [dslope_same]
      exact hM x
    have hxt' : (x : ℂ) ≠ t := by exact_mod_cast hxt
    have h := hF.norm_sub_le hM x t
    rw [ht, sub_zero] at h
    rw [dslope_of_ne _ hxt', slope_def_field, ht, sub_zero, norm_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hxt))]
    exact h
  have hd : Differentiable ℂ (_root_.dslope F t) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hF.1.differentiableOn)
  exact ⟨⟨hd, (hF.isExpTypeLE hτ).dslope hF.1 _, M, hb⟩, hb⟩

/-! ### Normal families -/

/-- **Normal families in `B¹_τ`.** Along an ultrafilter, functions with `‖F i‖ ≤ M` and
`|F i 0| ≤ A` converge locally uniformly, with their derivatives, to a function of `B¹_τ` with
the same bounds. -/
theorem MemLip.exists_tendstoLocallyUniformly {ι : Type*} (𝒰 : Ultrafilter ι) (hτ : 0 ≤ τ)
    {F : ι → ℂ → ℂ} (hF : ∀ i, MemLip τ (F i)) {A : ℝ}
    (hM : ∀ i, ∀ x : ℝ, ‖deriv (F i) x‖ ≤ M) (hA : ∀ i, ‖F i 0‖ ≤ A) :
    ∃ G : ℂ → ℂ, MemLip τ G ∧ (∀ x : ℝ, ‖deriv G x‖ ≤ M) ∧
      TendstoLocallyUniformly F G (𝒰 : Filter ι) ∧
      TendstoLocallyUniformly (fun i ↦ deriv (F i)) (deriv G) (𝒰 : Filter ι) := by
  obtain ⟨i₀⟩ : Nonempty ι := 𝒰.neBot.nonempty_of_mem univ_mem |>.to_type
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i₀ 0)
  have hbound : ∀ i, ∀ z ∈ (univ : Set ℂ), ‖F i z‖ ≤ A + M * Real.exp (τ * ‖z‖) * ‖z‖ := by
    intro i z _
    have h1 := norm_sub_apply_zero_le (hF i).1 hτ hM0 ((hF i).norm_deriv_le (hM i)) z
    exact (norm_le_norm_add_norm_sub' _ (F i 0)).trans (add_le_add (hA i) h1)
  obtain ⟨G, hGd, -, hG⟩ := OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰 isOpen_univ
    (fun i ↦ (hF i).1.differentiableOn) (by fun_prop) hbound
  have hG' := hG.deriv (.of_forall fun i ↦ (hF i).1.differentiableOn) isOpen_univ
  have hGd' : Differentiable ℂ G := differentiableOn_univ.1 hGd
  have hb : ∀ z : ℂ, ‖deriv G z‖ ≤ M * Real.exp (τ * |z.im|) := fun z ↦
    le_of_tendsto (hG'.tendsto_at (mem_univ z)).norm
      (.of_forall fun i ↦ (hF i).norm_deriv_le (hM i) z)
  have hbR : ∀ x : ℝ, ‖deriv G x‖ ≤ M := fun x ↦ by simpa using hb x
  exact ⟨G, ⟨hGd', differentiable_deriv hGd', isExpTypeLE_of_norm_le_im hτ hb, M, hbR⟩, hbR,
    tendstoLocallyUniformlyOn_univ.1 hG, tendstoLocallyUniformlyOn_univ.1 hG'⟩

end BandLip
