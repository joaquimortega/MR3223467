# M07 — `InterpolationNecessity.lean` (Claims 7, 8, 9; necessity in Theorem 1)

Dependencies: M01–M06.

1. **Ultralimits.** `Γ = ultraLimit 𝒰 L`. If the `L i` are `δ`-separated and `x ≠ y` are in `Γ`: for `ε < |x-y|/2` there are `x_i, y_i ∈ L i`, `ε`-close to `x`, `y`, hence different, so `|x-y| ≥ δ - 2ε`; let `ε → 0`. *Compactness*: if `y_i ∈ L i` for `𝒰`-almost all `i` and `|y_i| ≤ R`, then `y_i → y` along `𝒰` and `y ∈ Γ`.
2. **`InterpWith.ultraLimit`.** `Γ` is closed (separated). Let `a` on `Γ` have constant `M`, `b` its extension to `ℝ` (M02.6). `F_i ∈ B¹_τ` solves `F_i = b` on `L i`, `|F_i'| ≤ KM`. If `Γ = ∅` nothing to prove. Fix `γ₀ ∈ Γ`, `y_i ∈ L i`, `y_i → γ₀`: `|F_i(0)| ≤ |b(y_i)| + KM|y_i|` is bounded for almost all `i` (put `F_i = 0` for the others). The limit `F` satisfies, for `γ ∈ Γ` and `L i ∋ y_i → γ`,
   `F(γ) = lim F_i(y_i) = lim b(y_i) = b(γ) = a(γ)` (locally uniform convergence).
3. **Claim 8.** Let `Γ ∈ W(Λ)`, `Λ + x_k ⇀ Γ` in the sense of the paper. Take a free ultrafilter on `ℕ`. For `γ ∈ Γ` and `N = |γ| + 1`: for `ε < 1/2` the point of `((Λ+x_k) ∩ [-N,N]) ∪ {±N}` that is `ε`-close to `γ` is not `±N`. So `Γ ⊆ ultraLimit`, and Claim 10 and 2 finish. (Translates of `Λ` have the same constant.)
4. **`exists_ne_zero`** (`ρ_Λ(ξ) > 0`). First: *there is `F ≠ 0` in `B¹_τ` that vanishes on `Λ`.* Otherwise `Λ ≠ ∅` and the solution of an interpolation problem is unique, so for every `F ∈ B¹_τ`, `|F'| ≤ K M` with `M` the constant of `F|_Λ`: `Λ` is sampling. By Claim 2, `D⁻(Λ) > τ/π`. Remove a point `λ₁`: `D⁻(Λ \ {λ₁}) > τ/π`, so `Λ \ {λ₁}` is sampling (M05). Let `F ∈ B¹_τ` have values `1` at `λ₁` and `0` on the rest
   (`Λ` is separated, so these data are Lipschitz). Then `F' = 0`, `F` is constant, and `Λ \ {λ₁} ≠ ∅`: contradiction. (One point is enough, the paper removes three.) Now let `F ≠ 0` vanish on `Λ`, with a zero of order `m` at `ξ ∉ Λ`. If `m = 0` we are done; otherwise divide `m` times by `z - ξ` (`dslope_memBernstein`, `MemBernstein.memLip`); the quotient vanishes on `Λ` and not at `ξ`.
5. **`IsInterpolating.insert`**: `h = F/F(ξ)`; the data `a` on `Λ ∪ {ξ}`: solve on `Λ` and add `(a(ξ) - G(ξ))h`.
6. **Claim 9, uniform** (N-10, N-11). Suppose false: for every `n` there are `L_n` (`δ`-separated, `InterpWith K`) and `ξ_n`, `dist(ξ_n, L_n) ≥ d`, such that `|F(ξ_n)| < 1/n` for all `F ∈ B¹_τ` with `F = 0` on `L_n`, `|F'| ≤ 1`. Translate so that `ξ_n = 0`. Take a free ultrafilter, `Γ = ultraLimit`. `Γ` is `δ`-separated, `InterpWith K` (2), and `|γ| ≥ d` for `γ ∈ Γ`.
   Choose three points `t₁, t₂, t₃ ∉ Γ ∪ {0}`. By 5 (three times) `Γ' = Γ ∪ {t₁,t₂,t₃}` is interpolating and separated, and by 4 there is `F ∈ B¹_τ`, `F = 0` on `Γ'`, `F(0) ≠ 0`. `G(z) = F(z)/((z-t₁)(z-t₂)(z-t₃)) ∈ B_τ`, `G = 0` on `Γ`, `G(0) ≠ 0`, `|G(x)| ≤ C/(1+x²)`.
   *Claim*: `s_n = sup_{L_n} (1+|x|)|G(x)| → 0` along the ultrafilter. For `|x| ≥ R` it is at most `2C/R`. If for almost all `n` there were `y_n ∈ L_n`, `|y_n| ≤ R`, `|G(y_n)| ≥ c > 0`, then `y_n → y ∈ Γ` and `|G(y)| ≥ c`, false.
   If `L_n ≠ ∅`, let `y_n ∈ L_n`, `|y_n| ≤ 1 + inf_{L_n}|x|`. Then `|G| ≤ 2 s_n/(1+|y_n|)` on `L_n`, so the Lipschitz constant of `G|_{L_n}` is at most `4s_n/(δ(1+|y_n|))`. Let `H_n` solve `H_n = G` on `L_n`: `|H_n'| ≤ 4Ks_n/(δ(1+|y_n|))` and `|H_n(0)| ≤ |G(y_n)| + |y_n| 4Ks_n/(δ(1+|y_n|)) ≤ (2 + 4K/δ)s_n → 0`. If `L_n = ∅`, `H_n = 0`.
   `Φ_n = G - H_n` vanishes on `L_n`, `|Φ_n'| ≤ C'`, `|Φ_n(0)| → |G(0)| > 0`: contradiction with `|Φ_n(0)|/C' < 1/n`.
   (With two points `t₁, t₂`, as in the paper, `|G| ≤ C/(1+|x|)` and the argument needs points of `L_n` at bounded distance of `0`.)
7. **Claim 9** for one sequence: 6 and `exists_interpWith`; take half the constant for the strict inequality.
8. **Claim 7, uniform.** With `κ` of 6, `F` with `F = 0` on `Λ`, `|F'| ≤ 1`, `|F(ξ)| ≥ κ`; `h = F/F(ξ)`, `|h'| ≤ 1/κ`. For data `a` with constant `M` on `Λ ∪ {ξ}`, `G` solution on `Λ`, `λ ∈ Λ` with `|ξ-λ| ≤ D`: `|a(ξ) - G(ξ)| ≤ |a(ξ) - a(λ)| + |G(λ) - G(ξ)| ≤ (1+K)MD`. `G + (a(ξ) - G(ξ))h` has constant `K' = K + (1+K)D/κ`.
9. **Dual functions.** `Λ` `α`-separated (take `α ≤ 1`), constant `K`. For `λ ∈ Λ`: `ξ₋ = λ - α/8`, `ξ₊ = λ + α/8`, `ξ₁ = λ + α/4`. Mutual distances and distances to `Λ` are at least `α/8`, and to `λ` at most `α/4`. Apply 8 three times, each time with separation `α/8`: `Λ_λ = Λ ∪ {ξ₋,ξ₊,ξ₁}` has a constant `K₃` independent of `λ` — here the uniformity in the sequence is needed (N-10).
   The data `1` at `λ`, `0` elsewhere have constant `8/α`: `g ∈ B¹_τ`, `|g'| ≤ 8K₃/α =: M`. `f(z) = c g(z)/((z-ξ₋)(z-ξ₊)(z-ξ₁))`, `c = (λ-ξ₋)(λ-ξ₊)(λ-ξ₁) = α³/256` (up to sign), so `f(λ) = 1` and `f = 0` on `Λ \ {λ}`. `f ∈ B_τ` by `dslope_memBernstein` and `MemBernstein.memLip`.
   Bound: for `|x-λ| ≥ α`, `|x-ξ| ≥ (3/4)|x-λ|` for the three points and `|g(x)| ≤ M|x-ξ₋|`, so `|f(x)| ≤ 2cM/|x-λ|²`. For `|x-λ| < α`: the maximum principle on the disc `|z-λ| ≤ 2α`, on whose boundary the factors are `≥ α` and `|g(z)| ≤ 4αMe^{2τα}`. Or: three divided differences, `|dslope| ≤ sup|·'|`, each bounded by Bernstein.
10. **`exists_memBernstein`** (p. 313). For finite `T ⊆ Λ` let `F_T = ∑_{λ∈T} b(λ) f_λ`, `|F_T(x)| ≤ M ∑_λ C/(1+|x-λ|²) ≤ C'` uniformly in `x` and `T` (`Λ` separated: AnalysisToolkit `IsSeparatedFor.exists_tsum_one_add_dist_rpow_le` or `sum_inv_sq_le_of_separated`). `F_T = b` on `T`. A limit along an ultrafilter on finite subsets finer than `atTop` interpolates `b`.
11. **Necessity.** `Λ` interpolating: Claim 5 gives `2η`; Claim 6 a separated interpolating `shiftSecond Λ η ε` with the same `D⁺`; 10 and `beurling_interpolation` give `D⁺ < τ/π`.

**Degenerate cases.** `InterpWith τ Λ K` implies `0 ≤ K` (`InterpWith.nonneg`), so negative constants do not matter when `Γ = ∅` (step 2; `ι` is not empty because it has an ultrafilter) and in step 6. In step 8 take `K' = max 0 (K + (1+K)D/κ)`.
Compiled proofs of the choice of two different neighbours (M04.4) and of M02.1 are in `scratch/rvA_2.lean` of the main folder.

## Implementation notes

* `InterpWith.ultraLimit` needs no separation: the limit set is always closed (`isClosed_ultraLimit`).
* `exists_forall_le_norm` (Claim 9) is stated uniformly in the sequence, which is what the proof of the dual functions
  needs. The paper divides by two linear factors; three are used here (N-11), so that the decay `C / (1 + x²)` gives the
  estimate for points of `L n` far from the origin.
* `exists_dual_functions`: the bound of `f_λ` comes from Bernstein's inequality applied to the successive quotients
  (`exists_quotient_three`), without the maximum principle.
* `IsInterpolating.of_mem_weakLimits` (Claim 8) keeps the hypothesis `IsSeparated Λ` of the paper, which the proof does
  not use.
