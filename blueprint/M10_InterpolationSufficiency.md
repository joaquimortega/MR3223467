# M10 — `InterpolationSufficiency.lean` (Lemma 1, Claim 11, sufficiency in Theorem 1)

Dependencies: M01, M02, M03 (`beurling_interpolation`), M06 (Claim 10), M08, M09.

1. **Elementary solutions.** `S, Z` from `exists_isMultiplier` for `range l`; `δ` the separation of `range l`. The set `P = range l ∪ Re Z` has a bounded number of points in intervals of length one. By M02.3 there are `κ > 0` (`κ ≤ 1/2`) and `c_k ∈ [l k + κ, l k + δ - κ]` with `|c_k - p| ≥ κ` for `p ∈ P`: every line `Re z = c`, `|c - c_k| ≤ κ/2`, is at distance `≥ κ/2` from all the zeros used in the lower bound
   (the paper takes `λ_k + α/10`, which may meet `Σ`: N-13). Choose `σ_k ∈ Z` with `|σ_k - l k| ≤ G`. The function `q_k(z) = S(z)/(z - σ_k)` (`dslope S σ_k`) plays the role of `S_{λ_k}(z)/(z - (λ_k + i))`: this makes `S_λ` explicit, `S_λ(z) = S(z)(z - λ - i)/(z - σ)` (N-13). Uniformly in `k`:
   * `|q_k(z)| ≤ C e^{τ|Im z|}/(1 + |z - σ_k|)` (for `|z-σ_k| ≥ 1` clear; inside, maximum principle) `≤ C'e^{τ|Im z|}/(1+|Re z - l k|)`;
   * on the strip `|Re z - c_k| ≤ κ/2`: `|q_k(z)| ≥ c e^{τ|Im z|}/|z - σ_k| ≥ A⁻¹ e^{(τ/2)|Im z|}`.
   `exists_block` with `b = τ/2` gives `Φ`, and `Φ_k = Φ - Φ(0)`. `q_k(l j) = 0` (`σ_k` is not real), so `Φ(l j) = 1_{l j > c_k}`: `0` for `j ≤ k`, `1` for `j > k` (this is (10), true for `Φ` and not for `Φ_k`: N-13), and (11) follows.
   *Derivative.* Given `z`, one of the lines `c = c_k ± κ/2` has `|Re z - c| ≥ κ/2`; in the disc `|w - z| ≤ κ/4` the function `Φ - 1_{Re > c}` is `lineCauchy q_k c`, of modulus `≤ C|q_k(w)|/|Re w - c| ≤ C'' e^{τ|Im z|}/(1+|Re z - l k|)²`. Cauchy's inequality gives the bound of the statement. On `ℝ` it is bounded, so `Φ_k ∈ B¹_τ` (type: from the bound of the derivative).
   This replaces the three sums `Σ₁, Σ₂, Σ₃` and the set `E` of (13), which does not have the property claimed in the paper (N-14).
2. **Claim 11.** `∑_k |b_k||Φ_k'(z)| ≤ MC e^{τ|Im z|} ∑_k 1/(1+|Re z - l k|²) ≤ C' e^{τ|Im z|}`, since `range l` is separated. The partial sums of `∑ b_kΦ_k` have derivatives bounded by `C'e^{τ|Im z|}`, and the series `∑ b_kΦ_k'` converges uniformly on compact sets (for `|Re z| ≤ R` the terms are `O(1/(1+ (|l k| - R)₊²))`). With `Φ_k(0) = 0` the series of the `Φ_k` also: `|Φ_k(z)| ≤ |z| sup_{[0,z]}|Φ_k'|` (Weierstrass test).
   `F' = ∑b_kΦ_k'`, so `|F'| ≤ C'` on `ℝ` and `F ∈ B¹_τ`. Differences: finite sums, limit.
3. **Lemma 1.** `D⁻(Λ) > 0` gives gaps `≤ G` and `Λ` unbounded in both directions; `Λ = range l` (M02.2). Data `a`, constant `M`: `b_k = a(l(k+1)) - a(l k)`, `|b_k| ≤ MG`. `F` from 2 satisfies `F - a` constant on `Λ` (induction on `ℤ`); subtract the constant (N-13).
4. **`isInterpolating_union`** (trick of [2]). `S` from `exists_isMultiplier` for `Γ₁` and the type `τ/2`: `D⁺(Γ₁) < (τ/2)/π`. Data `a` on `Γ₁ ∪ Γ₂` with constant `M`. `H₁ ∈ B¹_{τ/2}`, `H₁ = a` on `Γ₁`, `|H₁'| ≤ M₁`. For `μ ∈ Γ₂` let `μ' ∈ Γ₁` be a nearest point, `0 ≤ |μ-μ'| ≤ R` (if `μ ∈ Γ₁` the quotient below is `0/0 = 0`). `|S(μ)| ≥ c min(1, |μ-μ'|)` (`le_norm_real`), hence
   `|a(μ) - H₁(μ)|/|S(μ)| ≤ (M + M₁)|μ-μ'|/(c min(1,|μ-μ'|)) ≤ (M+M₁) max(1,R)/c`. By `beurling_interpolation` for `τ/2` there is `H₂ ∈ B_{τ/2}` with these values on `Γ₂`. `F = H₁ + S H₂` solves the problem: `F' = H₁' + S'H₂ + SH₂'` is bounded on `ℝ` (`S ∈ B_{τ/2}`), and the type of `F` is at most `τ`.
   (The paper asks for `dist(Γ₁,Γ₂) > 0` and `inf_{Γ₂}|S| > 0`; both are false in general, and not needed: N-16.)
5. **Sufficiency.** `Λ` with at most two points in short intervals, `D⁺(Λ) < τ/π`. By M02.5 there is `T` such that `Λ ∪ T` has the same properties (at most two points in short intervals: use `κ`) and `D⁻ > 0`. By Claim 10 it is enough to treat `Λ ∪ T = range l`. `Γ_i = {l(2k+i)}`, `i = 0, 1`, is separated (`l(k+2) - l(k) ≥ ε`), with half the densities; Lemma 1 for `τ/2` and 4.

## Implementation notes

* No deviation from the steps above. Private lemmas of step 1: `exists_gap`, `exists_encard_inter_Icc_le`, `exists_lines`,
  `norm_dslope_le`, `norm_dslope_le_of_near` (upper bound of `q_k`), `exp_half_le_mul_norm_dslope`,
  `exp_half_le_mul_norm_dslope_of_strip` (lower bound on the strip), `discConst`, `norm_lineCauchy_le_of_near`, `exists_abs_sub_eq_le_abs_sub` (in `Sequences.lean`),
  `exists_solution` (block, values on `l`, derivative bound by Cauchy's inequality with the farther line).
* Step 2: `memBernstein_of_norm_le`, `exists_tsum_inv_one_add_sq_le` (in `Sequences.lean`), `tendstoUniformlyOn_sum_mul` (Weierstrass test).
* Step 3: `exists_strictMono_of_lowerDensity_pos` (enumeration and bounded gaps, used again in step 5).
* Step 4: `ne_zero_of_notMem`, `exists_bound_quotient`, `memLip_add_mul`.
* Step 5: `exists_encard_inter_Ioo_union_le_two`, `isSeparated_range_two_mul_add`, `range_eq_union_range_two_mul`.
* Step 2: dominating sequence on `‖z‖ ≤ R` is `(2 + 2R²)/(1 + l k²)`.
