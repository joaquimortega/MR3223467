# M13 — `Traces.lean` (Claims 12, 13, Theorem 4)

Dependencies: M01–M03, M09, M11, M12. `S`, `l` as in `IsSineTypeSeq`; `δ ≤ l(n+1) - l n ≤ G`; `|S| ≤ Ce^{π|Im z|}`; `|S(ζ)| ≥ c_κ e^{π|Im ζ|}` at distance `≥ κ` from `Λ`. Then `S' ` is bounded by `C'e^{π|Im z|}` (Cauchy).
Signs and residues below are those of the corrected formulas (N-17, N-18).

1. **`lineKernel_sub_lineKernel`.** `G(ζ) = (1/(ζ-x) - 1/ζ)/S(ζ) = x/(ζ(ζ-x)S(ζ))` in the strip `c ≤ Re ζ ≤ c'`. Simple poles: `l n` with residue `(1/(l n - x) - 1/l n)/S'(l n)`; `x`, if `c < x < c'`, with residue `1/S(x)`; `0`, if `c < 0 < c'`, with residue `-1/S(0)`. `G` decays like `e^{-π|Im ζ|}`. If `x = 0`, `G = 0` and the formula says `0 = 0` (the last two terms cancel).
   By M09.1 `(1/2π)(∫_{c'} - ∫_c)G = ∑ residues`, and `lineKernel c - lineKernel c'` is minus this.
2. **`exists_isBlockFamily`.** The lines `Re z = c`, `|c - l n - s| ≤ κ/2`, are at distance `≥ κ/2` from `Λ` and from `0`. `exists_block` with `q = S`, `b = π`: `Φ_n = S(z)/(2πi)∫dζ/(S(ζ)(ζ-z)) + 1_{Re z > c}`. `Ψ_n(z) = Φ_n(z) - k_n S(z) - (Φ_n(0) - k_nS(0))`, `k_n = (1/2π)∫dt/((c+it)S(c+it))`, `c = l n + s`. So `Ψ_n = S · lineKernel S c + 1_{Re z > c} + const` off the line.
   `S(l k) = 0`: `Ψ_n(l(k+1)) - Ψ_n(l k) = 1_{l(k+1) > c} - 1_{l k > c} = δ_{kn}`. Derivative off the line: product rule and differentiation under the integral, `d/dz (1/(ζ-z)) = 1/(ζ-z)²`.
   *Bound.* On a line `c'` with `|c' - l n - s| ≤ κ/2`: `Ψ_n = S(z)K_{c'}(z) + 1_{Re z>c'} + const + S(z)·(K_c - K_{c'}` constant part`)`; to avoid this term use `k_n` for each line: `(1/2π)∫_{c}dt/(ζS) = (1/2π)∫_{c'}dt/(ζS)` (no poles between, M09.1). `|lineKernel S c' z| ≤ C|z|/((1+|l n|)|Re z - c'|)`, as `1/(ζ-z) - 1/ζ = z/(ζ(ζ-z))` and `|ζ| ≥ |c'| ≥ c₀(1+|l n|)`. Given `z` choose the line with
   `|Re z - c'| ≥ κ/2`; Cauchy's inequality in the disc of radius `κ/4` for `S(w)K_{c'}(w)`: `|Ψ_n'(z)| ≤ C e^{π|Im z|}(1+|z|)/((1+|l n|)(1+|Re z - l n|))`. In particular `Ψ_n' ` is bounded on `ℝ` for fixed `n`, so `Ψ_n ∈ B¹_π`.
3. **Claim 12.** `∑_n 1/((1+|l n|)(1+|x - l n|)) ≤ ∑ 1/(1+|l n|)² + ∑ 1/(1+|x-l n|)² ≤ C`. So `∑|b_n||Ψ_n'(z)| ≤ CMe^{π|Im z|}(1+|z|)`, uniform convergence on compact sets (for `|z| ≤ R` the terms are `O_R(1/(1+|l n|)²)`), `Ψ_n(0) = 0`; `f' = ∑b_nΨ_n'`, `|f'(z)| ≤ C'e^{π|Im z|}(1+|z|)`: type `≤ π`, linear growth on `ℝ`. Differences by the limit.
4. **Summation by parts** (31)–(34). Lines `γ_n : Re = l n + s`, `K_n(x) = lineKernel S (l n + s) x`, with `s` small: `s ≤ δ/2`, `s < |l n|/2` for all `n` (`inf|l n| > 0`, since `Λ` is discrete), and `s < dist(B, Λ)/2` when `B` is given, or `s < dist(x, Λ)/2`; `κ = min(s, …)`. Then `0` and `x` are not in `(l n, l n + s]`, so `l n < x ⟺ l n + s < x`, same for `0`. Let `m = lastBefore l x`, `m₀ = lastBefore l 0`. Abel:
   `∑_{n=-N}^{N}(a_{n+1} - a_n)K_n = ∑_{n=-N+1}^{N} a_n(K_{n-1} - K_n) + a_{N+1}K_N - a_{-N}K_{-N}`. By 1 with `c = l(n-1)+s`, `c' = l n + s`: `K_{n-1} - K_n = (1/(x-l n) + 1/l n)/S'(l n) - [n = m+1]…`: the last two terms: `-1/S(x)` if `l(n-1)+s < x < l n + s`, that is `n = m + 1`, and `+1/S(0)` if `n = m₀ + 1`.
   So the coefficient of `1/S(x)` is `a_{m+1}`. The paper has `a_m` in (33), (34): N-19. The difference `(a_{m+1} - a_m)/S(x)` is bounded for `x ∈ B`, so Theorem 4 holds with the definition (17) of the paper. So, for `N` large,
   `∑_{n=-N}^{N} b_nK_n(x) = hilbertSum(N) - (term n = -N) - a_{m+1}/S(x) + a_{m₀+1}/S(0) + a_{N+1}K_N(x) - a_{-N}K_{-N}(x)`.
   `|a_n| ≤ C(1+|l n|)` and `|K_n(x)| ≤ C_x/(1+|l n|)²`, `|(1/(x-l n)+1/l n)| ≤ C_x/(1+|l n|)²`, `|S'(l n)| ≥ c` (from the lower bound on the circle `|z - l n| = δ/2` and the minimum principle for `S(z)/(z - l n)`): the three boundary terms tend to `0`.
5. **`exists_tendsto_regHilbert`.** By 4, `hilbertSum S l a x N → ∑_n b_nK_n(x) + a_{m+1}/S(x) - a_{m₀+1}/S(0)` (absolutely convergent series). So the limit exists; `limUnder` is it (`Tendsto.limUnder_eq`).
6. **Claim 13 and "if".** `s` as in 4 for `B`. `f` from 3 with `b_n = a_{n+1} - a_n` (bounded: `‖a‖G`). For `β ∈ B`: `f'(β) = S'(β)∑b_nK_n(β) + ∑b_nJ_n(β)`, `|J_n(β)| ≤ C/|β - l n - s|²`, `|β - l n - s| ≥ κ`: the second sum is bounded. The first is `S'(β)(regHilbert(β) - (a_{m+1}-a_m)/S(β) + a_{m₀+1}/S(0))`: bounded, as `|S(β)| ≥ c`, `|a_{m+1}-a_m| ≤ ‖a‖G`. So `f'` has type `π`, linear growth, and is bounded on `B`:
   `memBernstein_of_bounded_on` (`τ = π`, `D⁻(B) > 1`), `f ∈ B¹_π`. `f(l n) - a_n` is constant; subtract it.
7. **`tendsto_hilbertSum`.** If `x = 0` all the terms and the limit are `0`; let `x ≠ 0`. The bound of `f₁` below comes from `memLip_of_isExpTypeLE` with the type `π/2` and `MemLip.norm_deriv_le`. `f = f₁ + f₂` with `ε = π/2` (Lemma 2). For `g = f₁` or `f₂` use the strip residue theorem between `c = l(-N) - s` and `c' = l N + s` for `g(ζ)(1/(x-ζ) + 1/ζ)/S(ζ)`; poles `l n`, `|n| ≤ N`, with residue `g(l n)(1/(x-l n)+1/l n)/S'(l n)`, `x` with `-g(x)/S(x)`, `0` with `g(0)/S(0)`. The integrand is `g(ζ)x/(ζ(x-ζ)S(ζ))`, `O(|Im ζ|⁻²)` in both cases. So
   `hilbertSum(N) - g(x)/S(x) + g(0)/S(0) = (1/2π)(∫_{c'} - ∫_c)`. On the lines `|g/S| ≤ C` for `f₂`: the integral is at most `C|x|∫dt/(c²+t²)^{1/2}((c-x)²+t²)^{1/2} = O(1/|c|)`; for `f₁`, `|f₁(ζ)/S(ζ)| ≤ C(1+|ζ|)e^{-π|t|/2}`: `O(1/|c|)`. Both tend to `0` as `N → ∞`. (The paper takes circles `|ζ| = R`, which do not match the symmetric sums `|n| ≤ N`: N-21.) `s` here only has to keep the lines away from `Λ`, `0`, `x`.
8. **"Only if".** `f ∈ B¹_π`, `a_n = f(l n)`: by 7 `regHilbert(β) = (f(β) - f(l m))/S(β) - f(0)/S(0)`, `m = lastBefore l β`, `|β - l m| ≤ G`, `|S(β)| ≥ c`: bounded by `‖f‖G/c + |f(0)/S(0)|`.
9. **`eq_of_eqOn`.** `h = f - g`, zero on `Λ` and at `x`. By 7 the sums are `0`: `h(y)/S(y) = h(0)/S(0)` for all real `y ∉ Λ`. At `y = x` this gives `h(0) = 0`, so `h = 0` on `ℝ \ Λ`, hence everywhere.

## Implementation notes

All eight statements are proved. Files: `Traces/Estimates.lean` (gaps, sums, two integrals, exponential type from a
bound of `f'`), `Traces/Blocks.lean` (the lines, items 1–3; `IsSineTypeSeq`, `lineKernel`, `IsBlockFamily` moved there
with unchanged statements) and `Traces.lean` (items 4–9).
* Item 2: no separate residue argument for the independence of `k_n` of the line: it follows from the identity of
  `exists_block` at `z = 0` (`S 0 ≠ 0`). One has `Ψ_n = S · lineKernel S c + 1_{Re z > c} - 1_{c < 0}` off the line.
* Item 3: the hypothesis on `b` gives only separation of `range l`; the gaps are deduced from it and `StrictMono l`.
* Item 4: the single choice `κ = s` with `2s` below the gaps, `|l n|` and the distances to `x` (or to `B`) covers all
  the conditions on the lines.
* Item 7: the two pieces `f₁`, `f₂` are treated by one lemma, for
  `|g ζ| ≤ A (1 + |ζ| e^{-π|Im ζ|/2}) e^{π|Im ζ|}`.
* One residue computation, `IsSineTypeSeq.integral_line_sub_eq_sum_residues` (two lines `c < c'`, integrand
  `g(ζ)(1/(x-ζ) + 1/ζ)/S(ζ)`), serves item 1 (`lineKernel_sub_lineKernel`, with `g = 1`) and item 7
  (`hilbertSum_eq_integral_sub`).
* Items 4 and 6 are split into `lineKernel_sub_succ`, `exists_norm_lineKernel_le`, `exists_norm_term_le`,
  `sum_Icc_sub_mul_of_jumps` and `exists_norm_tsum_integral_le`, `exists_norm_le_of_hasSum_deriv`.
  Item 2 is split into `exists_blocks`, `sub_eq_of_repr`, `hasDerivAt_of_repr`, `exists_norm_deriv_le_of_repr`
  and `memLip_of_norm_deriv_le_weight`; `hasSum_deriv_of_tendstoLocallyUniformly` is shared by items 3 and 6.
* The bound `∑ 1/(1+|x-l n|²) ≤ K` (`exists_tsum_inv_one_add_sq_le`) and the choice of one of two lines
  (`exists_abs_sub_eq_le_abs_sub`) are in `Sequences.lean`, shared with `InterpolationSufficiency.lean`.
