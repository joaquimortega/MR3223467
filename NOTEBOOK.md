# Notebook: mistakes, clarifications and simplifications

Yu. Lyubarskii, J. Ortega-Cerdà, *Bandlimited Lipschitz functions*, Appl. Comput. Harmon. Anal. 37 (2014), 307–324. Pages and numbers of the journal version. The main theorems are true as printed; the entries of part A are about proofs and auxiliary statements. `K(Λ)` is the sampling constant, `K₀` the interpolation constant.

## A. Mistakes and gaps

**N-04 (Claim 4).** As printed, with only a bound for the Hausdorff distance of `Γ₂` and `Γ₂'`, the claim is false: `Γ₁ = ∅`, `Γ₂ = ℤ`, `Γ₂' = ℤ ∪ (ℤ + δ)`. For small `δ` the distance is `δ`, `K(Γ₂) = ∞`, but `K(Γ₂')` stays bounded, because a double point gives the derivative as well. It is true if the points of `Γ₂` are moved one by one (a bijection with displacement at most `ε`), or if `2ε` is less than the separation constants of `Γ₂` and `Γ₂'`. This is the way the paper uses it. The same bijection is needed for the densities.

**N-07 (Claim 6).** The estimate of the residual by `‖F_p‖/5` gives a geometric series only if `K₀ < 5`. The number `ε` has to be chosen after `K₀`; then the residual is at most `q‖a‖` with `q < 1`. The separation of the cases `λ_{k+1} - λ_k < 1/10π` and `≥ 1/10π` is then not needed. In the formula of the second case the last term has a wrong sign and a wrong denominator (`μ_k - λ_k`, which is `0`, for `μ_{k+1} - μ_k`), and there is `‖F‖` for `‖F_p‖`.

**N-10 (Claims 7 and 9).** The two claims are for one sequence `Λ`, but on p. 314 they are applied to all the sequences `Λ ∪ {ξ₊, ξ₋, ξ₁}` that belong to the points `λ ∈ Λ`, and the constants must not depend on `λ`. We prove both with constants that depend only on the separation, the interpolation constant and the distances. In our proof the constant of Claim 7 depends also on an upper bound for `dist(ξ, Λ)`.

**N-11 (Claim 9).** `H_n(0) → 0` needs a point of `Λ_n` at bounded distance of `0`, or a better decay of `G`. If the limit sequence is empty there is no such point. With three auxiliary points in place of two, `G(x) = O(x⁻²)` and the argument is complete.

**N-13 (Section 4, Lemma 1).** (a) The lines `γ_k = λ_k + α/10 + iℝ` must stay away from all the zeros of `S`, also from the additional ones; `α` is only the separation constant of `Λ`. We choose the lines with the pigeonhole principle. (b) (10) holds if `d_k = 0`. After the normalization `Φ_k(0) = 0` only (11) is true, and the series (12) solves the interpolation problem up to an additive constant. (c) One function `S` is enough for all `λ`: `S_λ(z) = S(z)(z - λ - i)/(z - σ)`, `σ` an additional zero near `λ`.

**N-14 ((13) and the set `E`).** `E = {|x - (λ_k + α/10)| < α/20}` contains the points `γ_k ∩ ℝ`, so its distance to the lines is not positive; `{|x - λ_k| < α/20}` is meant. In "`inf mes(E ∪ (x, x+L))`" the union should be an intersection, and the infimum positive. The series converges uniformly on compact sets with bounded partial sums, not uniformly on `E`. The coefficients `b(λ_k)` are missing in `∑ Φ_k'`.

**N-16 (splitting, end of Section 4).** `dist(Γ₁, Γ₂) > 0` and `inf_{Γ₂}|S| > 0` cannot be obtained in general: `Λ` may have pairs of points as close as we want. What is true and enough is `|S(μ)| ≥ c min(1, dist(μ, Γ₁))` for `μ ∈ Γ₂`, because `|a(μ) - H₁(μ)| ≤ C dist(μ, Γ₁)`.

**N-17 ((26), (30)).** The kernel in `I_n` should be `1/(ζ - z) - 1/ζ`, as in (24); with the printed one the sign is the opposite. With the corrected kernel, the term with `χ_n(x)` in (30) has a minus sign and the factor `S'(x)`. The residue at `0` is missing: for `α_n < 0` there is one more term `S'(x)/S(0)`.

**N-18 ((31)–(34)).** The factor `S'(x)` is missing, and by N-17 there is an additional constant `a_{k₀+1}/S(0)`, `λ_{k₀} < 0 < λ_{k₀+1}`. Neither changes the conclusion, because `S'` is bounded on `ℝ`. Harmless misprints: `χ_{N+1}` for `χ_N` in (33); `a_N` for `a_{N+1}` in `B₃`; in `B₂ + a_{-N}χ_{-N} = I_{-N}` the factors `1/S(x)` and `-a_{-N}/S'(x)` are missing.

**N-19 ((33), (34)).** If `γ_k < x < γ_{k+1}`, the non-zero term of `∑ a_n(χ_{n-1}(x) - χ_n(x))` is `a_{k+1}`, not `a_k`. The difference `(a_{k+1} - a_k)/S(x)` is bounded on `B`, so Theorem 4 is true with the definition (17).

**N-21 ("only if" part of Theorem 4).** (a) The integrals over `|ζ| = R` give sums over `|λ_n| < R`, and (16) has sums over `|n| ≤ N`. We use rectangles, that is, two vertical lines. (b) The result is `(H a¹)(x) = f₁(x)/S(x) - f₁(0)/S(0)`, so that `(H̃a¹)(x) = (f₁(x) - f₁(λ_k))/S(x) - f₁(0)/S(0)`, `k = ⇃x⇂`, and not `-f₁(0)/S(0)`. It is bounded on `B`, since `f₁` is Lipschitz. (c) `a²` is the trace on `Λ`, not on `B`. (d) In the formula for `I_R` there are two sums for one, and `f(x)` for `f₁(x)`.

**N-22 (Claim 13).** "Refer to [1]": Beurling's theorem is for functions that are already bounded on `ℝ`. Here `f'` has a priori linear growth. One multiplies by `sin(εz)/(εz)` and uses that `D⁻(B) > 1` leaves room for a larger type.

**N-23 (last example).** `(1 - ε)ℤ` has density `1/(1 - ε) > 1` and is not interpolating. It should be `(1 - ε/2)⁻¹ℤ` (with `ε/2`, because the inequality is strict).

**N-24 (choice of `α_n`).** The lines `γ_n` must stay away from `0` as well, because of the factor `1/ζ`. In the proof of Claim 12 the set should be the points `z ∈ K` with `dist(z, ⋃γ_n) > κ/2`.

## B. Clarifications

**N-03 (Claim 3).** The claim assumes two points of `Λ \ M` near each point of `M`. This is necessary: to compare the divided difference at `x ≠ y` we need two *different* neighbours. The constant `10` can be `π`.

**N-06 (proof of Theorem 3).** "We still have `D⁻(Σ) > 1`" should be `D⁻(Σ') > 1`.

**N-05 (Theorem 3).** The zeros of `G'` are counted with multiplicity. We choose them as different points: a double point of the limit sequence, or a point given by Rolle's theorem strictly between two different ones.

**N-08 (Claim 6).** Which point of a pair is moved is not important; we move the right one.

**N-12 (Claim 10).** The formula with the infimum extends real data. For complex data with the same constant we use the affine interpolation in the gaps of `Λ`.

**N-26 (Lemmas 2 and 3).** The spectrum of `f` may contain the endpoints `±π`, so the smooth functions `φ`, `φ + ψ` must have the given values in a neighbourhood of `[-π, π]` (without the gap), not only on the interval.

## C. Simplifications

**N-09 (Claim 9).** One removed point is enough in the proof that `ρ_Λ(ξ) > 0`; the paper removes three.

**N-15 (Section 4).** The Sokhotskii–Plemelj formula can be replaced by moving the line of integration, as the paper does in Section 5.

**N-20 (Lemma 2).** `|f - Φ ⋆ f| ≤ ‖f'‖_∞ ∫|t||Φ(t)|dt` at once, because `f` is Lipschitz. So Lemma 2 does not need Lemma 3.

**N-25.** The theorem on relatively dense sets [7, 10] is not needed. Also, if `Λ` is separated and relatively dense, Lemma 1 follows from Beurling's theorem: the difference of the data and a mollified Lipschitz extension is bounded on `Λ`.
