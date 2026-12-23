# M06 — `Interpolation.lean` (the constant `K₀`, Claims 5, 6, 10)

Dependencies: M01, M02.

1. **`exists_interpWith`** (the paper: closed graph theorem). `Λ = ∅`: constants. Fix `x₀ ∈ Λ` and let `X` be the set of `a : Λ → ℂ` with `a(x₀) = 0`, `|a(x) - a(y)| ≤ |x-y|`: a closed subset of the compact product `∏_x closedBall(0, |x - x₀|)`, so compact Hausdorff and a Baire space. Let `E_n ⊆ X` be the data that have a solution `F ∈ B¹_τ` with `|F'| ≤ n` on `ℝ`.
   `E_n` is closed: if `a ∈ closure E_n`, take an ultrafilter on `E_n` converging to `a`, and the limit of the solutions by M01.8 (`|F_i(0)| ≤ n|x₀|`). `⋃ E_n = X` by hypothesis. By Baire some `E_n` has an interior point `a₀`: there are a finite `S ⊆ Λ` and `r > 0` such that `a ∈ X`, `|a - a₀| < r` on `S` imply `a ∈ E_n`. Let `D = 1 + max_S |x-x₀|`, `t = min(1, r/(4D))`.
   For `b ∈ X` the element `(1-t)a₀ + tb` is in `X` and differs from `a₀` by `t|b - a₀| ≤ 2tD < r` on `S`. So it is in `E_n`, and `b = t⁻¹(((1-t)a₀ + tb) - (1-t)a₀)` has a solution with constant `2n/t`. General data `a` with constant `M > 0`: apply this to `(a - a(x₀))/M`; for `M = 0` the data are constant.
2. **`interpConst_le_ofReal_iff`**: as in M01.1; the infimum is attained by normal families: solutions `F_j` with constants `K + 1/j`, all with the value `a(x₀)` at `x₀`.
3. **`interpWith_of_approx`.** Data `a₀ = a`, `M₀ = M`; `F_p` approximate solution for `a_p`, `a_{p+1} = a_p - F_p`, `M_{p+1} = qM_p`. The partial sums `S_p = ∑_{j<p} F_j` satisfy `|S_p'| ≤ KM/(1-q)` on `ℝ`, and `a - S_p = a_p` on `Λ` has Lipschitz constant `q^p M`. With `x₀ ∈ Λ`, `G_p = S_p - S_p(x₀) + a(x₀)`:
   `|G_p(x) - a(x)| = |a_p(x) - a_p(x₀)| ≤ q^p M|x-x₀| → 0`. A limit of `G_p` along an ultrafilter solves the problem. (The paper sums the series; same argument.)
4. **Claim 5.** Let `K` be a constant (1). If an interval of length `ε` has three points `x₁ < x₂ < x₃` of `Λ`, take `a(x) = |x - x₂|`, Lipschitz with constant `1`. The solution has `|F''| ≤ τK` on `ℝ` (Bernstein), and its divided differences on `(x₁,x₂)`, `(x₂,x₃)` are `-1` and `1`. By `norm_divDiff_sub_divDiff_le` (points moved less than `ε`): `2 ≤ τ ε K`. So for `ε = 1/(τK+1)` there are at most two points.
5. **`shiftSecond`.** (N-07, N-08.) Let every open interval of length `2η` have at most two points and `φ(x) = x + ε` for second points, `φ(x) = x` for the others, `0 < 2ε ≤ η`. A second point `y` has exactly one partner `x ∈ Λ`, `y - η < x < y`, and `x` is not a second point; two points of `Λ` which are not partners are at distance `≥ η`. So `φ` is injective, `|φ(x) - φ(y)| ≥ ε` for partners and `≥ η - ε ≥ η/2` for the rest.
   `upperDensity_shiftSecond`: M02.4.
6. **Claim 6.** `K` constant of `Λ`; `Γ = φ(Λ)`, `a` on `Γ` with constant `M`. Define `c` on `Λ`: `c(x) = a(x)` if `x` is not a second point; for `y` second with partner `x`, `c(y) = a(x) + (y-x)/(y+ε-x) (a(y+ε) - a(x))`: the same divided difference as `a`, as in the paper. Then `|c(y) - a(y+ε)| = ε/(y+ε-x) |a(y+ε) - a(x)| ≤ εM`, so always `|c(x) - a(φ(x))| ≤ εM`.
   `c` has constant `M` on partners, and for the rest `|c(x) - c(y)| ≤ 2εM + M|φ(x) - φ(y)| ≤ 2εM + M(|x-y| + ε) ≤ M(1 + 3ε/η)|x-y| ≤ 3M|x-y|`. Let `F` solve `F = c` on `Λ`, `|F'| ≤ 3KM`. Then `a₁ = a - F` on `Γ`:
   * partners: `Δ_{a₁} = Δ_a(φx,φy) - Δ_F(φx,φy) = Δ_F(x,y) - Δ_F(φx,φy)`, at most `τ ε 3KM` (M01.6);
   * the rest: `a₁(φx) = (a(φx) - c(x)) + (F(x) - F(φx))` has modulus at most `εM + 3KMε`, and `|φx - φy| ≥ η/2`: the divided difference is at most `(4/η) ε M (1 + 3K)`.
   So `a₁` has constant `qM`, `q = ε max(3τK, 4(1+3K)/η) < 1` for small `ε`; apply 3. (The paper enumerates and separates the cases `λ_{k+1} - λ_k < 1/10π`; its bound `‖F_p‖/5` in the first case is not enough when `K₀ ≥ 5`: N-07.)
7. **Claim 10.** `Γ` interpolating, so locally finite (4) and closed; a subset `Λ ⊆ Γ` is closed as well. Extend `a` from `Λ` to `ℝ` with the same constant (M02.6), solve on `Γ`. The constants: 2.

## Implementation notes

* `IsInterpolating.exists_interpWith`: the closed graph theorem of the paper is replaced by the Baire category argument
  of step 1 (`exists_nhds_hasSol`, then `exists_forall_hasSol`).
* Claim 6 (N-07): the bound of the paper for close pairs is not enough when `K₀ ≥ 5`; here the shift `ε` is taken small
  in terms of `τ`, `η` and the constant, and the approximate solution is iterated (`interpWith_of_approx`). The data on
  `Λ` are built in `exists_shiftData`; the close pairs are treated in `norm_error_le_of_close`.
