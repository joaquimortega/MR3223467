# M04 — `Sampling.lean`, necessity (Claims 1–4, Corollaries 1, 2)

Dependencies: M01–M03.

1. **Claim 1.** Suppose that for every `R` there is `ξ` with `Λ ∩ (ξ-R, ξ+R) = ∅`. Take `F(z) = ∫_0^{τ(z-ξ)} sin ζ/ζ dζ` divided by `τ` (the paper has type `1`; any type `≤ τ` works): `F'(x) = sin(τ(x-ξ))/(τ(x-ξ))`, `F'(ξ) = 1`, `|F'(x)| ≤ 1/(τ|x-ξ|)`, and `|F| ≤ C` on `ℝ` with `C = C(τ)`
   (`|∫_0^u sin t/t dt| ≤ 1 + 3` for all `u`: on `[0,1]` the integrand is `≤ 1`, on `[1,u]` integrate by parts). For `x, y ∈ Λ` on the same side of `ξ`: `|F(x) - F(y)| ≤ |x-y|/(τR)`; on different sides `|x-y| ≥ 2R` and `|F(x) - F(y)| ≤ 2C ≤ (C/R)|x-y|`. Sampling with constant `K` gives `1 ≤ K max(1/(τR), C/R)` for all `R`, false for large `R`.
2. **Claim 2.** `Λ` `δ`-separated, sampling with `K`, relatively dense with `R`. If `f ∈ B_τ`, `|f| ≤ M` on `Λ`, then `|f(x) - f(y)| ≤ 2M ≤ (2M/δ)|x-y|` on `Λ`, so `|f'| ≤ 2KM/δ` on `ℝ`, and for `x ∈ ℝ` with `λ ∈ Λ`, `|x-λ| < R`: `|f(x)| ≤ M + 2KMR/δ`. Apply `beurling_sampling`.
3. **`inv_samplingConst_le_add`.** Let `κ = K(Γ)⁻¹`, `κ' = K(Λ)⁻¹`. For `F ∈ B¹_τ` with `|F'| ≤ 1` and `|F(x)-F(y)| ≤ s|x-y|` on `Λ`, by `norm_divDiff_sub_divDiff_le`, `|F(x)-F(y)| ≤ (s + τε)|x-y|` on `Γ`. So: if `Γ` is sampling with constant `K`, then for `F` with `sup|F'| = N`, Lipschitz constant `s` on `Λ`: `N ≤ K(s + τεN)`,
   `N(1 - Kτε) ≤ K s`. If `Kτε < 1` this gives `K(Λ) ≤ K/(1-Kτε)`, i.e. `K(Λ)⁻¹ ≥ K(Γ)⁻¹ - τε`; if `Kτε ≥ 1` or `K(Γ) = ∞` there is nothing to prove. Use `K(Γ) ≥ 1` (from `F(z) = z`), so the inverses are at most `1`.
4. **Claim 3.** `K(Λ ∪ M) ≤ K(Λ)` (`samplingConst_anti`). For the other direction take two different points of `Λ ∪ M`: a point of `M` has two different `ε`-neighbours in `Λ`, a point of `Λ` is its own neighbour. So we can choose *different* `x', y' ∈ Λ`. By 3 the difference is at most `π ε < 10 ε`. This is why the claim asks for two neighbours.
5. **Corollary 1.** `Λ` sampling, `ε` with `τ ε < K(Λ)⁻¹`. By Zorn there is a maximal `S ⊆ Λ` with at most two points in every open interval of length `ε` (a property of finite character: `#(S ∩ I) ≤ 2` says that there are no three points of `S` in `I`). If `μ ∈ Λ \ S`, some interval of length `ε` has three points of `S ∪ {μ}`, so `μ` has two neighbours in `S` at distance `< ε`.
   By 3 with `Γ = Λ` (as in 4), `K(S)⁻¹ ≥ K(Λ)⁻¹ - τε > 0`.
6. **Claim 4**, corrected (N-04). `Σ = Γ₁ ∪ Γ₂`, `Σ' = Γ₁ ∪ φ(Γ₂)`. The map `ψ = id` on `Γ₁`, `φ` on `Γ₂` is a bijection `Σ → Σ'` that moves points at most `ε`; apply 3 in both directions. With the Hausdorff distance and `2ε` smaller than the separations, every `x ∈ Γ₂` has exactly one `ε`-neighbour in `Γ₂'`, and this defines a bijection.
7. **Corollary 2.** Let `Λ` have at most two points in intervals of length `η`, `ε = min(ε₀, η/8, 1/(2τK))`. The points of `secondPoints Λ ε` are moved by `+ε`; the others stay. For `y` second, with left neighbour `x`, `y - x < ε`: all other points are at distance `≥ η/2` from both. After the move `y + ε - x ≥ ε`. Two points that are not moved are at distance `≥ ε`, and so are two moved points (`separated_diff_secondPoints`, with `2ε ≤ η`). If `y` is moved and `z` is neither moved nor the partner of `y`, the new distance is at least `η/2 - ε ≥ ε`. So `φ(Λ)` is `ε`-separated and `φ` is injective, and by 3 `K(φ(Λ)) < ∞`.
8. **Theorem 2, necessity.** `S ⊆ Λ` from Corollary 1, `φ(S)` from Corollary 2, `D⁻(φ(S)) > τ/π` by Claim 2, `D⁻(S) = D⁻(φ(S))` by `lowerDensity_image_of_abs_sub_le`.

## Implementation notes

* M04.1 is formalized with the test function of the referee (reviews/rvA_M01-M07.md, A5), `F(z) = (z-ξ) s(τ(z-ξ)/2)²` with `s(w) = sin w / w`.
  With `u = x - ξ` it is `F(x) = 4 sin²(τu/2)/(τ²u)`, and for all `|u|, |v| ≥ R` one has `|F(x)-F(y)| ≤ (4/τ²)(τ/R + 1/R²)|x-y|`.
* Claims 3, 4 and Corollaries 1, 2 are all applications of `inv_samplingConst_le_add`.
