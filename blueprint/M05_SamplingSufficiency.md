# M05 — `Sampling.lean`, sufficiency (Theorem 3 = Theorem 2, Corollary 3)

Dependencies: M01–M04; AnalysisToolkit `eq_zero_of_mem_paleyWienerLp_top_of_forall_exists_zeros`.

1. **`deriv_eq_zero_of_const_on`.** (Uniqueness, p. 311–312.) For `k ∈ ℤ` choose a real zero `ξ_k` of `G'`: if `s k = s (k+1)` let `ξ_k = s k`; otherwise `G` (real on `ℝ`) has equal values at `s k < s (k+1)`, and Rolle gives `ξ_k ∈ (s k, s (k+1))`. The `ξ_k` are strictly increasing: `ξ_k ≤ s (k+1) ≤ ξ_{k+1}`, and equality would need
   `s (k+1) = ξ_k`, so `s k = s (k+1)`, and `ξ_{k+1} = s (k+1)`, so `s (k+1) = s (k+2)`, against `hs2`. This is the count with multiplicity of the paper: the zeros are different points (N-05). Moreover `|ξ_k| ≤ |k|/D + C'`. Ordering them `ξ_0, ξ_{-1}, ξ_1, ξ_{-2}, …` gives `|ζ_j| ≤ (j+1)/(2D) + C''`,
   and `G' ∈ B_τ`, `τ < πD`, has too many zeros: `G' = 0`.
2. **Sufficiency.** `Λ` with at most two points in intervals of length `η` and `D⁻(Λ) > τ/π`. By `lt_lowerDensity_iff`: `D > τ/π` and `R₀` with `#(Λ ∩ (x, x+R)) ≥ D R` for `R ≥ R₀`. Suppose that `Λ` is not sampling. For each `n ≥ 1` there is `F_n ∈ B¹_τ`, Lipschitz constant on `Λ` at most `1/n`, and `x_n ∈ ℝ` with `|F_n'(x_n)| = 1` and `|F_n'| ≤ 2` on `ℝ`
   (scale by the supremum). Multiply by a unimodular constant so that `F_n'(x_n) = 1`, and replace `F_n` by `½(F_n(z) + conj F_n(conj z))`: now `F_n` is real on `ℝ`, with the same bounds. Translate: `G_n(z) = F_n(z + x_n) - F_n(x_n)`, `Λ_n = Λ - x_n`.
   * *Enumeration.* `Λ` is locally finite and unbounded in both directions: `l : ℤ → ℝ` increasing with range `Λ`. Choose `k_n` with `l(k_n) ≤ x_n < l(k_n + 1)` and put `s_n(k) = l(k_n + k) - x_n`. Then `s_n(0) ≤ 0 < s_n(1)`, `s_n(k+2) - s_n(k) ≥ η`, `s_n(k+m) - s_n(k) ≤ m/D + C` (if an open interval between two points
     has length `R ≥ R₀`, it has at least `DR` points, so `m - 1 ≥ DR`). In particular `s_n(k)` is bounded in `n` for each `k`.
   * *Limits.* Along a free ultrafilter on `ℕ`: `s_n(k) → s(k)` (compactness), `G_n → G` locally uniformly with derivatives (M01). `s` is monotone, `s(k+2) - s(k) ≥ η`, and the bound for `s(k+m) - s(k)` passes to the limit. `|G_n(s_n(k+1)) - G_n(s_n(k))| ≤ (1/n)(s_n(k+1) - s_n(k)) → 0`, so `G(s(k+1)) = G(s(k))`.
     If `s(k) = s(k+1)`: the divided difference is `Re G_n'(θ)` for a `θ` between the two points (or the mean of `G_n'`), and tends to `G'(s(k))`; it is at most `1/n`; so `G'(s(k)) = 0`. `G` is real on `ℝ` and `G'(0) = 1`: contradiction with 1.
3. **Theorem 2** (`isSampling_iff`): M04.8, `exists_separated_union_iff` and `IsSampling.mono`. `Λ₁ ∪ Λ₂` with both separated has at most two points in short intervals.
4. **Corollary 3.** `Λ` sampling: `S = Λ₁ ∪ Λ₂` with `D⁻(S) > τ/π`. `D⁻((1+ε)S) = D⁻(S)/(1+ε)`, still `> τ/π` for small `ε` (if `D⁻(S) = ∞`, any `ε`), and `(1+ε)S` is a union of two separated sequences.

## Implementation notes

* The functions `F_n` are obtained from the failure of `SampWith τ Λ (n + 1)` (lemma `exists_almost_const`), normalized with `|F_n'| ≤ 2` and `F_n'(0) = 1` after the translation.
* The enumeration is obtained from `exists_strictMono_range_eq`; the density bound enters only through `exists_nonempty_inter_Ioo_of_lowerDensity_pos` and `sub_le_div_add_of_le_encard`.
