# M02 — `Sequences.lean`

Dependencies: `Defs` and Mathlib only (AnalysisToolkit `Sequences.Density` has general comparison lemmas for `limsup`/`liminf`, `upperDensity_le_iff` etc., that can be used).

1. **Splitting.** Let every open interval of length `2η` have at most two points. If `x < y` in `Λ \ secondPoints Λ η` and `y - x < η`, then `y` is a second point: contradiction. If `x < y` are second points with `y - x < η`, there is `x' ∈ Λ`, `x - η < x' < x`, and `x', x, y` are three
   points in an open interval of length `2η` (they span less than `2η`). `exists_separated_union_iff`: (⇐) with `η = ε/2`; (⇒) `ε = min δ₁ δ₂`: an open interval of length `ε` has at most one point of each. No enumeration is needed.
2. **`exists_strictMono_range_eq`.** The subtype `Λ` is a linear order, locally finite (`Λ ∩ [x, y]` is finite), without maximum nor minimum, nonempty: `orderIsoIntOfLinearSuccPredArch` (Mathlib, `Order/SuccPred/LinearLocallyFinite`).
3. **`exists_mem_Ioo_forall_le_abs_sub`.** The interval `(x, x+η)` meets at most `m = N(⌈η⌉ + 2)` points of `P` within distance `1`. Divide `[x + η/4, x + 3η/4]` in `m + 1` equal closed intervals of length `h = η/(2(m+1))`; the middles of these are `h`-separated. A point of `P` is at distance `< h/2` of at most one middle,
   so some middle works with `κ = min(h/2, η/4)`.
4. **Densities.** `n⁺(R) = sup_x #(Λ ∩ (x, x+R))`, in `[0,∞]`. The two characterizations `lt_lowerDensity_iff`, `upperDensity_lt_iff` are the definition of `liminf`, `limsup` (choose `d'` between; divide by `R > 0`). Use them for the rest.
   * Union: subadditivity of `encard`, `iSup_add_le`, `limsup_add_le` (`ENNReal`). Finite sets: `#(T ∩ I) ≤ #T`, and `#T/R → 0`.
   * Displacement `≤ ε`: `φ` maps `Λ ∩ (x, x+R)` injectively into `φ(Λ) ∩ (x - 2ε', x + R + 2ε')`, `ε' = max ε 0 + 1`, and preimages likewise. So `n_Λ(R) ≤ n_{φΛ}(R + 4ε')` and conversely, and `(R + 4ε')/R → 1`.
   * Dilation: `#(rΛ ∩ (x, x+R)) = #(Λ ∩ (x/r, x/r + R/r))`; `R ↦ R/r` maps `atTop` to `atTop`.
   * Half sequences: points `l j` in an interval have consecutive indices (finite many by `hfin`), so the numbers `p` (indices `≡ i` mod 2) and `n` satisfy `|2p - n| ≤ 1`. Here `range (k ↦ l (2k+i))` with `l` injective.
5. **`exists_union_lowerDensity_pos`.** Take `d' < d` with `n⁺(R) ≤ d'R` for `R ≥ R₀`, and `L ≥ 4` with `d' + 2/L < d`. By 3 (the set `Λ` has at most `N` points in intervals of length one) there are `κ > 0` and `t_j ∈ (jL, jL + 1)` at distance `≥ κ` from `Λ`, `j ∈ ℤ`. `T = {t_j}` is separated (`t_{j+1} - t_j ≥ L - 1`),
   has at most `R/L + 2` and at least `R/L - 2` points in an interval of length `R`.
6. **Extension.** `Λ` closed, not empty. For `x ∉ Λ` let `p = sup(Λ ∩ (-∞, x])`, `q = inf(Λ ∩ [x, ∞))` when these sets are not empty; they are in `Λ` and `p < x < q`. Put `b(x) = a(p) + (x-p)/(q-p) (a(q) - a(p))`, or `a(p)`, `a(q)` if only one exists. Lipschitz with constant `M` on each closed gap (affine), equal to `a` on `Λ`.
   For `x < y` not in the same gap, the points `q_x ≤ p_y` of `Λ` between them give `|b(x) - b(y)| ≤ M(q_x - x) + M(p_y - q_x) + M(y - p_y)`. (The formula of the paper, an infimum, is for real data: N-12.) `LipschitzOnWith` and `extend` lemmas may be used if they give the same constant for values in `ℂ`.

## Implementation notes

* The density lemmas about displacements, finite sets and half sequences all follow from one private comparison lemma, `density_transfer`.
* In `exists_union_lowerDensity_pos` the hypothesis on intervals with at most two points is used to bound the number of points of `Λ` in intervals of length one. It is mathematically redundant: the bound `D⁺(Λ) < d` already gives such a bound.
* `exists_lipschitz_extension` is proved for values in a real normed space, with the private extension `gapExtension`.
