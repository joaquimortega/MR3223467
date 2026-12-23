# M14 — `Zeros.lean`

Dependencies: M01, M10.

1. **Claim 14.** `‖f'‖_∞ = M > 0` on `ℝ`; `|f(z) - f(x)| ≤ Me^{τA}|z - x|` in the strip `|Im z| ≤ A`. Given `R > 0`, `f` is unbounded: take `x` with `|f(x)| > Me^{τA}(R + A)`. Then `f` has no zeros in `{|Im z| < A, |Re z - x| < R}`. So for every `R` the infimum in the definition of the density is `0`, attained at `x - R/2`.
2. **Unbounded functions with many zeros.** May assume `ε < 1`. `Λ = rℤ`, `r = 1/(1-ε/2) > 1` (the paper has `(1-ε)ℤ`, which has density `> 1` and is not interpolating: N-23). `D⁺(Λ) = 1/r < 1`: `Λ` is interpolating (`isInterpolating_of_upperDensity_lt`). Data: `a(x) = ∑_j (j - |x - 4^j|)₊`, `j ≥ 1`: tents of height `j`, the supports `[4^j - j, 4^j + j]` are disjoint; Lipschitz with constant `1`, unbounded on `Λ` (a point of `Λ` at distance `≤ r ≤ 2` of `4^j`).
   `f ∈ B¹_π`, `f = a` on `Λ`, so `f` is not bounded. In `(-R, R)`, `R = 4^{J+1} - (J+1)`: the points of `Λ` outside the supports of the first `J` tents are at least `2R/r - 1 - ∑_{j≤J}(2j/r + 1)`, and divided by `2R` this tends to `1/r = 1 - ε/2 > 1 - ε`. (Simpler: only the negative half and the positive half, `O(J²)` points are lost.)
   For `ε ≥ 1` the left side is `0`: any `ε' < 1` gives a function with positive `limsup`.

## Implementation notes

* `η = min ε (1/2)` replaces the reduction to `ε < 1`. The sequence is `rℤ` with `r = 1/(1 - η/2)`, and the `limsup` is bounded below along
  `R_J = 4^{J+1} - (J+1)` by `1 - 3η/4`; at most `(J+1)²` points of `rℤ` in `(-R_J, R_J)` lie in the supports of the tents.
* Step 2 is split into the private lemmas `exists_lt_tents_mul` (unboundedness), `isSeparated_range_mul_int`,
  `encard_range_mul_int_inter_Ioo_le`, `upperDensity_range_mul_int_lt` (for any `d > 1/r`), `tentIndices`, `card_tentIndices_le`,
  `tents_mul_eq_zero`, `four_pow_div_two_le`, `eventually_one_add_sq_le` and `ofReal_le_encard_zeros_div` (the count in one `(-R_J, R_J)`).
