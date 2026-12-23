# M09 — `Contour.lean`

Dependencies: Mathlib (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, `integral_univ_inv_one_add_sq`, parametric integrals), Tau Ceti `Analysis/Complex/ParametricIntegralHolomorphy` if useful. Self-contained: it does not import the paper.

1. **Residue theorem in a strip.** For `T' > T`, larger than all `|Im p| + 1`: the integral of `H` over the boundary of `[c₁,c₂] × [-T',T']` is `0`:
   `∫_{c₁}^{c₂} H(x - iT')dx - ∫_{c₁}^{c₂} H(x + iT')dx + i∫_{-T'}^{T'} H(c₂+it)dt - i∫_{-T'}^{T'} H(c₁+it)dt = 0`. `H = G - ∑ r_p/(z-p)` off `P`, so `|H| ≤ C/T'² + C'/T'` on the horizontal sides: they tend to `0`. On the vertical sides (which do not meet `P`)
   `∫_{-T'}^{T'} H(c+it) dt = ∫_{-T'}^{T'} G(c+it)dt - ∑ r_p ∫_{-T'}^{T'} dt/(c + it - p)`. `G` is integrable on both lines (continuous there and `O(t⁻²)`). For `p = α + iβ`, `u = c - α ≠ 0`: `1/(u + i(t-β)) = (u - i(t-β))/(u² + (t-β)²)`; the real part integrates to `arctan((T'-β)/u) + arctan((T'+β)/u) → π sign u`,
   the imaginary part to `-½ log((u²+(T'-β)²)/(u²+(T'+β)²)) → 0`. For `c₂`, `u > 0`; for `c₁`, `u < 0`. The limit is `∫G(c₂+it) - ∫G(c₁+it) = ∑ r_p (π + π)`.
   *Form with limits* (`…_of_tendsto`): `G - ∑ r_p/(z-p)` has removable singularities at the points of `P` (`(z-p)·(…) → 0`; `Complex.differentiableOn_update_limUnder_of_isLittleO` or `analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt`), and `H` is the extension. M13 uses this form. No sign of `T` is assumed: take heights above `max T 1`.
2. **Holomorphy of `lineCauchy`.** For `q` with `e^{b|t|} ≤ A|q(c+it)|` the integral is holomorphic in `Re z ≠ c` (differentiation under the integral, the derivative is dominated by `A e^{-b|t|}/dist²`).
3. **`exists_block`.** Let `T_c(z) = lineCauchy q c z`. For `c₁ ≤ c < c' ≤ c₂` and `Re z ∉ {c, c'}`: apply 1 to `G(ζ) = 1/(q(ζ)(ζ-z))` in the strip `[c, c']`, with `P = {z}`, `r = 1/q(z)` if `c < Re z < c'` (then `H(ζ) = dslope (1/q) z ζ`), and `P = ∅` otherwise. Result: `T_{c'}(z) - T_c(z) = 1_{c < Re z < c'}`.
   So `T_c(z) + 1_{Re z > c}` does not depend on `c`. Define `Φ(z) = T_{c₂}(z)` for `Re z < c₂` and `T_{c₁}(z) + 1` for `Re z ≥ c₂`. Near a point with `Re z < c₂` it is `T_{c₂}`, near a point with `Re z > c₁` it is `T_{c₁} + 1`: entire. This replaces the Sokhotskii–Plemelj formula (N-15), and it is what the paper itself does on p. 320 when it moves the lines.
4. **`norm_lineCauchy_le`**: `|ζ - z| ≥ |Re z - c|` and `∫ A e^{-b|t|}dt = 2A/b`.

## Implementation notes
* All statements proved as in the blueprint. The limit of `∫_{-T}^{T} dt/(c + it - p)` is computed with the complex primitive `arctan((t-β)/u) - (i/2) log(u² + (t-β)²)`.
* Step 3 is split into the private lemmas `differentiableAt_lineCauchy` and `lineCauchy_add_ite_eq`.
* Step 1 is split into `integrable_and_integral_line_eq` (vertical sides), `tendsto_integral_horizontal` (horizontal
  sides) and `tendsto_integral_vertical_sub` (Cauchy's theorem on the rectangles).
* The integral of `e^{-b|t|}` is `TauCeti.integral_exp_neg_mul_abs`.
