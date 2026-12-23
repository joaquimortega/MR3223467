# M11 — `SineType.lean` (facts used without proof in Section 5)

Dependencies: M01, M02; Tau Ceti `Analysis/Complex/Conformal/Hurwitz` (`hurwitz_eventually_exists_eq_zero`); Mathlib (Phragmén–Lindelöf in a strip, `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`); vendored `OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`.
Let `c, C, A` be the constants of `growth`; we may take `A ≥ 1`, `B = A + 1`.

1. **Upper bound.** On the lines `Im z = ±B`, `|S| ≤ Ce^{πB}`. In the strip `|Im z| ≤ B`, `S` has exponential type, so it is bounded there by the same constant (Phragmén–Lindelöf for horizontal strips: growth `e^{t|z|}` is far below the allowed `exp(c e^{a|Re z|})`, `a < π/(2B)`). So `|S(z)| ≤ C'e^{π|Im z|}` everywhere.
2. **Lower bound (29).** For `|Im z| > A` it is the hypothesis. Suppose that it fails for `κ`: `z_n`, `|Im z_n| ≤ A`, `dist(z_n, zeros) ≥ κ`, `|S(z_n)| ≤ 1/n`. `S_n(z) = S(z + Re z_n)` is a normal family (1). Along a free ultrafilter `S_n → G` locally uniformly and `i Im z_n → iy`; `G(iy) = 0`. `|G(iB)| ≥ ce^{πB} > 0`, so `G` is not zero. By Hurwitz `S_n` has a zero in the disc `|z - iy| < κ/2`
   for almost all `n`, and `|iy - i Im z_n| < κ/2`: `S` has a zero at distance `< κ` from `z_n`. Contradiction.
3. **`exists_zero_near`.** Let `x ∈ ℝ` be such that `S` has no zeros in `|z - x| < G`. Centre `w = x + iB`, radius `r = G - B - 1` (large): no zeros in `|z - w| ≤ r`, and the circle is at distance `≥ 1` from the zeros. So `log|S|` is harmonic in the disc, the mean on the circle is `log|S(w)| ≤ log C' + πB`. By 2 (`κ = 1`) `log|S(z)| ≥ log c₁ + π|Im z|` on the circle, and the mean of `|Im z|` is at least
   `(2/π) r - B`. Then `2r ≤ C''`: `G` is bounded.
4. **`exists_gap_le`.** `δ` from `separated`. If a gap `(l n, l(n+1))` has length `g`, its middle point is at distance `g/2` from the zeros (all are `l k`), so `g ≤ 2G`.
5. **`isSineType_sin`.** `|sin πz|² = sin²πx + sinh²πy`; zeros `ℤ`, derivative `±π`; for `|y| > 1`, `sinh(π|y|) ≥ e^{π|y|}/4` and `|sin πz| ≤ cosh πy ≤ e^{π|y|}`.

## Implementation notes
* In step 3 the mean of `|Im z|` on the circle is bounded below by `r/2 - B` (from `|sin θ| ≥ sin² θ`) instead of `(2/π) r - B`.
* In step 2 the reduction is to a positive lower bound of `|S|` on `|Im z| ≤ A`, away from the zeros; the sequence satisfies `|S(z_n)| < 1/(n+1)`.
* No result of M01 or M02 is needed.
* The mean on the circle of step 3 is computed in `circleAverage_im_sq`.
* `SineType.lean` imports only `Defs` from the paper.
