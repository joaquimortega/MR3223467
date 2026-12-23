# Quality pass (Tau Ceti filters)

Final pass (2026-12-23) on the finished formalization, with the criteria Q1–Q6 of `GUIDE_quality.md`, in four parts by independent agents.

## Mechanical checks on the final tree
* `scripts/lbuild BandlimitedLipschitz BandlimitedLipschitzChallenge BandlimitedLipschitzSolution`: success; the only warnings are the intended `sorry`s of `BandlimitedLipschitzChallenge.lean`.
* `#lint in BandlimitedLipschitz` (14 linters): no error.
* Axioms of all the constants of the project modules (947): `propext`, `Classical.choice`, `Quot.sound` only.
* `scripts/check_constants.sh`: the 45 constants of `BandlimitedLipschitzChallenge.lean` are equal to those of the project. `lake comparator`: see `comparator/last_run.log`.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in `BandlimitedLipschitz/`. 21 files, about 12000 lines.
* `scripts/check_statements.py` was used at every merge. Three reviewed auxiliary statements changed, only by losing hypotheses: `exists_union_lowerDensity_pos`, `InterpWith.ultraLimit`, `IsInterpolating.of_mem_weakLimits` (Claim 8, now without separation).

## Q1–Q6
* **Q1, library duplicates: changed.** Tau Ceti: integrals of `e^{-a|t|}`, integrals of the Fourier transform of a Schwartz function. The search was by name and shape, not exhaustive.
* **Q2, project duplicates: changed.** One lemma each: points of a separated set in an interval, the sum `∑ 1/(1 + |x - l k|²)`, division by three zeros, the residue theorem for the kernel of Section 5.
* **Q3, hypotheses and imports: changed.** See above; narrower imports in `Contour.lean` and `SineType.lean`.
* **Q4, proofs: changed.** No proof has more than 100 lines (it was up to 200).
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included.
* **Q6, blueprint: changed.** Implementation notes are at the end of the documents M01–M14.

## Candidates for the library
General lemmas that could go to a common library; (p) marks private ones. That they are missing from Mathlib and Tau Ceti was only checked by name and shape.

| Name | File | Statement |
|---|---|---|
| `BernsteinPi.norm_deriv_le` | BernsteinInequality | Bernstein's inequality with the sharp constant (from MR4802989: second user) |
| `csinc` | BernsteinInequality | the entire function `sin w / w` (from MR4802989: second user) |
| `MemLip.exists_tendstoLocallyUniformly` | Basic | normal families along an ultrafilter, for entire functions of exponential type with bounded derivative |
| `exists_strictMono_range_eq` | Sequences | enumeration by `ℤ` of a locally finite set, unbounded in both directions |
| `norm_gapExtension_sub_le` (p) | Sequences | extension of a Lipschitz function from a sequence to `ℝ`, by affine interpolation in the gaps, with the same constant |
| `exists_tsum_inv_one_add_sq_le` | Sequences | `∑ 1/(1 + \|x - l k\|²)` is bounded uniformly in `x` for a separated sequence |
| `isClosed_ultraLimit` | InterpolationNecessity | the limit of a family of sets along an ultrafilter is closed |
| `integral_verticalLine_sub_integral_verticalLine` | Contour | residue theorem in a vertical strip, finitely many simple poles |
| `integrable_of_norm_le_div_sq` (p) | Contour | a continuous function on `ℝ` that is `O(t⁻²)` is integrable |
| `tendsto_integral_inv` (p) | Contour | limit of the integral of `1/(u + i(t - β))` over `[-T, T]` |
| `exists_isMultiplier` | Multiplier | Ortega-Cerdà–Seip: an entire function of sine type with prescribed zeros on a sequence of small density |
| `integral_abs_im_mul_laplacian` | Multiplier/Laplacian | the distributional Laplacian of `\|Im z\|` |
| `abs_log_norm_sub_taylor_le` (p) | Multiplier/Potential | Taylor bound of first order for `log ‖z - w‖` in `w` |
| `exists_mulX_eq` (p) | Spectral | a Schwartz function that vanishes near `0` can be divided by `-2πiξ` |
| `integral_inv_sq_add_sq` | Traces/Estimates | `∫ dt/(c² + t²) = π/\|c\|` |
| `isExpTypeLE_of_norm_deriv_le` | Traces/Estimates | a bound `C e^{τ\|Im z\|}(1 + ‖z‖)` for `f'` gives exponential type at most `τ` |
| `hasSum_deriv_of_tendstoLocallyUniformly` | Traces/Blocks | termwise derivative of a locally uniform sum of entire functions |
| `sum_Icc_sub_mul` (p) | Traces | summation by parts on an interval of integers |
| `upperDensity_range_mul_int_lt` (p) | Zeros | the upper density of `rℤ` is at most `1/r` |
