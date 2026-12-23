# M03 — `Beurling.lean`

Dependencies: M01, M02; vendored `OrtegaCerdaSeip.Main`: `OCS.theorem1`, `OCS.theorem2`, definitions `OCS.IsInterpolating`, `OCS.IsSampling`, `OCS.IsSeparated`, `OCS.upperDensity`, `OCS.lowerDensity`, `OCS.MemBernstein` (same as `BandLip.MemBernstein`, except that `IsExpTypeLE` is a copy).

1. **Densities.** For `Λ ⊆ ℝ` and `A > 0` the rectangle `{t < Re z < t + r, |Im z| < A}` contains exactly the points `λ ∈ (t, t+r)`; for `A ≤ 0` none. So the supremum over `A` of the constant values is `D⁺(Λ)`; the count of the image under the injection `ℝ → ℂ` is `InjOn.encard_image`.
2. **Separation.** For real points `σ(a, b) = |a-b|/(1+|a-b|)`; `σ ≥ δ` implies `|a-b| ≥ δ`, and `|a-b| ≥ δ` implies `σ ≥ δ/(1+δ)` (monotone). The Carleson condition is trivial: `Im λ = 0`. The weights `e^{-τ|Im λ|}` are `1`.
3. **`beurling_sampling`.** (⇐) `OCS.theorem2_sufficiency`. The definition of `OCS.IsSampling` bounds `sup_ℂ |f| e^{-τ|Im|}`, restrict to `ℝ`. (⇒) The hypothesis with `|f(z)| ≤ sup_ℝ|f| e^{τ|Im z|}` gives `OCS.IsSampling`; `OCS.theorem2` gives a separated `Λ' ⊆ Λ` with `D⁻(Λ') > τ/π`, and `D⁻(Λ) ≥ D⁻(Λ')`; note `Λ'` is a subset of the image, so it is itself an image.
   `K` may be negative or `f` unbounded on `Λ`: `f ∈ B_τ` is bounded, take `M = sup_Λ |f|` (or `0` for `Λ = ∅`).
4. **`beurling_interpolation`**: `OCS.theorem1`; data `b : ℝ → ℂ` correspond to `z ↦ b(Re z)`.
5. **`memBernstein_of_bounded_on`.** (N-22.) By `lt_lowerDensity_iff` there is `τ' > τ` with `D⁻(B) > τ'/π`; let `K` be the constant of `beurling_sampling` for `τ'`. For `0 < ε < τ' - τ` let `g_ε(z) = g(z) s(εz)`, `s(z) = sin z / z` (`s(0) = 1`), entire of type `ε`, `|s| ≤ 1` on `ℝ` and `|s(x)| ≤ 1/|x|`.
   Then `g_ε` has type `≤ τ + ε ≤ τ'` and is bounded on `ℝ` (`|g(x)| ≤ C(1+|x|)`), so `|g_ε(x)| ≤ K M` on `ℝ`, with `M` replaced by `max M 0`. Let `ε → 0`.

## Implementation notes

* The entire function `csinc z = sin z / z` is in `BernsteinInequality.lean`; it is used for `memBernstein_of_bounded_on`, for Bernstein's inequality and in `Sampling` for Claim 1.
