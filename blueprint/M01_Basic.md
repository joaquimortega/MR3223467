# M01 — `Basic.lean`

Dependencies: `Defs`; AnalysisToolkit `PaleyWiener.ExpType` (`IsExpTypeLE.*`, Phragmén–Lindelöf `norm_le_mul_exp_abs_im`), `PaleyWiener.Zeros` (`IsExpTypeLE.dslope`).

1. **Norms.** `lipNorm_le_ofReal_iff`, `divDiffNorm_le_ofReal_iff`: unfold the suprema; `‖(a y - a x)/(y - x)‖ ≤ M ⟺ ‖a y - a x‖ ≤ M |y - x|` for `x ≠ y`, and `x = y` is trivial for `M ≥ 0`.
   `samplingConst_le_ofReal_iff`: (⇐) `K` is in the set (if `divDiffNorm = ∞` and `K = 0`: `0·∞ = 0`; but a function of `B¹_τ` has finite `divDiffNorm`, by `MemLip.divDiffNorm_le`).
   (⇒) for every `K' > K` some `C ≤ K'` is in the set, so `‖F'(x)‖ ≤ K' M`; let `K' → K`. `isSampling_iff_*` follow; for `C = ∞` in the set nothing is said, and `sInf < ∞` gives a finite `C`.
2. **`seqDivDiffNorm_eq_divDiffNorm`.** `≤` is clear. `≥`: with `M` the sup over consecutive pairs (if finite), for `m < n`, `|a(l n) - a(l m)| ≤ ∑_{k=m}^{n-1} M (l (k+1) - l k) = M (l n - l m)`: induction on `n - m`.
3. **Algebra.** Direct from the toolkit. `not_memBernstein_id`: `|x| ≤ M` fails at `x = |M| + 1`. `MemLip.isExpTypeLE`: `F(z) = F(0) + ∫₀¹ z F'(tz) dt`, `|F'(w)| ≤ M e^{τ|Im w|}`, so `|F(z)| ≤ |F(0)| + M|z| e^{τ|z|}`, and `|z| ≤ C_ε e^{ε|z|}`.
   `memLip_of_isExpTypeLE`: `IsExpTypeLE.deriv`.
4. **Bernstein's inequality with the sharp constant**: for `τ = π` it is `PointEval.norm_deriv_le` of `../MR4802989/PointEvaluation/Variation/Bernstein.lean` (line 549). Copy what it needs to `BandlimitedLipschitz/BernsteinInequality.lean`, with attribution.
   For `τ > 0` apply it to `z ↦ f(πz/τ)`; for `τ = 0` the function is bounded of type `0`, hence `|f(z)| ≤ M` everywhere (Phragmén–Lindelöf) and constant (Liouville).
5. **`norm_deriv_le`, `norm_sub_le`, `norm_sub_le_strip`**: Phragmén–Lindelöf for `F'`; mean value inequality on a segment (the strip is convex).
6. **`norm_divDiff_sub_divDiff_le`.** For `x ≠ y`, `(F(y) - F(x))/(y - x) = ∫₀¹ F'((1-t)x + ty) dt` (also for `y < x`). By Bernstein `F'` is Lipschitz on `ℝ` with constant `τM`. So the difference is at most
   `τM ∫₀¹ |(1-t)(x-x') + t(y-y')| dt ≤ τ M ε`. No hypothesis on the order of the points.
7. **`dslope_memBernstein`**: `|F(x)| = |F(x) - F(t)| ≤ M|x - t|`, so `|dslope F t x| ≤ M` for `x ≠ t`; at `t` the value is `F'(t)`. Type: `IsExpTypeLE.dslope`; entire: `Differentiable` of `dslope` (toolkit or Mathlib).
8. **Normal families.** `|F_i(z)| ≤ A + M|z| e^{τ|Im z|} =: m(z)`, continuous. The vendored `OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter` (file `OrtegaCerdaSeip/Bernstein/NormalFamily.lean`, imports only `Bernstein`) on `U = ℂ` gives `G` and locally uniform convergence;
   derivatives converge locally uniformly (`TendstoLocallyUniformlyOn.deriv`), so `|G'| ≤ M` on `ℝ` and `|G'(z)| ≤ M e^{τ|Im z|}`.

## Implementation notes

* Bernstein's inequality for type `π` is `BernsteinPi.norm_deriv_le` in `BernsteinInequality.lean`; the general type follows by a dilation, and type `0` by Liouville's theorem.
* `MemBernstein.deriv` uses only Phragmén–Lindelöf and Cauchy's estimate, not the sharp constant.
* Normal families (`MemLip.exists_tendstoLocallyUniformly`) are the vendored `OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`.
