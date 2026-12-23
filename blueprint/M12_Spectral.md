# M12 — `Spectral.lean` (Lemmas 2 and 3)

Dependencies: M01; AnalysisToolkit `PaleyWiener.Spectrum` (`IsExpTypeLE.integral_fourier_smul_eq_zero`). `𝓕η(x) = ∫ η(ξ)e^{-2πixξ}dξ`; the band of the type `τ` is `|ξ| ≤ β := τ/(2π)`.

1. **`exists_convolution`.** `K(z) = ∫ φ(ξ)e^{-2πizξ}dξ` is entire and `K = 𝓕φ` on `ℝ`. Integrating by parts twice, `|K(x+iy)| ≤ C e^{2πb|y|}/(1+x²)`. `G(z) = ∫ g(t)K(z-t)dt` is entire (differentiation under the integral) and `|G(z)| ≤ ‖g‖_∞ C e^{2πb|y|}∫dt/(1+t²)`. If `b = 0` then `φ` is supported in a point, `φ = 0`.
2. **`integral_fourier_mul_eq_zero`** for `f ∈ B¹_τ` (linear growth). First let `η` be supported off the band and *off `0`* (automatic: `0` is in the band, `τ ≥ 0`). Then `θ(ξ) = η(ξ)/(-2πiξ)` is a Schwartz function with the same support, and `𝓕η = (𝓕θ)'`... precisely `(𝓕θ)'(x) = 𝓕(-2πiξθ)(x) = 𝓕η(x)`. By parts (`𝓕θ` is rapidly decreasing, `f` has linear growth): `∫𝓕η f = -∫𝓕θ f' = 0` by the toolkit, `f' ∈ B_τ`.
3. **Lemma 3.** `f ∈ B¹_τ` with gap `ε`. Choose `ψ ∈ C_c^∞(ℝ)` with `ψ = 1` on `[-β-1, β+1] \ (-ε/2, ε/2)`, `ψ = 0` on `(-ε/4, ε/4)`; `θ(ξ) = ψ(ξ)/(2πiξ)`, Schwartz. Let `Θ = 𝓕θ(-·)`, i.e. `Θ(x) = ∫θ(ξ)e^{2πixξ}dξ`, so `Θ' = Ψ := ψ̂(-·)`. `(f' ⋆ Θ)(x) = ∫f'(x-t)Θ(t)dt = ∫f(x-t)Ψ(t)dt` by parts, bounded by `‖f'‖_∞‖Θ‖₁`.
   *Claim*: `f(x) = ∫f(x-t)Ψ(t)dt`. Let `χ_R(ξ) = χ(ξ/R)`, `χ ∈ C_c^∞`, `χ = 1` near `0`, and `X_R = χ̂_R(-·)`: `∫f(x-t)X_R(t)dt → f(x)` (approximate identity, `f` Lipschitz: the error is at most `‖f'‖∫|t||X_R(t)|dt = O(1/R)`). For large `R`, `χ_R - ψ` is supported in `(-ε,ε) ∪ {|ξ| > β + 1/2}`; it is `η₁ + η₂`, each supported in one of the parts
   (they can overlap if `ε > β`; use a partition of unity). `∫f(x-t)(χ_R-ψ)^∧(-t)dt = ∫ f(s) 𝓕(e^{2πixξ}(…)(±ξ))(s)ds`: zero for `η₁` by the gap and for `η₂` by 2 (modulation and reflection do not change these supports; the conditions are symmetric). So `f = f' ⋆ Θ` on `ℝ` is bounded. Type: `MemLip.isExpTypeLE`.
4. **Lemma 2.** If `τ = 0` take `f₁ = f`, `f₂ = 0`. Let `b = min(ε,τ)/(2π)`, `φ ∈ C_c^∞((-b,b))`, `φ = 1` on `(-b/2, b/2)`, `Φ(x) = φ̂(-x)`, `∫Φ = φ(0) = 1`. `f' ⋆ Φ` is the restriction of `G ∈ B_{2πb}` (1). `f₁(z) = (f⋆Φ)(0) + ∫₀^z G`: entire, `f₁' = G`, so `f₁ ∈ B¹_{2πb}`, of type at most `ε` and at most `τ`, and `f₁ = f⋆Φ` on `ℝ` (same derivative). `f₂ = f - f₁ ∈ B¹_τ`.
   `f₂` has the spectral gap `b/2`: for `η` supported in `(-b/2, b/2)`, `∫(f⋆Φ)𝓕η = ∫f (Φ̌ ⋆ 𝓕η) = ∫ f 𝓕(φη) = ∫f𝓕η` (Fubini, linear growth against Schwartz functions). By Lemma 3 `f₂ ∈ B_τ`.
   *Shorter* (N-20): `|f - f⋆Φ| ≤ ‖f'‖∫|t||Φ(t)|dt` directly, without Lemma 3. Use this in Lean if the proof of the paper needs much more; Lemma 3 is proved in any case.

## Implementation notes

* Step 1: no case `b = 0` is needed. The decay of the kernel comes from `(2πiz)² K = K_{φ''}`.
* Step 3: no partition of unity is needed, since `ψ = c₁ - c₀` with cut-offs `c₀` (near `0`) and `c₁` (beyond the band),
  so `χ_R - ψ = c₀ + (χ_R - c₁)`.
* Step 4: the shorter argument (N-20) is used.
* The kernels are the integrals `laplace φ z = ∫ φ(ξ) e^{-2πizξ} dξ` of compactly supported `φ`; integrating by parts
  twice gives the decay `(1 + x²)⁻¹` with the factor `e^{2πb|y|}`.
* Step 3 is split into `MemLip.exists_eq_integral_fourierInv` (the reproducing formula, with
  `integral_fourierInv_mul_dilate`) and `MemLip.exists_norm_le_of_eq_integral` (integration by parts).
* In Lemma 2 the boundedness of `f₂` follows from the Lipschitz bound, without Lemma 3.
* `∫ 𝓕 φ = φ 0` and `∫ 𝓕⁻ φ = φ 0` are `SchwartzMap.integral_fourier_eq` and
  `SchwartzMap.integral_fourierInv_eq_apply_zero` of Tau Ceti.
