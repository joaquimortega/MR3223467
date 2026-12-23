# Referee B: M08–M14, Theorem 4, NOTEBOOK N-13 to N-26

Reviewed: the Lean statements, the written proofs, pp. 315–323 of the PDF (page images). No blocker and no major finding. All findings are minor; B1 and B2 change frozen statements, so they should be decided before the tag.

| Module | Verdict |
|---|---|
| M08 `Multiplier` | accept |
| M09 `Contour` | accept after B1; B3 recommended |
| M10 `InterpolationSufficiency` | accept after B2 |
| M11 `SineType` | accept (B4: imports) |
| M12 `Spectral` | accept |
| M13 `Traces` | accept (B5, B6: additions to statement file and text) |
| M14 `Zeros` | accept |
| `theorem4` in `Main` | accept, faithful to the paper |
| NOTEBOOK N-13 – N-25 | correct; small changes of wording in B7 |

## Findings

**B1. `integral_verticalLine_sub_integral_verticalLine`, minor (superfluous hypothesis).** `hT : 0 < T` is not needed: the proof works with heights above `max T 1`. It will probably be reported as unused, and then GUIDE_impl tells the implementer to stop. `rvB_strip` in `scratch/rvB_1.lean` derives the version without `hT` from the present one. Fix: delete `(hT : 0 < T)`:
```lean
    {C T : ℝ}
    (hdecay : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → T ≤ |z.im| → ‖G z‖ ≤ C / z.im ^ 2) :
```

**B2. `isInterpolating_union`, minor (superfluous hypothesis).** `hdisj` is not needed. For `μ ∈ Γ₁ ∩ Γ₂` the quotient (15) is `0/0 = 0`, and `|a μ - H₁ μ| ≤ C |S μ|` holds for all `μ ∈ Γ₂`. `rvB_union` (compiled) derives the version without it, with `Γ₂ \ Γ₁`. Fix: delete `(hdisj : Disjoint Γ₁ Γ₂)`; in M10.4 write `0 ≤ |μ-μ'|`.

**B3. `Contour.lean`, minor (interface).** The residue theorem asks for the decomposition `G = H + ∑ r_p/(z-p)` with an explicit `H`. The users (`lineKernel_sub_lineKernel`, `tendsto_hilbertSum`) have quotients with up to `2N+3` simple poles, and each would have to construct `H`. I recommend one more statement, proved once with the removable singularity theorem (`Complex.differentiableOn_update_limUnder_of_isLittleO`); it elaborates (`rvB_strip'`, not proved):
```lean
/-- The residue theorem in the strip, with the residues given as limits. -/
theorem integral_verticalLine_sub_integral_verticalLine_of_tendsto {G : ℂ → ℂ} {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (P : Finset ℂ) (hP : ∀ p ∈ P, c₁ < p.re ∧ p.re < c₂) (r : ℂ → ℂ)
    (hG : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → z ∉ P → DifferentiableAt ℂ G z)
    (hr : ∀ p ∈ P, Tendsto (fun z ↦ (z - p) * G z) (𝓝[≠] p) (𝓝 (r p))) {C T : ℝ}
    (hdecay : ∀ z : ℂ, c₁ ≤ z.re → z.re ≤ c₂ → T ≤ |z.im| → ‖G z‖ ≤ C / z.im ^ 2) :
    (∫ t : ℝ, G (c₂ + t * I)) - ∫ t : ℝ, G (c₁ + t * I) = 2 * Real.pi * ∑ p ∈ P, r p := by
  sorry
```

**B4. `SineType.lean`, minor (imports).** M11 uses `hurwitz_eventually_exists_eq_zero` and `OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`, but the file imports only `Basic` and `Sequences`. Both exist with the hypotheses that are used, and both modules are compiled. Fix: add
```lean
public import OrtegaCerdaSeip.Bernstein.NormalFamily
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
```
Alternatively, after step 1 `S` is in `B_π`, so `MemLip.exists_tendstoLocallyUniformly` of M01 is enough for the normal family.

**B5. `Traces.lean`, minor (example).** `isSineType_sin` has a zero at `0`, which Section 5 excludes, so no statement shows that `IsSineTypeSeq` can be satisfied. Proposed addition, with a complete proof in `rvB_cos`:
```lean
/-- The main example with `0 ∉ Λ`: the zeros `n + 1/2` of `sin (π (z + 1/2)) = cos (π z)`. -/
theorem isSineTypeSeq_sin_add_half : IsSineTypeSeq (fun z ↦ Complex.sin (Real.pi * (z + 1 / 2)))
    (fun n ↦ (n : ℝ) + 1 / 2) := by
  sorry
```

**B6. M13, text, minor.**
* Step 7: for `x = 0` the three poles are not different (`x` and `0` coincide). Treat it first: every term of `hilbertSum` is `0`, and so is the limit. Step 1 says this, step 7 does not.
* Step 7: the bound of `f₁` comes from `memLip_of_isExpTypeLE` with the type `π/2` and `MemLip.norm_deriv_le`; say so, because Lemma 2 gives only `MemLip π f₁` and `IsExpTypeLE (π/2) f₁`.
* Steps 4 and 6 use `|S'(l n)| ≥ c` and `|S'(x)| ≤ C`; both should be named private lemmas (the proofs in the text are correct).
* M12, step 4: the remark (N-20) is a complete and shorter proof that `f₂` is bounded. The implementer should use it, and Lemma 3 stays as an independent statement.

**B7. NOTEBOOK, minor (wording).**
* N-17: the claims on (30) are right for the *corrected* kernel. With the printed kernel, the sign of the sum is wrong and the sign of the `χ_n` term is right. Proposed: "With the corrected kernel, the term with `χ_n(x)` in (30) has a minus sign and the factor `S'(x)`".
* N-18 or N-19, more misprints on p. 321: in (33) `χ_{N+1}` should be `χ_N`; in `B₃ = S'(x)⁻¹ a_N I_N` the coefficient is `a_{N+1}`; in `B₂ + a_{-N}χ_{-N} = I_{-N}` the factors `-a_{-N}/S'(x)` and `1/S(x)` are missing. They are harmless.
* N-23: with `(1-ε)⁻¹ℤ` the zeros on `Λ` have density at most `1-ε`, and the paper has a strict inequality. Proposed: "It should be `(1-ε')⁻¹ℤ` with `0 < ε' < ε`" (M14 uses `ε/2`).
* N-26 was in the file when I started and has been removed since (fbd4113). The removal is right: the PDF, p. 323, prints `f₁' = Φ ⋆ f'` and `f₂' = Ψ ⋆ f'`.

## What was checked

* **Degenerate cases.** `Λ = ∅`, `d ≤ 0` in `le_norm_real`, `κ > 1`; poles above the height `T`; `x = 0`, `x` between or outside the lines, `0` between the lines; `c = c₁, c₂` in `exists_block`; non-integrable integrals in `norm_lineCauchy_le`; negative `C`, `M`, `A`; `τ = 0`; `ε` larger than the band in Lemma 3; `b = 0`; `ε ≥ 1` in the last example; `lastBefore` (the set is non-empty and bounded above, since `l` is separated and indexed by `ℤ`); `limUnder` (the limit exists). None gives a false statement.
* **Uniformity in the index** in `exists_elementary_solutions` (the gaps of `Λ` can be unbounded there), `exists_isBlockFamily` and Claim 12.
* **Numerics** (`scratch/rvB_num.py`, `S(z) = sin π(z-1/2)`): `lineKernel_sub_lineKernel` in 8 configurations (error `< 2·10⁻¹⁵`); independence of the line in `exists_block`; `tendsto_hilbertSum` for three functions and five points; the summation by parts of M13.4 for one random Lipschitz sequence at `x = 3.3`: `3.94848` against `3.94838` with the corrected formula (`N = 150`), while (34) as printed identifies it with `0.49593`. This supports N-18, N-19 and N-21(b). `scratch/rvB_mult.py`: the potential of M08 stays bounded for one random clustered sequence.
* **Library names** compiled in `scratch/rvB_1.lean`: the toolkit results of M08, Hurwitz, the ultrafilter lemma, `TendstoLocallyUniformlyOn.deriv`, `circleAverage_log_norm_of_ne_zero`, `integral_univ_inv_one_add_sq`. Read in the source: `PhragmenLindelof.horizontal_strip`, `integral_boundary_rect_eq_zero_of_differentiableOn`, `IsExpTypeLE.integral_fourier_smul_eq_zero`. The compiled file for `ParametricIntegralHolomorphy` exists.
* **Interfaces.** `theorem4` follows from the statements of `Traces.lean` (compiled). The other uses between modules were checked by reading.
* **Paper.** N-13 to N-25 were compared with the page images; apart from B7 the criticisms are justified.

## Not checked

The frozen statements themselves are not proved in Lean; the proofs were checked on paper. Modules M01–M07 were used as black boxes. Not checked: the content of the references [2], [7], [9], [10], [12], the comparator configuration, and numerics for M10, M12 and M14.
