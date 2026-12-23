# Formalization of Lyubarskii and Ortega-Cerdà, *Bandlimited Lipschitz functions* (2014)

A Lean 4 / Mathlib formalization of

> Yu. Lyubarskii, J. Ortega-Cerdà, *Bandlimited Lipschitz functions*, Appl. Comput. Harmon. Anal. **37** (2014), 307–324. [doi:10.1016/j.acha.2014.01.001](https://doi.org/10.1016/j.acha.2014.01.001). MR3223467.

Page numbers are those of the journal. The formalization was directed by one of the authors.

The space `B¹_π` has the entire functions `F` of exponential type at most `π` whose derivative is bounded on `ℝ`. The trace of `F` on a sequence `Λ ⊂ ℝ` has bounded divided differences. The paper describes the sampling and the interpolating sequences for `B¹_π` by densities, and the traces of `B¹_π` on the zeros of a sine-type function.

## What is proved

The three main theorems and all the numbered statements of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**.

| Paper | Lean (namespace `BandLip`) | File |
|---|---|---|
| **Theorem 1**, p. 309: interpolating ⟺ union of two disjoint separated sequences and `D⁺(Λ) < 1` | `theorem1` | `Main.lean` |
| **Theorem 2** = Theorem 3, pp. 309, 311: sampling ⟺ contains such a union with `D⁻ > 1` | `theorem2`; any type `τ`: `isSampling_iff` | `Main.lean`, `Sampling.lean` |
| **Theorem 4**, p. 319: traces on the zeros of a sine-type function, and existence of the limit (17) | `theorem4` | `Main.lean`, `Traces.lean` |
| Claims 1, 2: a sampling sequence is relatively dense; if separated, `D⁻ > 1` | `IsSampling.exists_nonempty_inter_Ioo`, `IsSampling.lt_lowerDensity_of_isSeparated` | `Sampling.lean` |
| Claims 3, 4: stability of the sampling constant | `abs_inv_samplingConst_sub_lt`, `abs_inv_samplingConst_union_sub_le`, `abs_inv_samplingConst_union_sub_le_of_hausdorffClose` | `Sampling.lean` |
| Corollaries 1, 2, 3 | `IsSampling.exists_subset_encard_le_two`, `IsSampling.exists_separated_image`, `IsSampling.exists_isSampling_dilation` | `Sampling.lean` |
| p. 309: the interpolation constant `K₀`; Claims 5, 6, 10 | `IsInterpolating.exists_interpWith`; `IsInterpolating.exists_encard_le_two`, `IsInterpolating.shiftSecond`, `IsInterpolating.mono` | `Interpolation.lean` |
| Claims 7, 8, 9; the functions `f_λ` of (4), (5) | `exists_interpWith_insert`, `IsInterpolating.of_mem_weakLimits`, `IsInterpolating.exists_lt_rho`; `IsInterpolating.exists_dual_functions` | `InterpolationNecessity.lean` |
| Lemma 1, the functions (9), Claim 11, and the splitting (14), (15) | `isInterpolating_of_isSeparated`, `exists_elementary_solutions`, `exists_tendstoLocallyUniformly_sum`, `isInterpolating_union` | `InterpolationSufficiency.lean` |
| The functions (24), Claim 12; Claim 13 with the "if" part of Theorem 4 | `IsSineTypeSeq.exists_isBlockFamily`, `IsBlockFamily.exists_tendstoLocallyUniformly`; `IsSineTypeSeq.exists_memLip_of_bounded` | `Traces/Blocks.lean`, `Traces.lean` |
| p. 319, 322: the limit (17) exists; the Hilbert transform of a trace | `IsSineTypeSeq.exists_tendsto_regHilbert`, `IsSineTypeSeq.tendsto_hilbertSum` | `Traces.lean` |
| p. 310: a function of `B¹_π` is determined by its values on the zeros of a sine-type function and at one more point | `IsSineTypeSeq.eq_of_eqOn` | `Traces.lean` |
| Corollaries 4, 5 ("without loss of generality") | steps of the proof of Theorem 1: `upperDensity_shiftSecond`; `exists_union_lowerDensity_pos` with Claim 10 | `Interpolation.lean`, `Sequences.lean` |
| Lemmas 2 and 3 | `MemLip.exists_add`, `MemLip.memBernstein_of_hasSpectralGap` | `Spectral.lean` |
| Claim 14 and the last remark | `MemLip.lowerStripDensity_zeros_eq_zero`, `exists_not_memBernstein_lt_limsup` | `Zeros.lean` |

The results that the paper quotes and uses are proved too: Beurling's theorems for the Bernstein space (`OrtegaCerdaSeip/`, from the formalization of MR1682065), Bernstein's inequality with the sharp constant, the functions with prescribed zeros of Ortega-Cerdà and Seip (`Multiplier.lean`), and the facts on sine-type functions (`SineType.lean`).

**Not formalized:** the remark of the introduction on functions of `BMO` (quoted from Thakur), and the general remarks without a precise statement.

**Different from the paper.** The main theorems are as printed. Claim 4 is false with the Hausdorff distance only, and is proved with the condition that makes it true; some proofs have small gaps, mostly signs and uniformity of constants. The list is in [`NOTEBOOK.md`](NOTEBOOK.md), and the corrected paper is [`fixed/bandlimited_lipschitz_fixed.pdf`](fixed/bandlimited_lipschitz_fixed.pdf).

## Statements

- `MemBernstein τ`, `MemLip τ` are `B_τ` and `B¹_τ`: entire functions of exponential type at most `τ` (in radians) with `f`, respectively `f'`, bounded on `ℝ`.
- A sequence is a set `Λ ⊆ ℝ`; where the order matters, a strictly increasing `l : ℤ → ℝ`. `divDiffNorm`, `seqDivDiffNorm` are the two forms of the seminorm of `ℓ^∞_1(Λ)`, with values in `[0, ∞]`.
- `IsSampling`, `IsInterpolating`, `IsSeparated`, `upperDensity`, `lowerDensity`, `IsSineType`, `regHilbert` are the definitions of the paper: [`BandlimitedLipschitz/Defs.lean`](BandlimitedLipschitz/Defs.lean).

## Repository

| Path | Content |
|---|---|
| `BandlimitedLipschitz/` | the formalization |
| `OrtegaCerdaSeip/` | Beurling's theorems, copied from the formalization of MR1682065 (see `VENDORED.md` there) |
| `BandlimitedLipschitzChallenge.lean`, `BandlimitedLipschitzSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and one detailed proof document per part |
| `reviews/` | independent reviews of the blueprint and of the statements |
| `NOTEBOOK.md` | mistakes, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build BandlimitedLipschitz`: no errors, no warnings (Mathlib standard linter set).
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the main theorems of [`comparator/config.json`](comparator/config.json) against `BandlimitedLipschitzChallenge.lean`, which depends only on Mathlib. The log is [`comparator/last_run.log`](comparator/last_run.log), the instructions are in [`comparator/README.md`](comparator/README.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a library by the author who directed the formalization; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build BandlimitedLipschitz
```
