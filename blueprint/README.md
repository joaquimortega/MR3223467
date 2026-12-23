# Blueprint

Yu. Lyubarskii, J. Ortega-Cerdà, *Bandlimited Lipschitz functions*, Appl. Comput. Harmon. Anal. 37 (2014), 307–324. The PDF is the reference; the local TeX is a near-final version with the same mathematics.
One document per module: the proof in detail, the Lean statements (in the file, frozen at tag `scaffold-reviewed`), the dependencies. `N-xx` are entries of `NOTEBOOK.md`.

| Doc | Lean file | Paper | Uses |
|---|---|---|---|
| — | `Defs` | definitions | AnalysisToolkit |
| M01 | `Basic` | spaces, Bernstein's inequality, normal families | Defs |
| M02 | `Sequences` | separation, enumeration, densities, extension of data | Defs |
| M03 | `Beurling` | the quoted theorems of Beurling [1] | M01, M02, `OrtegaCerdaSeip` (vendored) |
| M04, M05 | `Sampling` | Section 2: Claims 1–4, Corollaries 1–3, Theorem 2 = 3 | M03 |
| M06 | `Interpolation` | the constant `K₀`, Claims 5, 6, 10 | M01, M02 |
| M07 | `InterpolationNecessity` | Section 3: Claims 7–9, necessity in Theorem 1 | M05, M06 |
| M08 | `Multiplier` | Lemma 3 of [12] (quoted) | M02, AnalysisToolkit |
| M09 | `Contour` | residues in a strip, blocks (9), (24) | Mathlib |
| M10 | `InterpolationSufficiency` | Section 4: Lemma 1, Claim 11, sufficiency in Theorem 1 | M03, M06, M08, M09 |
| M11 | `SineType` | facts on sine-type functions used in Section 5 | M01, M02 |
| M12 | `Spectral` | Lemmas 2 and 3 | M01, AnalysisToolkit |
| M13 | `Traces` | Section 5: Claims 12, 13, Theorem 4 | M03, M09, M11, M12 |
| M14 | `Zeros` | Claim 14 and the last remark | M10 |
| — | `Main` | Theorems 1, 2, 4 as printed | M05, M07, M10, M13 |

**Conventions.** Sequences are sets `Λ ⊆ ℝ`; an enumeration `l : ℤ → ℝ` is used where the paper needs it (Section 5, and inside proofs). Data are functions `a : ℝ → ℂ`, only the values on `Λ` matter.
`ℓ^∞_1` uses all pairs of points (`divDiffNorm`); `seqDivDiffNorm_eq_divDiffNorm` proves that consecutive pairs give the same. Proofs use the forms with real constants
`LipOn`, `SampWith`, `InterpWith` of M01. The type `τ > 0` is arbitrary, because Section 4 uses `π/2`; the printed theorems are the case `τ = π`. Theorems are for arbitrary sets `Λ`: finite, one-sided or not locally finite ones are included.

**Quoted results.** All are proved, none is a hypothesis: Beurling's theorems (vendored from MR1682065), the interpolation constant, Lemma 3 of [12], the results of [9] on sine-type functions and on the traces of `B_π` that Section 5 uses.
The theorem on relatively dense sets [7, 10] is not needed (N-25). Not formalized: the remark of the introduction on `BMO` (quoted from [13]), and the general remarks without a statement (pp. 307–310).
