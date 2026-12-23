# rv2: final review

Reviewed against the page images of `literature/2014ApplComputHarmAnal.pdf` (journal pages). No Lean build was run.

## Verdicts

| Part | Verdict |
|---|---|
| 1. `BandlimitedLipschitzChallenge.lean` | **Pass.** No findings. |
| 2. `README.md` | **Fix needed:** one row of the table is wrong (F2). |
| 3. `NOTEBOOK.md` | **Fix needed:** N-26 accuses the paper wrongly (F1). The other accusations are right. |
| 4. `fixed/` | **Fix needed:** two unnecessary changes (F1), some small points (F4-F7). No changed formula that is used for Theorem 4 spoils the result. |

No blockers. Two majors (F1, F2).

## Findings

### F1 (major). N-26 is not a mistake of the paper; changes 59 and 60 are unnecessary

N-26 says that, since the spectrum may contain `±π`, `φ` and `φ+ψ` must have the given values in a
*neighbourhood* of `[-π, π]`. This is false. Let `u` be a distribution supported in a closed interval `I`,
and `χ` a smooth function that vanishes on `I`. Then `χu = 0`: with `c` the centre of `I` and `λ < 1`, the
function `χ_λ(w) = χ(c + λ(w - c))` vanishes on a neighbourhood of `I`, so `<u, χ_λ> = 0`, and `χ_λ → χ` in
`C^∞` as `λ → 1`. (All derivatives of `χ` vanish on `I`, endpoints included, by continuity.)

* Lemma 3 (p. 323): `supp f̂ ⊂ [-π,-ε] ∪ [ε,π]`, and `1 - 2πiwφ(w)` is smooth and vanishes on the closure of
  `ε < |w| < π`. Hence `f̂ = φ ĝ` with the printed `φ`.
* Lemma 2 (p. 323): `1 - φ - ψ` is smooth and vanishes on `[-π, π]`. Hence `f = Φ⋆f + Ψ⋆f` as printed.

**Fix.** Delete N-26 from `NOTEBOOK.md`; delete the two N-26 entries of `fixed/corrections.py`; rebuild
(59 changes). If the Lean proof uses a neighbourhood, that is a convenience of the proof.

Optional, a real (harmless) slip next to it that the notebook does not list: the paper writes
`ĝ(ω) = 2πiω f̂(ω)` and `φ(w) = 1/(2πiw)` (frequency in cycles) together with `supp f̂ ⊂ [-π, π]`
(frequency in radians; on p. 308 the multiplier is `-iω`). In cycles the support of `f̂` is in `[-1/2, 1/2]`.

### F2 (major). README: the row "Claims 12, 13" does not name Claim 13

The row lists `IsBlockFamily.exists_tendstoLocallyUniformly` (Claim 12) and
`IsSineTypeSeq.tendsto_hilbertSum`. The second is the formula of the "only if" part (pp. 321-322), not
Claim 13. Claim 13 is `IsSineTypeSeq.exists_memLip_of_bounded` (`Traces.lean`), absent from the README.

**Fix.** Replace the row by two:

`| Claims 12, 13 (with the "if" part of Theorem 4) | IsSineTypeSeq.exists_isBlockFamily, IsBlockFamily.exists_tendstoLocallyUniformly; IsSineTypeSeq.exists_memLip_of_bounded | Traces/Blocks.lean, Traces.lean |`

`| The limit (17) exists; the Hilbert transform of a trace | IsSineTypeSeq.exists_tendsto_regHilbert, IsSineTypeSeq.tendsto_hilbertSum | Traces.lean |`

### F3 (minor). README: Corollaries 4 and 5 and the existence behind Claim 11

"all the numbered statements of the paper", but the table has no Corollary 4 or 5. Corollary 4 ("we may
assume that `Λ` is separated") is a reduction with no Lean theorem of its own that I found; Corollary 5 is
`exists_union_lowerDensity_pos` (`Sequences.lean`, geometric part) used with Claim 10. Claim 11 in Lean
takes the family `Φ_k` as a hypothesis; its existence, formula (9), is `exists_elementary_solutions`.

**Fix.** Add the row `| Corollaries 4, 5 (reductions) | used inside the proof of Theorem 1; Corollary 5: exists_union_lowerDensity_pos and Claim 10 | ... |`
and add `exists_elementary_solutions` to the row of Lemma 1.

### F4 (minor). N-18 and changes 49, 52: the constant depends on the side of `0` on which `α_{k₀}` lies

The constant is `a_{n*+1}/S(0)` with `n* = max{n : α_n < 0}` (since `χ_n(0) = 1` iff `α_n < 0`). N-18 says
`a_{k₀+1}/S(0)` with `λ_{k₀} < 0 < λ_{k₀+1}`. The condition on `α_n` (also after change 40) allows
`0 < α_{k₀}`, and then the constant is `a_{k₀}/S(0)`. (Checked numerically for (30), `S = sin π(z - 0.7)`,
both signs: `scratch/rv2_const.py`.) The fixed text is right only if `⇃0⇂` is read as on p. 321
(`γ_k < 0 < γ_{k+1}`), which differs from the definition of p. 319 (`max{n : λ_n < x}`). The conclusion of
Theorem 4 does not change.

**Fix.** In change 40 require `(λ_n, α_n) ∩ (B ∪ {0}) = ∅` (always possible). Then both readings agree at
`0`; add this condition to N-18. (The Lean construction takes a small common shift, so it is not affected.)

### F5 (minor). Changes 48 and 51 divide by `S'(x)`

`S'` has real zeros (for `S = cos πz`, at the integers, which can belong to `B`). The `S'(x)^{-1}` of the
printed `B₃` stays in the corrected text, although the reason of change 53 says that `S'` may be small.

**Fix.** Define `Ĩ_n(x)` as the bracket in (30), so `I_n = S' Ĩ_n`, and write `B₃ = a_{N+1} Ĩ_N(x) → 0` and
`B₂ + a_{-N}(χ_{-N}(x)/S(x) - 1/S(0)) = -a_{-N} Ĩ_{-N}(x) → 0`.

### F6 (minor). Changes 38, 39: the sentence that follows them on p. 318

The corrected text only asks that the zeros of `S` outside `Γ₁` stay away from `Γ₂`, but keeps
"`|S(x)| > c` if `dist(x, Γ₁) > ε`", which is false near a real extra zero.

**Fix.** "... and that `|S(x)| > c` if `x ∈ Γ₂` and `dist(x, Γ₁) > ε`."

### F7 (minor). `CHANGES.md`: wrong pages

Changes 6-12 are on p. 313 (not 312), changes 17-22 on p. 315 (not 314), change 30 on p. 316 (not 317).
**Fix** the page field of these entries in `corrections.py`.
Also change 43 states `f'(x) = O(|x|)` with no reason; one could add "by (28) and (29)" (Lean proves it in
Claim 12).

## Part 1: what was checked

`MemBernstein`, `MemLip`, `lipNorm`, `divDiffNorm`, `seqDivDiffNorm`, `IsSampling`, `IsInterpolating`,
`IsSeparated`, the densities (`limsup`/`liminf` for the paper's limit, `⊤` for infinitely many points),
`IsSineType`, `lastBefore` (the set is non-empty and bounded above under the hypotheses, as the zeros are
separated and indexed by `ℤ`), `hilbertSum`, `regHilbert` (`limUnder` is harmless: Theorem 4 states that
the limit exists off `Λ`, and `B` is off `Λ`), `lowerStripDensity` (counts without multiplicity; the paper's
proof gives long zero-free intervals, so nothing is lost). The nine statements are faithful and have
satisfiable hypotheses. `tendsto_hilbertSum` is for all of `B¹_π`, stronger than the paper's `f₁`.
`comparator/last_run.log` ends with "Your solution is okay!" (the run finished during this review).
`comparator/last_run.log` is untracked; commit it, since the README links to it.

## Part 3: accusations found right

N-04 (the counterexample satisfies every printed hypothesis), N-06, N-07 (including sign, denominator and
`‖F‖`), N-10, N-11, N-13, N-14, N-16, N-17 (checked by residues and numerically), N-18 (up to F4), N-19,
N-21, N-22, N-23, N-24. N-25 and N-20 (remarks) are right too.

## Part 4: checked

Changes 2-58 and 61 are correct, up to F4-F6. 59 and 60 are correct mathematics but unnecessary (F1).

## Not checked

* The proofs in Lean (only statements; no build, no `#print axioms`, no linter run: the README lines on the
  build are not verified by me; the axioms are covered by the comparator log for the nine theorems).
* The equivalence of `MemBernstein` with the spectral definition (Paley-Wiener-Schwartz, standard).
* The fixed PDF page by page: I compared the source diff with `base.tex` (first part) and `CHANGES.md`, and
  looked at Section 5; `base.tex` against the journal and the red-marked PDF were not proofread.
* `blueprint/`, `OrtegaCerdaSeip/`, licences.
