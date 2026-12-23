# Guide for implementers
Replace the `sorry`s of your files by proofs, following `blueprint/Mxx_*.md`. Statements are frozen at tag `scaffold-reviewed`
(`python3 scripts/check_statements.py scaffold-reviewed .` must report no change). You may add helper lemmas (private, or with a docstring) and
split files. If a frozen statement is false, unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it.
No sorry left in what you report as done, no axiom, admit, native_decide, `maxHeartbeats` above 800000, no linter suppression
(`set_option linter…`, `have _ := h`, `_h`): fix the code. Search Mathlib and `.lake/packages/TauCeti` first; sibling projects
(finished projects in `../MR*`, listed in `workers/reports`; Apache-2.0) may be copied with a provenance line.
Record deviations in "Implementation notes" at the end of the module document; mistakes of the *paper* there too, tagged NOTEBOOK.
Mechanics: work only in your own worktree and branch; build single modules with `scripts/lbuild BandlimitedLipschitz.Name` (memory-capped,
waits for a free slot; never plain `lake build`, never `lake update/clean/cache`); never modify `.lake/packages`, `Defs.lean` or sibling
projects. Scratch files in `scratch/` (gitignored). Stage files by name, commit often (a usage limit may interrupt you), do not push. Commit messages end with
`Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.
Final report: per declaration proved / not proved (why), statement problems, last build lines, check_statements output.

Practical notes.
* The build lock is shared by all agents, so a build may wait. Work on scratch files that import only the module you need
  (`scripts/lbuild --file scratch/x.lean`), prove several lemmas per round, and use `sorry` for the parts not yet done. Do not poll in tight loops.
* Results of other modules (still `sorry` there) may be used as black boxes through their statements. Do not edit files of other modules; if you need another
  statement from them, prove it as a private helper in your file, or report it.
* Files use the module system (`module`, `public import`, `@[expose] public noncomputable section`). A lemma that is an unknown identifier is often
  missing a `public import` of the Tau Ceti file that contains it.
* The linters of `lakefile.toml` must be silent in your files: no unused variables, no `simp` warnings, lines ≤ 100, no `Classical` decidability remarks.
* You may put `omit [..] in` before a theorem when `linter.unusedSectionVars` asks for it; this is not a change of the statement. `Defs.lean` and all `variable` lines are frozen too.
* If you cannot finish something, say exactly which declarations still contain `sorry`. An honest partial result is useful; a hidden gap is not.
* Only Tau Ceti modules that are already compiled can be imported (the package store is mounted read-only).
* Keep commands short: build one module, not everything; run independent non-Lean commands in parallel.
* **The paper.** `/data/lean/papers-lean/MR3223467/literature/2014ApplComputHarmAnal.pdf`, 18 pages; `literature/` is read-only for you. Entries `N-xx` are in `NOTEBOOK.md`: where the paper is wrong, follow the blueprint.
* **Libraries.** Index of the common library: `/data/lean/papers-lean/toolkit-releases/v0.3.0/INDEX.md` (`.lake/packages/AnalysisToolkit`). `OrtegaCerdaSeip/` is vendored (Beurling's theorems): use it, do not change it.
* **Forbidden in proofs**: `TauCeti.exists_paleyWienerFunction_of_exp_type` and everything that goes through `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber` (the comparator runs out of memory).
* **Scratch files.** Keep helper scripts and scratch files in `scratch/` of your own worktree, not in the shared session scratchpad: other agents use the same names there.
* **Memory.** One Lean process has 7 GB. Split a slow proof into lemmas; do not raise the limit.
* **Proofs of the referees.** `scratch/rv*.lean` in the main folder (local, read-only for you) may have compiled proofs of some steps; copy them.
* Replace deprecated names (`fourier` is `AddCircle.fourier`).
* **Names in this Mathlib.** `enorm` in theorem names is now `eNorm` (`Lp.eNorm_toLp`, `eNorm_mul`, `eNorm_integral_le_lintegral_eNorm`, `eLpNorm_one_eq_lintegral_eNorm`). `if_pos`/`if_neg` are `ite_eq_left`/`ite_eq_right`,
  `measurable_pi_lambda` is `Measurable.of_eval`, `Set.mem_setOf_eq` is `Set.mem_ofPred_eq`, `ENNReal.tsum_le_tsum` is `tsum_le_tsum`, `Complex.exp_nat_mul` is `Complex.exp_natCast_mul`, `continuous_finset_prod` is `continuous_finsetProd`,
  `Finsupp.finset_sum_apply` is `Finset.sum_apply'`. `eLpNorm` is `∞` for functions that are not a.e. strongly measurable; `eLpNorm_exponent_top` has a measurability hypothesis.
* More names: `Finset.prod_le_prod₀` for nonnegative reals; `tsum_add`, `tsum_prod` without `ENNReal.`; `Set.sdiff_subset`; `push Not`; `continuous_subtypeVal`; `Submodule.orthogonalProjectionOnto`; `List.TFAE.out` counts from 1.
