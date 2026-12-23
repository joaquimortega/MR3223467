# Guide for the quality pass (Tau Ceti filters)

The formalization is finished and builds. You improve the files assigned to you, in your own worktree, without changing any statement of a public
theorem that another file or the paper uses. Read first `blueprint/GUIDE_impl.md` (building, locks, forbidden commands).

* **Q1, library duplicates.** For each general helper look (grep by name and by shape) in Mathlib, Tau Ceti (`.lake/packages/TauCeti`), AnalysisToolkit
  (`INDEX.md`). If it exists there, use it and delete the helper. Do not import a Tau Ceti module that is not compiled in the store.
* **Q2, project duplicates.** The same helper in two files: keep one copy, in the lower file.
* **Q3, hypotheses and imports.** Remove unused arguments, instances, `have`s, `classical`s and imports; weaken a hypothesis when it is free.
* **Q4, proofs.** No proof with more than 100 lines: split it into lemmas with a meaning (a docstring says which step of the paper or of the blueprint it is),
  not into arbitrary pieces. Name repeated expressions. Prefer lemmas in a general setting (real numbers, inner product spaces) over the special ones. Do not change the mathematical argument.
* **Q5, names and docstrings.** Every declaration has a docstring, private ones included: one or two short, plain sentences with the mathematical content (not the name again).
  Names follow the conventions of Mathlib. Auxiliary declarations used in one file only are `private`.
* **Q6, blueprint.** The "Implementation notes" of what differs from the plan go to the end of `blueprint/M*.md` (section "Implementation notes", final names), not in the Lean files: move there the notes that are now in the module docstrings, and delete the remarks tagged NOTEBOOK from the Lean files (NOTEBOOK.md has them).

No `sorry`, `axiom`, `native_decide`, `nolint`, `set_option` (no `maxHeartbeats`, no linter options). No line over 100 characters. No warnings.
Commit often on your branch, with the trailer of GUIDE_impl. At the end: `scripts/lbuild BandlimitedLipschitz`, `python3 scripts/check_statements.py scaffold-reviewed .` and a report:
what changed for each of Q1–Q6, what you looked at and left, results of the last build and of check_statements, and general lemmas that could go to a common library (name, file, one line).
