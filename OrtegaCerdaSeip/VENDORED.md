# Vendored code

The 50 files below are copied from the project MR1682065 (https://github.com/joaquimortega/MR1682065), commit `e30884481f3ff74bc681d81189467620f270ac93`,
Apache 2.0, author Joaquim Ortega-Cerdà: a formalization of J. Ortega-Cerdà, K. Seip, *Multipliers for entire functions and an interpolation
problem of Beurling*, J. Funct. Anal. 162 (1999), the reference [OS99] of the paper. They were written for Lean v4.36.0.

* 41 files, the import closure of `OrtegaCerdaSeip/Sufficiency/Theorem1.lean` and `OrtegaCerdaSeip/Necessity/SepCarleson.lean`, were taken as
  already ported to v4.37.0-rc2 in the project MR2500512; the first commit holds them in that form.
* 9 files (`Bernstein/Sinc.lean`, `Sampling/Density.lean`, `Sampling/Sufficiency.lean`, `Necessity/Density.lean`, the four files of `Beurling/`
  and `Main.lean`) were ported in this project; the commit that adds them holds them unchanged.

References in them to `blueprint/` and `NOTEBOOK` are to the documents of MR1682065.

- `OrtegaCerdaSeip/Bernstein/Basic.lean`
- `OrtegaCerdaSeip/Bernstein/Estimate.lean`
- `OrtegaCerdaSeip/Bernstein/NormalFamily.lean`
- `OrtegaCerdaSeip/Bernstein/PhragmenLindelof.lean`
- `OrtegaCerdaSeip/Bernstein/Sinc.lean`
- `OrtegaCerdaSeip/Beurling/Lemma2.lean`
- `OrtegaCerdaSeip/Beurling/Representation.lean`
- `OrtegaCerdaSeip/Beurling/Stability.lean`
- `OrtegaCerdaSeip/Beurling/WeakLimits.lean`
- `OrtegaCerdaSeip/Carleson/Basic.lean`
- `OrtegaCerdaSeip/Carleson/Poisson.lean`
- `OrtegaCerdaSeip/Carleson/Sequences.lean`
- `OrtegaCerdaSeip/Defs.lean`
- `OrtegaCerdaSeip/Foundations/Basic.lean`
- `OrtegaCerdaSeip/Foundations/HoloKernel.lean`
- `OrtegaCerdaSeip/Foundations/LocalEstimates.lean`
- `OrtegaCerdaSeip/Foundations/Polar.lean`
- `OrtegaCerdaSeip/Foundations/Pompeiu.lean`
- `OrtegaCerdaSeip/Foundations/Weyl.lean`
- `OrtegaCerdaSeip/Foundations/Wirtinger.lean`
- `OrtegaCerdaSeip/Interpolation/Basic.lean`
- `OrtegaCerdaSeip/Interpolation/OpenMapping.lean`
- `OrtegaCerdaSeip/Jones/Basic.lean`
- `OrtegaCerdaSeip/Jones/Estimates.lean`
- `OrtegaCerdaSeip/Jones/LayerCake.lean`
- `OrtegaCerdaSeip/Jones/Weak.lean`
- `OrtegaCerdaSeip/Lemma3/Main.lean`
- `OrtegaCerdaSeip/Lemma3/Partition.lean`
- `OrtegaCerdaSeip/Lemma3/Potential.lean`
- `OrtegaCerdaSeip/Lemma4/Kernel.lean`
- `OrtegaCerdaSeip/Lemma4/Main.lean`
- `OrtegaCerdaSeip/Lemma4/Upper.lean`
- `OrtegaCerdaSeip/Lemma4/Weak.lean`
- `OrtegaCerdaSeip/Main.lean`
- `OrtegaCerdaSeip/Necessity/Density.lean`
- `OrtegaCerdaSeip/Necessity/SepCarleson.lean`
- `OrtegaCerdaSeip/Products/Blaschke.lean`
- `OrtegaCerdaSeip/Products/BlaschkeAux.lean`
- `OrtegaCerdaSeip/Products/BlaschkeCarleson.lean`
- `OrtegaCerdaSeip/Products/Canonical.lean`
- `OrtegaCerdaSeip/Sampling/Density.lean`
- `OrtegaCerdaSeip/Sampling/Lemma5.lean`
- `OrtegaCerdaSeip/Sampling/Sufficiency.lean`
- `OrtegaCerdaSeip/Sufficiency/HA.lean`
- `OrtegaCerdaSeip/Sufficiency/HAAux.lean`
- `OrtegaCerdaSeip/Sufficiency/HADensity.lean`
- `OrtegaCerdaSeip/Sufficiency/HAPerturb.lean`
- `OrtegaCerdaSeip/Sufficiency/PoissonIntegrals.lean`
- `OrtegaCerdaSeip/Sufficiency/Potentials.lean`
- `OrtegaCerdaSeip/Sufficiency/Theorem1.lean`

## Changes made in the port
Ported from Lean v4.36.0 to v4.37.0-rc2: module headers (`module`, `public import`, `@[expose] public noncomputable section`);
numeric projections `.1`/`.2` replaced by the named ones (new linter); one line rewrapped in `Products/BlaschkeCarleson.lean`.
No statement or definition changed as a term; the only textual change in one is `a.2` to `a.property` in `conjEquivOfSymm`
(`Products/Canonical.lean`).

In the 9 files ported here the changes are of the same kind: module headers, `.property` for `.2` on subtypes (in proofs only), and
`LinearEquiv.coe_coe` replaced by its new name `LinearEquiv.coe_toLinearMap` in `Beurling/Representation.lean`; some blank lines were collapsed.
No statement or definition changed.

## Change of two statements in this project
`exists_abs_tsum_log_norm_sub_le` (`Sufficiency/HAPerturb.lean`) and `exists_abs_log_norm_perturbedF_sub_le` (`Sufficiency/HA.lean`) are stated with the constant
before the perturbation `δ` (`∃ K, ∀ δ, …` instead of `∀ δ, ∃ K, …`). The proofs are the same: they already gave such a constant. Lemma 4 of the paper needs it.
