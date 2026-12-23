# Referee A: Defs, M01–M07, theorems 1 and 2, notebook N-02 to N-12

Read: the seven Lean files and `Defs`, `theorem1`, `theorem2`, blueprints M01–M07, pp. 307–316 and 319 of the PDF (page images), the statements of the later modules (for the interfaces).
Lean files of this review: `scratch/rvA_1.lean` (types with coercions), `rvA_2.lean` (two complete proofs), `rvA_3.lean`, `rvA_4.lean` (libraries).

**No blocker. No statement of M01–M07 was found false, vacuous or unfaithful.** One major, in the notebook (A1). The rest is minor.

| Module | Verdict |
|---|---|
| `Defs` | accept |
| M01 `Basic` | accept (A2) |
| M02 `Sequences` | accept (A2, A5) |
| M03 `Beurling` | accept |
| M04 `Sampling`, necessity | accept after the text correction A3 |
| M05 `Sampling`, sufficiency | accept |
| M06 `Interpolation` | accept (A2) |
| M07 `InterpolationNecessity` | accept (A2, A4) |
| `theorem1`, `theorem2` | accept |
| Notebook N-02 to N-12 | N-02 must be changed (A1); wording and a page in N-03, N-06, N-10 (A6) |

## Findings

**A1. NOTEBOOK N-02 (and the reference to it in M04.2). Major: the paper is accused of an error that is not there.**
Page 311 prints "`F' ∈ B¹_π`, `‖F'‖_{B_π} ≲ 1` because `Λ` is sampling for `B¹_π`". There `F ∈ B_π`, so `F' ∈ B_π ⊆ B¹_π`: the printed statement is true. It is only not the fact that is used, which is `F ∈ B¹_π`. Nothing "should be" `B_π`.
Fix: delete N-02 and the parenthesis "(N-02: `F'∈ B_π`.)" in M04.2; or write: "**N-02 (Claim 2).** The printed `F' ∈ B¹_π` is true; what the proof uses is `F ∈ B_π ⊆ B¹_π`, so that the sampling inequality applies to `F`."

**A2. Names captured inside proofs. Minor, but better before the freeze.**
Six theorems have as last component the name of a function that their own statement uses: `IsSeparated.insert`, `IsInterpolating.insert`, `SepWith.ultraLimit`, `InterpWith.ultraLimit`, `IsInterpolating.shiftSecond`, `MemBernstein.deriv`.
The headers are elaborated correctly (checked with `#check`). In the body, `insert ξ Λ` or `ultraLimit 𝒰 L` means the theorem itself, with confusing errors ("Application type mismatch", "fail to show termination"); I reproduced this for `insert` and `ultraLimit`.
Later theorems `IsInterpolating.…` have the same problem, for example `IsInterpolating.upperDensity_lt`, whose proof uses the set `shiftSecond Λ η ε`.
Fix: put `protected` before the six declarations; the types and the dot notation do not change. Checked in `scratch/rvA_2.lean` for `insert` and `ultraLimit`: with `protected` the same bodies compile.
```lean
protected theorem IsSeparated.insert (h : IsSeparated Λ) (ξ : ℝ) : IsSeparated (insert ξ Λ) := by
```
With `protected` on `MemBernstein.deriv`, `_root_.deriv` in `MemBernstein.norm_deriv_le` can be written `deriv`.

**A3. M04.7 (Corollary 2), a false sentence in the written proof. Minor; the conclusion is true.**
"Other distances are at least `η/2 - 2ε ≥ η/4`" is false for two points that are not moved: if `y - x ∈ [ε, η/2)`, neither has to be a second point, and their distance stays `y - x`, which is only `≥ ε`.
Fix: "Two points that are not moved are at distance `≥ ε`, and so are two moved points (`separated_diff_secondPoints`, with `2ε ≤ η`). If `y` is moved and `z` is not, and `z` is not the partner of `y`, then `|y - z| ≥ η/2` and after the move the distance is `≥ η/2 - ε ≥ ε`. So `φ(Λ)` is `ε`-separated." The choice `ε ≤ η/8` is enough.

**A4. M07, degenerate cases that a literal implementer will meet. Minor.** The statements are true in all of them; one line each is missing.
* M07.2, `Γ = ∅`: "nothing to prove" needs `0 ≤ K`. It follows from the hypothesis (`InterpWith τ Λ K` implies `0 ≤ K`: data `0`, `M = 1`; proved at the end of `scratch/rvA_1.lean`), and `ι` is not empty because it has an ultrafilter. Suggested lemma for M01:
```lean
theorem InterpWith.nonneg (h : InterpWith τ Λ K) : 0 ≤ K
```
* M07.8, `exists_interpWith_insert`: `K < 0` or `D < 0` makes the hypotheses contradictory, but `0 ≤ K'` is still asked. Take `K' = max 0 (K + (1+K)D/κ)`.
* M07.6: take `κ = 1/(n+1)`. The hypothesis `InterpWith τ (L n) K` gives `K ≥ 0` again.

**A5. Small redundancies. Minor, optional.**
* `separated_diff_secondPoints`: the hypothesis `hη : 0 < η` is not used (complete proof without it in `scratch/rvA_2.lean`, `rvA_sep`). It can be removed, or the linter will complain.
* `SepWith` (M07) is the predicate written by hand in `separated_diff_secondPoints` (M02) and in the Hausdorff form of Claim 4 (there with `<`). It could be defined in M02 and used in the first one.
* M04.1: the primitive of `sin ζ/ζ` can be avoided with `F(z) = (z-ξ) s(τ(z-ξ)/2)²`, `s(z) = sin z/z`. It is in `B_τ`, `F'(ξ) = 1`, and for `|u| ≥ R`, `u = x - ξ`: `|F(x)| ≤ 4/(τ²R)`, `|F'(x)| ≤ (2/τ²)(τ/R + 2/R²)`. For points on different sides `|F(x)-F(y)| ≤ 8/(τ²R) ≤ (4/(τ²R²))|x-y|`. The function `s` is needed in M03.5 anyway, and `csinc` in the file of MR4802989 is the same.

**A6. Wording of the notebook. Minor.**
* N-10: the sequences `Λ ∪ {ξ₊, ξ₋, ξ₁}` are on **p. 314**, not p. 313. Also, the paper says "depends only on `dist(Λ, ξ)`", which allows a dependence on large distances; write "in our proof the constant depends also on an upper bound for `dist(ξ, Λ)`".
* N-03: the hypothesis with two neighbours *is* in the printed Claim 3. Write "The claim assumes two points of `Λ \ M` near each point of `M`; this is necessary, because …".
* N-06 is correct (checked at 300 dpi: `D⁻(Σ) > 1` is printed, without prime; the TeX has the same), but it is a misprint, so it belongs to part B.

## What was checked

**Definitions.** `divDiffNorm`, `lipNorm`, `samplingConst`, `interpConst` for `Λ` empty or with one point (`divDiffNorm = 0`, not sampling for `τ ≥ 0`, `K = ∞`, `K₀ = 0`), and for `∞ · 0` (data with `divDiffNorm = ∞` are excluded or impossible; if `Λ` is not interpolating the set of constants is empty and `sInf ∅ = ∞`).
Densities with infinitely many points in an interval are `∞`. `HausdorffClose` with `≤ ε` agrees with the closed intervals of p. 311; the arguments of `WeaklyConverges` are in the order that M07.3 uses. (16), (17), `⇃x⇂` and Definition 4 agree with pp. 315 and 319.

**M01.** Negative `τ`: `IsExpTypeLE.deriv`, `norm_le_mul_exp_abs_im`, `dslope` of the toolkit have no sign hypothesis, so the statements without `hτ` are provable. `ENNReal`/real translations with `M = 0`, `K = 0` hold.

**M02.** All counts re-derived, also for finite, one-sided and not locally finite `Λ`, for density `∞` and for `ε < 0` (then `Λ = ∅`). In `exists_union_lowerDensity_pos` the constants `L ≥ 4`, `R/L ± 2` are right.

**M03.** The vendored definitions reduce to ours on real sets; the critical density `τ/π` is the same. `IsExpTypeLE` is the same by `rfl`.

**M04–M05.** `inv_samplingConst_le_add` is true also if one of the constants is `∞` or a set has at most one point; `K ≥ 1` always. Claim 3: the choice of two *different* neighbours is proved in `scratch/rvA_2.lean` (`rvA_neigh`). Constant `π < 10`.
Uniqueness: the order `ξ_0, ξ_{-1}, ξ_1, …` gives exactly the hypothesis of the toolkit theorem (`|k| ≤ (j+1)/2`). Compactness argument of M05.2 complete, with the double points.

**M06–M07.** Baire argument, `q = ε max(3τK, 4(1+3K)/η)`, the constants `2`, `4K/δ`, `α³/256`, `(16/9)cM ≤ 2cM` and the circle of radius `2α` re-derived: correct. Claim 7 is applied three times with separation and distance `α/8` and `D = α/4`: correct.

**Notebook against the PDF.** N-04: correct; the printed hypotheses are satisfied by `∅, ℤ, ℤ ∪ (ℤ+δ)`, and `K(ℤ ∪ (ℤ+δ))` is bounded as `δ → 0` (in a weak limit `G` is constant on `ℤ + t` with `G' = 0` there, so by Rolle `G'` has density 2 of zeros). N-07: correct; (2) needs `qK₀ < 1` and the first case has `q = 1/5`; in the last displayed formula of the second case the denominator is `μ_k - λ_k = 0`.
N-05, N-08, N-09, N-12: correct. N-11: correct; with two points and `dist(0, Λ_n) = R_n → ∞` one has only `‖H_n‖ = O(1/R_n)`, so `H_n(0) = O(1)`.

**Libraries.** All the names exist with the hypotheses that are assumed: `OCS.theorem1`, `theorem2`, `theorem2_sufficiency`, `exists_tendstoLocallyUniformlyOn_of_ultrafilter`; `eq_zero_of_mem_paleyWienerLp_top_of_forall_exists_zeros`, `sum_inv_sq_le_of_separated`, `IsSeparatedFor.exists_tsum_one_add_dist_rpow_le`; `orderIsoIntOfLinearSuccPredArch`, `TendstoLocallyUniformlyOn.deriv`, `ENNReal.limsup_add_le`.
`OCS.theorem1`, `OCS.theorem2`, the theorem on zeros and the one on normal families use only the standard axioms. The part of `MR4802989/PointEvaluation/Variation/Bernstein.lean` up to `norm_deriv_le` (its lines 1–554) compiles alone with the packages of this project.

**Interfaces.** M10, M13 and M14 use M01–M07 with the hypotheses that the statements have.

## Not checked

The proofs of the vendored library and of the toolkit (only statements and axioms); M08–M14 and the notebook from N-13 (only as clients of these modules); the comparator files; the counterexample of N-04 numerically.
