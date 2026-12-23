# M08 — `Multiplier.lean` (Lemma 3 of [12], quoted on p. 316)

Dependencies: M02; AnalysisToolkit `Complex.LogModulus` (`IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp_univ`), `Complex.LogPotential` (`integral_log_norm_sub_mul_laplacian`, `integral_integral_log_norm_sub_mul_laplacian`).

**Idea** (that of [12]). Look for `S` with `log|S| = v`, `v(z) = τ|Im z| + ∑_j u_j(z)`, where `u_j` is the logarithmic potential of a measure of mass zero and first moment zero in the `j`-th cell of a partition of `ℝ`: zeros in the cell minus the density `(τ/π) dt`.

1. **Cells and zeros.** By `upperDensity_lt_iff` there are `d' < τ/π` and `R₀` with `#(Λ ∩ (x, x+R)) ≤ d'R` for `R ≥ R₀`. Take an integer `N` large and `L = Nπ/τ`, so that `(L+1) d' ≤ N - 2`, `L ≥ R₀`. `I_j = [jL, (j+1)L)`, centre `c_j`; `n_j = #(Λ ∩ I_j) ≤ N - 2` (`I_j` is in an open interval of length `L + 1`). `M_j = N - n_j ≥ 2` additional zeros at
   `w_{j,k} = a_j + i e_k`, `a_j = (N c_j - ∑_{λ∈Λ∩I_j} λ)/M_j` real, `e_k ∈ {±1, ±2}` with `∑_k e_k = 0`: `+1, -1` alternating if `M_j` is even; `1, 1, -2` and then `±1` in pairs if `M_j` is odd (`≥ 3`). Since `|∑_λ (λ - c_j)| ≤ NL`, `|a_j - c_j| ≤ NL`. So the zeros of the cell are in the disc `|z - c_j| ≤ ρ := NL + L + 2`. Zeros can be repeated; `n(w)` is the number of times that `w` appears (`n = 1` on `Λ`).
   `Z = {w_{j,k}}`: `1 ≤ |Im w| ≤ 2`; relatively dense (`|w_{j,k} - x| ≤ ρ + L` for `x ∈ I_j`); real parts `a_j`, at most `2ρ/L + 3` in an interval of length one.
2. **Potentials.** `μ_j = ∑_{zeros w of the cell} δ_w - (τ/π) 1_{I_j} dt`: mass `N - N = 0`, first moment `∑ w - N c_j = 0`, total variation `2N`. `u_j(z) = ∫ log|z - w| dμ_j(w)`. For `|z - c_j| ≥ 2ρ`: `log|z-w| - log|z-c_j| + Re((w-c_j)/(z-c_j))` is `O(ρ²/|z-c_j|²)`, uniformly for `|w-c_j| ≤ ρ` (Taylor of `log(1-ζ)`, `|ζ| ≤ 1/2`). By the two moments
   `|u_j(z)| ≤ C ρ² N/|z-c_j|²`. So `∑_j |u_j|` converges uniformly on compact sets after removing finitely many `j`, and `∑_{|z-c_j| ≥ 2ρ} |u_j(z)| ≤ C'` for all `z` (`c_j` equally spaced).
   For `|z - c_j| < 2ρ` (at most `4ρ/L + 1` indices): the potential of the density is between `-C` and `C` (`∫_{I_j}|log|z-t||dt` is bounded), and `∑ log|z-w| ≤ N log(3ρ)`; if `|z - w| ≥ κ` for all zeros it is `≥ N log κ` (`κ ≤ 1`).
3. **Bounds of `v`.** `v ≤ τ|Im z| + C` everywhere (convention `log 0 = 0` is harmless: use 4), and `v ≥ τ|Im z| - C_κ` if `z` is at distance `≥ κ` from all zeros. For `x ∈ ℝ` with `dist(x, Λ) ≥ d`, `d ≤ 1`: the additional zeros are at distance `≥ 1`, and among the points of `Λ` (`α`-separated) at most one is at distance `< α/2`: so `v(x) ≥ log d - C` for `d > 0`.
4. **Weak Laplacian.** `IsWeakLogModulus univ v n`: the support of `n` is locally finite; `v` is continuous off it (each `u_j` is, by continuity of `z ↦ ∫_{I_j} log|z-t|dt` and of `log|z-w|`; locally uniform sum) and locally integrable (finite sum of logarithms plus a bounded function on each compact set). For a test function `χ`:
   `∫ u_j Δχ = 2π ∫ χ dμ_j` (toolkit), `∫ τ|Im z| Δχ = 2τ ∫_ℝ χ(t) dt` (Fubini; `∫ |y| ∂²_y χ dy = 2χ(x,0)` by parts twice, `∫ ∂²_x χ dx = 0`), and the sum commutes with the integral (uniform convergence on the support). Sum: `2τ∫_ℝ χ + 2π∑_w χ(w) - 2π(τ/π)∫_ℝ χ = 2π∑ n(w)χ(w)`.
5. The toolkit gives `S` entire with `|S| = e^v` off the zeros and zeros of order `n`. The upper bound extends to the zeros (`S = 0` there).

If it is easier, `exists_isMultiplier` can first be proved with `τ = π` and scaled (`z ↦ S(τz/π)`; then `Im` of the additional zeros is scaled, so choose them after the scaling): not recommended, `τ` is harmless in the proof.

## Implementation notes

* The construction is the one above, with no change of the statement `exists_isMultiplier`.
* The cells and zeros are in `Multiplier/Zeros.lean`, the potentials in `Multiplier/Potential.lean`, the Laplacian of
  `|Im z|` in `Multiplier/Laplacian.lean`.
* Step 4 is split into `locallyIntegrable_logModulus`, `continuousAt_logModulus`, `integral_logModulus_mul_laplacian`
  (with `integral_tailPot_mul_laplacian` and `sum_integral_cell_eq`) and `finsum_zeroMult_mul_eq`.
* The bounds of `S` away from the zeros and on `ℝ` are `exists_sub_le_logModulus` and `exists_log_sub_le_logModulus`.
