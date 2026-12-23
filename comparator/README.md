# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is
stated in `BandlimitedLipschitzSolution` exactly as in `BandlimitedLipschitzChallenge`, with the same definitions, that it uses no axioms beyond
`propext`, `Quot.sound` and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../BandlimitedLipschitzChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (copied from the project) and the statements with `sorry`. Generated. |
| `../BandlimitedLipschitzSolution.lean` | Imports the project. |
| `challenge.json` | Input of the generator: the list of theorems. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
lake build BandlimitedLipschitzChallenge BandlimitedLipschitzSolution
scripts/check_constants.sh
scripts/run_comparator.sh
```

The third command is a quick comparison of the constants. `lake comparator` needs `bubblewrap`; the wrapper `scripts/bwrap-pkgs` is only
needed when `.lake/packages` is a symlink to a directory outside the project.
