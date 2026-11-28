# Reproducibility checks

The Python programs use the standard library and exact integer arithmetic for
the mathematical checks. The recorded runs used Python 3.12.3. These computations
supplement the complete Lean proofs; Lean does not read their outputs.

Run the following commands from the repository root:

```sh
python3 verification/verify_galvin.py --max-t 16 --output verification/tree-replay.json
python3 verification/check_finite_table.py --output verification/table-replay.json
```

Use fresh output paths to retain the archived data.

| File | Purpose |
|---|---|
| `verify_galvin.py` | Compare independent sets counted on the literal tree with polynomial and deficit formulas |
| `galvin-independent-001.json` | Recorded comparison for all seventeen diagonal parameters from 0 to 16 |
| `galvin_cases.json` | Full integer triples, gaps and boundary cases used by the finite certificates |
| `check_finite_table.py` | Recompute the thirty finite-case coefficients and verify all ten bounds in the manuscript's table |
| `verify_formal.py` | Rebuild the Lean project and record its axiom audit in a fresh directory |
| `lean-2026-11-28/` | Preserved accepted build, version and axiom records |

`galvin_cases.json` retains its original generation-time status, which predates
the completed Lean verification. The final formal results and their accepted
records are described in [lean/README.md](../lean/README.md).

The table verifier reads `verification/galvin_cases.json` and
`paper/main.tex`. Its default output is `verification/finite-table-check.json`;
the explicit `--output` option selects a fresh report instead. The previous
table report is not bundled because it identifies an earlier manuscript
version. Running the verifier generates a report with the current input and
script hashes.

The accepted Lean logs and manifest are unmodified historical records. Their
original paths use `formalizacion/`; the corresponding project directory
in this repository is `lean/`. Renaming the directory did not change the
Lean proof sources or dependency configuration. See the
[formal verification instructions](../lean/README.md) for a new run.
