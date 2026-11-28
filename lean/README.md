# Lean formalization

This project proves the two main results of
*An effective criterion for log-concavity failure in Galvin's trees*.
The entry points are in [ResearchLab/TreeTheorems.lean](ResearchLab/TreeTheorems.lean):

- `ResearchLab.tree_effective_failure`: for natural numbers `m ≥ 3` and
  `t ≥ 1`, the condition `4*m^2*t ≤ 2^t` implies strict log-concavity
  failure at `m*t+2`.
- `ResearchLab.tree_diagonal_failure`: the corresponding failure holds for
  `m = t` and every `t ≥ 4`.

Both statements concern `TreeModel.independentCount`, the cardinality of
the finite set of independent vertex subsets of a specified size. The
generating polynomial is derived from an explicit adjacency relation.
See [CORRESPONDENCE.md](CORRESPONDENCE.md) for the complete paper-to-Lean map.

## Toolchain and dependencies

Lean is pinned to `leanprover/lean4:v4.19.0`. Mathlib is pinned to

```text
c44e0c8ee63ca166450922a373c7409c5d26b00b
```

Install the toolchain specified by `lean-toolchain`, for example with Elan.
Keep `lake-manifest.json`; it fixes the resolved dependencies.
The Lake package remains `research_lab` and its default target is `ResearchLab`.

## Build and audit

Run these commands from `lean/`. The first retrieves the relevant pinned
Mathlib cache if it is not already available.

```sh
lake exe cache get Mathlib.Algebra.Polynomial.Reverse Mathlib.Data.Nat.Choose.Sum Mathlib.Algebra.GeomSum Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.Intervals Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum.NatFactorial Mathlib.Tactic.IntervalCases Mathlib.Data.Real.Basic Mathlib.Data.Nat.Choose.Cast
lake clean research_lab
lake build
lake env lean Audit.lean
```

The clean command removes this project's compiled modules and retains its
dependency cache. The default build imports both main theorems.
`Audit.lean` prints their signatures and twelve transitive axiom reports.
The two main axiom lists are exactly

```text
[propext, Classical.choice, Quot.sound]
```

The local development contains no admitted proofs, added axioms or
`native_decide`. The finite cases are checked by ordinary kernel reduction;
Python output is not a premise of the formal proof.

The accepted records are in
[verification/lean-2026-11-28](../verification/lean-2026-11-28/).
They are preserved byte for byte from the original run. Their historical paths
use `formalizacion/`; that directory is now named `lean/`. All Lean source
files and toolchain/dependency configuration files retain their original bytes.

For an automated replay on a Unix-like system, run from the repository root:

```sh
python3 verification/verify_formal.py --output verification/lean-replay
```

The output directory must not already exist. Use `--lake /absolute/path/to/lake`
if Lake is not on PATH. The archived accepted run is never overwritten.

## Representation and scope

The formal graph uses an explicit adjacency relation. Its independence predicate
is proved equivalent to the absence of adjacent selected vertices, and a
size-preserving equivalence proves the counting formula. Separate
`SimpleGraph.IsTree` and independence-number declarations are not part of
the formal API; their elementary structural arguments are given in the paper.
The complete main inequalities have no unproved enumerative assumptions.
