# Log-concavity failure in Galvin's trees

**Luis Josué Cortés Anzurez**

[Paper (PDF)](paper/main.pdf) · [Lean proof](lean/) · [Verification guide](lean/README.md) · [Paper-to-Lean correspondence](lean/CORRESPONDENCE.md)

This repository accompanies *An effective criterion for log-concavity failure in Galvin's trees*.

## Main results

Let $T_{m,t,1}$ consist of a root adjacent to $m$ vertices, each of which is the common endpoint of $t$ otherwise disjoint paths of length two. Let $i_k$ count its independent vertex sets of size $k$.

For integers $m\ge3$ and $t\ge1$,

$$
4m^2t\le 2^t
\quad\Longrightarrow\quad
i_{mt+2}^{\,2}<i_{mt+1}i_{mt+3}.
$$

The diagonal family $T_{t,t,1}$ satisfies

$$
i_{t^2+2}^{\,2}<i_{t^2+1}i_{t^2+3}
\qquad\text{for every integer }t\ge4.
$$

The construction and its independence polynomial are known. The paper establishes the effective criterion and the full diagonal statement, and compares them with the closest literature. Both results are proved in Lean for counts of actual independent vertex sets in the explicitly defined graph.

## Formal verification

The main declarations are `ResearchLab.tree_effective_failure` and `ResearchLab.tree_diagonal_failure`. The proof uses Lean **4.19.0** and Mathlib at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

After installing the pinned dependencies as described in [lean/README.md](lean/README.md):

```sh
cd lean
lake clean research_lab
lake build
lake env lean Audit.lean
```

The recorded transitive axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The finite cases are proved by kernel reduction; the Python computations are supplementary. See the [correspondence map](lean/CORRESPONDENCE.md) for the exact scope of each formal declaration.

## Contents

| Directory | Contents |
|---|---|
| [paper/](paper/) | Article, LaTeX source and bibliography |
| [lean/](lean/) | Complete Lean project, pinned dependencies and verification instructions |
| [verification/](verification/) | Exact-computation scripts, supporting data and recorded Lean verification |

The repository contains the source files needed to reproduce the proofs; downloaded dependencies and compiled Lean artifacts are not bundled.

## Citation

Luis Josué Cortés Anzurez, *An effective criterion for log-concavity failure in Galvin's trees*. Citation metadata are provided in [CITATION.cff](CITATION.cff).
