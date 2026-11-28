# Paper-to-Lean correspondence

All names in the table have prefix `ResearchLab.`. `TreeModel.` is a nested
namespace. The paper source is [paper/main.tex](../paper/main.tex) and the manuscript is [paper/main.pdf](../paper/main.pdf).

| Mathematical content | Lean declaration | Representation and scope |
| --- | --- | --- |
| Vertices and the three edge families | `TreeModel.Vertex`, `TreeModel.Edge`, `TreeModel.Adj` | `Option (Fin m × Option (Fin t × Bool))`; Boolean selects inner vertex or leaf |
| Independent vertex subsets | `TreeModel.Independent`, `TreeModel.independent_iff_no_adj` | Exactly no selected adjacent pair; adjacency is symmetric and irreflexive |
| Number of vertices | `TreeModel.vertex_card` | `1 + m + 2*m*t` for all natural parameters |
| Root decomposition / generating polynomial | `TreeModel.independentEquiv`, `TreeModel.card_toFinset`, `TreeModel.countPolynomial_eq` | Both inverse maps and cardinality preservation are proved |
| Coefficients count actual sets | `TreeModel.countPolynomial_coeff` | Coefficient equals `TreeModel.independentCount m t k` |
| Weighted deficit `D(A,B,q)` | `weightedDeficit`, `weightedDeficit_eq_coeff` | Natural subtraction; vanishing binomial terms handle out-of-range indices |
| Deficit sum for `F_(mt+d)` | `tailCount`, `reflectedBranch_coeff_tailCount`, `galvinPolynomial_coeff_tailCount` | The latter includes the root-containing contribution when `d=1` |
| Polynomial reversal | `reflect_galvinPolynomial` | Bounded-degree reflection at `m*(t+1)`; `m≥1` |
| Unweighted domination | `weightedDeficit_le` | Vandermonde's identity and nonnegative weights |
| Marked-pair binomial bound | `choose_shift_two_le` | Sufficient natural-number upper bound |
| Finite geometric estimate | `geometricNumerator_le` | `3*S ≤ 4*B^n` under `4*A≤B`, including zero parameters |
| Middle coefficient bound | `f2_upper_nat`, `f2_upper` | Integer and real forms; `m≥2`, `4*m^2*t≤2^t` |
| Adjacent coefficient lower bounds | `tailCount_lower`, `galvinPolynomial_coeff_tailCount` | Single nonnegative term plus the root contribution |
| Strict comparison | `strict_failure_of_coefficient_bounds` | Positive real factors; `m≥3`, `t≥1` |
| Exponential diagonal threshold | `four_mul_cube_le_two_pow` | All `t≥14`, with an explicit induction |
| Finite diagonal cases | `finite_diagonal_failure` | Exactly `4≤t≤13`, checked in the kernel |
| Main theorem on polynomial coefficients | `galvin_effective_failure` | Full quantified effective criterion |
| Diagonal theorem on polynomial coefficients | `galvin_diagonal_failure` | All `t≥4` |
| Main theorem on independent-set counts | `tree_effective_failure` | Paper's main theorem, no enumerative assumptions |
| Diagonal theorem on independent-set counts | `tree_diagonal_failure` | Paper's diagonal corollary, no extra hypotheses |

The dependency graph is acyclic. `GalvinDefinitions` feeds `TailCounts` and
`GalvinBounds`. `TailCounts` feeds `Coefficients` and `FiniteCases`.
`Coefficients` feeds `Reflection`. `Main` combines `Reflection`, `GalvinBounds`,
`Threshold`, and `FiniteCases`. `TreeModel` is independent of this inequality
chain; `TreeTheorems` combines it with `Main`. The default `ResearchLab.lean`
imports `TreeTheorems`. `Audit.lean` imports the completed library.

Natural-number subtraction is used only with explicit range bounds whenever
its value must equal an ordinary integer difference. Real casts occur only
inside inequalities; both final results are inequalities between natural counts.

The statement deliberately does not claim the criterion is necessary, classify
all failure indices, settle unimodality, or prove an asymptotic constant. The
paper's optional rational table and its elementary structural discussion are
not extra premises of the formal result. No external research theorem is assumed
in the proof: cited research supplies the question, construction, and comparison.
