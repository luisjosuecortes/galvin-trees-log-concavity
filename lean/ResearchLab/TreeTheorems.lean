import ResearchLab.Main
import ResearchLab.TreeModel

/-! Main results stated directly for cardinalities of independent vertex sets. -/

namespace ResearchLab

theorem independentCount_eq_coefficient (m t k : ℕ) :
    TreeModel.independentCount m t k = (galvinPolynomial m t).coeff k := by
  rw [← TreeModel.countPolynomial_coeff, TreeModel.countPolynomial_eq]
  rfl

/-- The effective criterion for the literal graph, with no enumerative hypothesis. -/
theorem tree_effective_failure (m t : ℕ) (hm : 3 ≤ m) (ht : 1 ≤ t)
    (hthreshold : 4 * m ^ 2 * t ≤ 2 ^ t) :
    (TreeModel.independentCount m t (m*t+2)) ^ 2 <
      TreeModel.independentCount m t (m*t+1) *
        TreeModel.independentCount m t (m*t+3) := by
  simp_rw [independentCount_eq_coefficient]
  exact galvin_effective_failure m t hm ht hthreshold

/-- The complete diagonal result for numbers of independent vertex subsets. -/
theorem tree_diagonal_failure (t : ℕ) (ht : 4 ≤ t) :
    (TreeModel.independentCount t t (t*t+2)) ^ 2 <
      TreeModel.independentCount t t (t*t+1) *
        TreeModel.independentCount t t (t*t+3) := by
  simp_rw [independentCount_eq_coefficient]
  exact galvin_diagonal_failure t ht

end ResearchLab

#print axioms ResearchLab.independentCount_eq_coefficient
#print axioms ResearchLab.tree_effective_failure
#print axioms ResearchLab.tree_diagonal_failure
