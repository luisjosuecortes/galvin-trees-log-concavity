import ResearchLab

/-! Public signatures and transitive axiom audits for the complete result. -/

#check ResearchLab.TreeModel.Vertex
#check ResearchLab.TreeModel.Adj
#check ResearchLab.TreeModel.Independent
#check ResearchLab.TreeModel.independentCount
#check ResearchLab.TreeModel.independent_iff_no_adj
#check ResearchLab.tree_effective_failure
#check ResearchLab.tree_diagonal_failure

#print axioms ResearchLab.TreeModel.independent_iff_no_adj
#print axioms ResearchLab.TreeModel.independentEquiv
#print axioms ResearchLab.TreeModel.card_toFinset
#print axioms ResearchLab.TreeModel.countPolynomial_eq
#print axioms ResearchLab.TreeModel.countPolynomial_coeff
#print axioms ResearchLab.galvinPolynomial_coeff_tailCount
#print axioms ResearchLab.f2_upper
#print axioms ResearchLab.strict_failure_of_coefficient_bounds
#print axioms ResearchLab.four_mul_cube_le_two_pow
#print axioms ResearchLab.finite_diagonal_failure
#print axioms ResearchLab.tree_effective_failure
#print axioms ResearchLab.tree_diagonal_failure

/-- An explicit admissible parameter pair witnesses that the criterion is nonvacuous. -/
example : ∃ m t : ℕ, 3 ≤ m ∧ 1 ≤ t ∧ 4*m^2*t ≤ 2^t := by
  exact ⟨3, 9, by decide, by decide, by decide⟩
