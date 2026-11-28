import ResearchLab.Reflection
import ResearchLab.GalvinBounds
import ResearchLab.Threshold
import ResearchLab.FiniteCases

/-! The complete coefficient theorem and the uniform diagonal corollary. -/

namespace ResearchLab

/-- An explicit sufficient condition for a strict log-concavity failure. -/
theorem galvin_effective_failure (m t : ℕ) (hm : 3 ≤ m) (ht : 1 ≤ t)
    (hthreshold : 4 * m ^ 2 * t ≤ 2 ^ t) :
    ((galvinPolynomial m t).coeff (m*t+2)) ^ 2 <
      (galvinPolynomial m t).coeff (m*t+1) *
        (galvinPolynomial m t).coeff (m*t+3) := by
  have haNat : 2^(m*t) ≤ (galvinPolynomial m t).coeff (m*t+1) := by
    rw [galvinPolynomial_coeff_tailCount m t 1 (by omega) (by omega)]
    simp
  have hbEq : (galvinPolynomial m t).coeff (m*t+2) = f2 m t := by
    rw [galvinPolynomial_coeff_tailCount m t 2 (by omega) (by omega)]
    simpa using tailCount_two_eq_f2 m t
  have hcNat : m.choose 3 * 2^((m-3)*t) ≤
      (galvinPolynomial m t).coeff (m*t+3) := by
    rw [galvinPolynomial_coeff_tailCount m t 3 (by omega) hm]
    simpa using tailCount_lower m t 3 hm
  have hreal := strict_failure_of_coefficient_bounds m t
      ((galvinPolynomial m t).coeff (m*t+1) : ℝ)
      ((galvinPolynomial m t).coeff (m*t+2) : ℝ)
      ((galvinPolynomial m t).coeff (m*t+3) : ℝ)
      hm ht hthreshold
      (by exact_mod_cast haNat)
      (Nat.cast_nonneg _)
      (by rw [hbEq]; exact f2_upper m t (by omega) hthreshold)
      (by exact_mod_cast hcNat)
  exact_mod_cast hreal

/-- Galvin's diagonal family fails log-concavity at `t^2+2` for every `t >= 4`. -/
theorem galvin_diagonal_failure (t : ℕ) (ht : 4 ≤ t) :
    ((galvinPolynomial t t).coeff (t*t+2)) ^ 2 <
      (galvinPolynomial t t).coeff (t*t+1) *
        (galvinPolynomial t t).coeff (t*t+3) := by
  by_cases hlarge : 14 ≤ t
  · apply galvin_effective_failure t t (by omega) (by omega)
    simpa only [show 4*t^2*t = 4*t^3 by ring] using
      four_mul_cube_le_two_pow t hlarge
  · rw [galvinPolynomial_coeff_tailCount t t 2 (by omega) (by omega),
      galvinPolynomial_coeff_tailCount t t 1 (by omega) (by omega),
      galvinPolynomial_coeff_tailCount t t 3 (by omega) (by omega)]
    simpa [Nat.add_comm] using finite_diagonal_failure t ht (by omega)

end ResearchLab

#print axioms ResearchLab.galvin_effective_failure
#print axioms ResearchLab.galvin_diagonal_failure
