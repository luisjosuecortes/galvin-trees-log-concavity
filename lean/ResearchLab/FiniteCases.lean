import ResearchLab.TailCounts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Kernel-checked finite parameters for the diagonal Galvin family

These checks cover the parameters below the uniform analytic threshold.
Every arithmetic certificate is checked by Lean's kernel.
-/

namespace ResearchLab

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The diagonal family has a strict log-concavity failure for every
parameter from four through thirteen. -/
theorem finite_diagonal_failure (t : ℕ) (ht : 4 ≤ t) (ht' : t ≤ 13) :
    (tailCount t t 2) ^ 2 <
      (2 ^ (t * t) + tailCount t t 1) * tailCount t t 3 := by
  interval_cases t <;>
    simp only [tailCount, weightedDeficit,
      Nat.choose_eq_descFactorial_div_factorial] <;>
    decide

#print axioms finite_diagonal_failure

end ResearchLab
