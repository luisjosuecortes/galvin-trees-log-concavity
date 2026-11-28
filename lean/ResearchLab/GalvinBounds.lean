import ResearchLab.GalvinDefinitions
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An effective upper bound for Galvin's middle coefficient

All combinatorial bounds and the geometric estimate are proved over the
natural numbers. The real-valued statement is a final cast of an integral
inequality; no analytic convergence argument is required.
-/

namespace ResearchLab

open Finset

/-- Vandermonde's identity with an explicit finite range. -/
theorem choose_convolution (A B q : ℕ) :
    (∑ l ∈ range (q + 1), Nat.choose A l * Nat.choose B (q - l)) =
      Nat.choose (A + B) q := by
  rw [Nat.add_choose_eq]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Nat.choose A i * Nat.choose B j) q).symm

/-- Forgetting endpoint choices on omitted edges gives a binomial upper bound. -/
theorem weightedDeficit_le (A B q : ℕ) :
    weightedDeficit A B q ≤ 2 ^ A * Nat.choose (A + B) q := by
  unfold weightedDeficit
  calc
    _ ≤ ∑ l ∈ range (q + 1),
          (Nat.choose A l * Nat.choose B (q - l)) * 2 ^ A := by
      apply Finset.sum_le_sum
      intro l hl
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le A l))
    _ = (∑ l ∈ range (q + 1),
          Nat.choose A l * Nat.choose B (q - l)) * 2 ^ A := by
      rw [Finset.sum_mul]
    _ = 2 ^ A * Nat.choose (A + B) q := by
      rw [choose_convolution, Nat.mul_comm]

/-- A marked-pair estimate on a binomial coefficient. -/
theorem choose_shift_two_le (m q : ℕ) (hq : q + 2 ≤ m) :
    Nat.choose m (q + 2) ≤ Nat.choose m 2 * m ^ q := by
  have hp : 0 < Nat.choose (q + 2) 2 :=
    Nat.choose_pos (by omega)
  calc
    Nat.choose m (q + 2) ≤
        Nat.choose m (q + 2) * Nat.choose (q + 2) 2 :=
      Nat.le_mul_of_pos_right _ hp
    _ = Nat.choose m 2 * Nat.choose (m - 2) q := by
      simpa using (Nat.choose_mul hq (by omega : 2 ≤ q + 2))
    _ ≤ Nat.choose m 2 * Nat.choose m q := by
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose q (Nat.sub_le m 2))
    _ ≤ Nat.choose m 2 * m ^ q :=
      Nat.mul_le_mul_left _ (Nat.choose_le_pow m q)

/-- The homogeneous numerator of a finite geometric sum. -/
def geometricNumerator (A B n : ℕ) : ℕ :=
  ∑ q ∈ range (n + 1), A ^ q * B ^ (n - q)

theorem geometricNumerator_succ (A B n : ℕ) :
    geometricNumerator A B (n + 1) =
      A * geometricNumerator A B n + B ^ (n + 1) := by
  unfold geometricNumerator
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right, pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  ring

/-- A finite geometric bound requiring only natural-number arithmetic. -/
theorem geometricNumerator_le (A B n : ℕ) (h : 4 * A ≤ B) :
    3 * geometricNumerator A B n ≤ 4 * B ^ n := by
  induction n with
  | zero => simp [geometricNumerator]
  | succ n ih =>
      rw [geometricNumerator_succ, pow_succ]
      have h₁ := Nat.mul_le_mul_left A ih
      have h₂ := Nat.mul_le_mul_right (B ^ n) h
      nlinarith

/-- Each summand is bounded by a homogeneous geometric term. -/
theorem f2_summand_le (m t q : ℕ) (hq : q + 2 ≤ m) :
    Nat.choose m (q + 2) *
        weightedDeficit ((m - (q + 2)) * t) ((q + 2) * t) q ≤
      Nat.choose m 2 *
        ((m ^ 2 * t) ^ q * (2 ^ t) ^ ((m - 2) - q)) := by
  have hparts : (m - (q + 2)) * t + (q + 2) * t = m * t := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hq]
  have hw := weightedDeficit_le ((m - (q + 2)) * t) ((q + 2) * t) q
  rw [hparts] at hw
  calc
    _ ≤ (Nat.choose m 2 * m ^ q) *
        (2 ^ ((m - (q + 2)) * t) * Nat.choose (m * t) q) :=
      Nat.mul_le_mul (choose_shift_two_le m q hq) hw
    _ ≤ (Nat.choose m 2 * m ^ q) *
        (2 ^ ((m - (q + 2)) * t) * (m * t) ^ q) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow (m * t) q))
    _ = Nat.choose m 2 *
        ((m ^ 2 * t) ^ q * (2 ^ t) ^ ((m - 2) - q)) := by
      have he : m - (q + 2) = (m - 2) - q := by omega
      have ha : m ^ 2 * t = m * (m * t) := by ring
      rw [he, Nat.mul_comm ((m - 2) - q) t, pow_mul, ha, mul_pow]
      ring

/-- Domination by a finite geometric sum. -/
theorem f2_le_geometric (m t : ℕ) (hm : 2 ≤ m) :
    f2 m t ≤ Nat.choose m 2 *
      geometricNumerator (m ^ 2 * t) (2 ^ t) (m - 2) := by
  unfold f2 geometricNumerator
  rw [Finset.mul_sum]
  have hn : m - 2 + 1 = m - 1 := by omega
  rw [hn]
  apply Finset.sum_le_sum
  intro q hq
  have hq' : q + 2 ≤ m := by
    have := Finset.mem_range.mp hq
    omega
  exact f2_summand_le m t q hq'

/-- Integral form of the effective middle-coefficient bound. -/
theorem f2_upper_nat (m t : ℕ) (hm : 2 ≤ m)
    (hsmall : 4 * m ^ 2 * t ≤ 2 ^ t) :
    3 * f2 m t ≤ 4 * Nat.choose m 2 * 2 ^ ((m - 2) * t) := by
  have h₁ := Nat.mul_le_mul_left 3 (f2_le_geometric m t hm)
  have hs : 4 * (m ^ 2 * t) ≤ 2 ^ t := by nlinarith [hsmall]
  have h₂ := Nat.mul_le_mul_left (Nat.choose m 2)
    (geometricNumerator_le (m ^ 2 * t) (2 ^ t) (m - 2) hs)
  have he : (2 ^ t) ^ (m - 2) = 2 ^ ((m - 2) * t) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [he] at h₂
  nlinarith

/-- Effective bound in the real-number form used by the coefficient comparison. -/
theorem f2_upper (m t : ℕ) (hm : 2 ≤ m)
    (hsmall : 4 * m ^ 2 * t ≤ 2 ^ t) :
    (f2 m t : ℝ) ≤ (4 / 3 : ℝ) * (Nat.choose m 2 : ℝ) *
      (2 : ℝ) ^ ((m - 2) * t) := by
  have h := f2_upper_nat m t hm hsmall
  have hr : (3 : ℝ) * (f2 m t : ℝ) ≤
      4 * (Nat.choose m 2 : ℝ) * (2 : ℝ) ^ ((m - 2) * t) := by
    exact_mod_cast h
  nlinarith

#print axioms weightedDeficit_le
#print axioms choose_shift_two_le
#print axioms geometricNumerator_le
#print axioms f2_upper_nat
#print axioms f2_upper

end ResearchLab

