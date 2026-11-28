import ResearchLab.Coefficients
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Linarith

/-! The reflected and ordinary Galvin polynomials agree coefficient by coefficient. -/

namespace ResearchLab
open Polynomial

/-- The ordinary generating polynomial obtained by conditioning on the root. -/
noncomputable def galvinPolynomial (m t : ℕ) : ℕ[X] :=
  ((1 + 2*X)^t + X*(1+X)^t)^m + X*(1+2*X)^(m*t)

theorem reflect_power_bound (p : ℕ[X]) (d n : ℕ) (hp : p.natDegree ≤ d) :
    Polynomial.reflect (n*d) (p^n) = (Polynomial.reflect d p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Polynomial.reflect_mul _ _
      (Polynomial.natDegree_pow_le_of_le n hp) hp, ih, pow_succ]

theorem degree_one_add_X : (1+X : ℕ[X]).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le <;> simp

theorem degree_one_add_two_X : (1+2*X : ℕ[X]).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · simpa using (Polynomial.natDegree_mul_le (p := (2 : ℕ[X])) (q := X))

theorem reflect_one_add_X : Polynomial.reflect 1 (1+X : ℕ[X]) = 1+X := by
  simp [Polynomial.reflect_add, add_comm]

theorem reflect_one_add_two_X : Polynomial.reflect 1 (1+2*X : ℕ[X]) = 2+X := by
  rw [Polynomial.reflect_add]
  have htwo : (2 : ℕ[X]) = C (2 : ℕ) := by simp
  rw [htwo, Polynomial.reflect_C_mul]
  simp [add_comm]

theorem reflect_one_add_X_power (t : ℕ) :
    Polynomial.reflect t ((1+X : ℕ[X])^t) = (1+X)^t := by
  simpa only [Nat.mul_one, reflect_one_add_X] using
    reflect_power_bound (1+X) 1 t degree_one_add_X

theorem reflect_one_add_two_X_power (t : ℕ) :
    Polynomial.reflect t ((1+2*X : ℕ[X])^t) = (2+X)^t := by
  simpa only [Nat.mul_one, reflect_one_add_two_X] using
    reflect_power_bound (1+2*X) 1 t degree_one_add_two_X

theorem degree_forward_branch (t : ℕ) :
    (((1+2*X : ℕ[X])^t + X*(1+X)^t)).natDegree ≤ t+1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact (Polynomial.natDegree_pow_le_of_le t degree_one_add_two_X).trans (by omega)
  · have h := Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_X_le (R := ℕ))
      (Polynomial.natDegree_pow_le_of_le t degree_one_add_X)
    simpa [Nat.add_comm] using h

theorem reflect_forward_branch (t : ℕ) :
    Polynomial.reflect (t+1) ((1+2*X : ℕ[X])^t + X*(1+X)^t) =
      reflectedBranch t := by
  rw [Polynomial.reflect_add]
  have hfirst : Polynomial.reflect (t+1) ((1+2*X : ℕ[X])^t) =
      (2+X)^t * X := by
    calc
      _ = Polynomial.reflect (t+1) (((1+2*X : ℕ[X])^t)*1) := by rw [mul_one]
      _ = Polynomial.reflect t ((1+2*X : ℕ[X])^t) * Polynomial.reflect 1 1 :=
        Polynomial.reflect_mul _ _
          (by simpa using Polynomial.natDegree_pow_le_of_le t degree_one_add_two_X)
          (by simp)
      _ = _ := by simp [reflect_one_add_two_X_power]
  have hsecond : Polynomial.reflect (t+1) (X*(1+X : ℕ[X])^t) = (1+X)^t := by
    rw [show t+1=1+t by omega, Polynomial.reflect_mul _ _
      (Polynomial.natDegree_X_le (R := ℕ))
      (by simpa using Polynomial.natDegree_pow_le_of_le t degree_one_add_X)]
    simp [reflect_one_add_X_power]
  rw [hfirst, hsecond]
  simp [reflectedBranch, add_comm, mul_comm]

theorem reflect_galvinPolynomial (m t : ℕ) (hm : 1 ≤ m) :
    Polynomial.reflect (m*(t+1)) (galvinPolynomial m t) = reflectedGalvin m t := by
  rw [galvinPolynomial, Polynomial.reflect_add]
  have hbranch := reflect_power_bound
    ((1+2*X : ℕ[X])^t + X*(1+X)^t) (t+1) m (degree_forward_branch t)
  rw [reflect_forward_branch] at hbranch
  rw [hbranch]
  have hroot : Polynomial.reflect (m*(t+1)) (X*(1+2*X : ℕ[X])^(m*t)) =
      X^(m-1) * (2+X)^(m*t) := by
    have he : m*(t+1)=m*t+m := by ring
    rw [he, mul_comm X _, Polynomial.reflect_mul _ _
      (by simpa using Polynomial.natDegree_pow_le_of_le (m*t) degree_one_add_two_X)
      (by simpa using hm)]
    rw [reflect_one_add_two_X_power]
    have hx : Polynomial.reflect m (X : ℕ[X]) = X^(m-1) := by
      simpa [Polynomial.revAt_le hm] using
        (Polynomial.reflect_monomial (R := ℕ) m 1)
    rw [hx, mul_comm]
  rw [hroot]
  rfl

theorem galvinPolynomial_coeff_tailCount (m t r : ℕ)
    (hr : 1 ≤ r) (hrm : r ≤ m) :
    (galvinPolynomial m t).coeff (m*t+r) =
      tailCount m t r + if r=1 then 2^(m*t) else 0 := by
  have hm : 1 ≤ m := le_trans hr hrm
  have h := congrArg (fun p : ℕ[X] => p.coeff (m-r)) (reflect_galvinPolynomial m t hm)
  dsimp only at h
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by nlinarith [Nat.sub_le m r])] at h
  have he : m*(t+1)-(m-r)=m*t+r := by
    have hmr : m-r+r=m := Nat.sub_add_cancel hrm
    have hform : m*(t+1)=m*t+m := by ring
    omega
  rw [he, reflectedGalvin_coeff_tailCount m t r hr hrm] at h
  exact h

end ResearchLab
