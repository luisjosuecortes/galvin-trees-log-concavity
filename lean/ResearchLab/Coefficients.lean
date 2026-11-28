import ResearchLab.TailCounts
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Coefficient identities for the reflected Galvin polynomial. -/

namespace ResearchLab

open Polynomial
open scoped BigOperators

/-- The root-excluding branch polynomial after reflection. -/
noncomputable def reflectedBranch (t : ℕ) : ℕ[X] :=
  (1 + X) ^ t + X * (2 + X) ^ t

/-- The explicitly reflected polynomial for the rooted Galvin family. -/
noncomputable def reflectedGalvin (m t : ℕ) : ℕ[X] :=
  reflectedBranch t ^ m + X ^ (m - 1) * (2 + X) ^ (m * t)

theorem coeff_two_add_X_pow (n k : ℕ) :
    ((2 + X : ℕ[X]) ^ n).coeff k = 2 ^ (n - k) * n.choose k := by
  simpa [add_comm] using Polynomial.coeff_X_add_C_pow (2 : ℕ) n k

theorem weightedDeficit_eq_coeff (A B q : ℕ) :
    weightedDeficit A B q =
      (((2 + X : ℕ[X]) ^ A) * (1 + X) ^ B).coeff q := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_two_add_X_pow, Polynomial.coeff_one_add_X_pow, Nat.cast_id]
  simp [weightedDeficit, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem reflectedBranch_pow_expansion (m t : ℕ) :
    reflectedBranch t ^ m =
      ∑ r ∈ Finset.range (m + 1),
        X ^ r * ((2 + X : ℕ[X]) ^ (r * t) * (1 + X) ^ ((m-r)*t)) *
          (m.choose r : ℕ[X]) := by
  rw [reflectedBranch, add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [mul_pow, ← pow_mul]
  congr 1
  simp [Nat.mul_comm, mul_assoc]

theorem reflectedBranch_pow_coeff (m t d : ℕ) :
    (reflectedBranch t ^ m).coeff d =
      ∑ r ∈ Finset.range (m+1),
        if r ≤ d then m.choose r * weightedDeficit (r*t) ((m-r)*t) (d-r)
        else 0 := by
  rw [reflectedBranch_pow_expansion, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow_mul']
  by_cases h : r ≤ d
  · rw [if_pos h, if_pos h, ← weightedDeficit_eq_coeff]
    exact Nat.mul_comm _ _
  · simp [h]

theorem reflectedBranch_pow_coeff_short (m t d : ℕ) (hd : d ≤ m) :
    (reflectedBranch t ^ m).coeff d =
      ∑ r ∈ Finset.range (d+1),
        m.choose r * weightedDeficit (r*t) ((m-r)*t) (d-r) := by
  rw [reflectedBranch_pow_coeff]
  calc
    _ = ∑ r ∈ Finset.range (d+1),
          if r ≤ d then m.choose r * weightedDeficit (r*t) ((m-r)*t) (d-r)
          else 0 := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro r hr hnot
        have : d < r := by simpa using hnot
        simp [Nat.not_le.mpr this]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_range] at hr
      rw [if_pos (by omega)]

theorem reflectedBranch_coeff_tailCount (m t r : ℕ) (hr : r ≤ m) :
    (reflectedBranch t ^ m).coeff (m-r) = tailCount m t r := by
  rw [reflectedBranch_pow_coeff_short m t (m-r) (by omega)]
  rw [← Finset.sum_range_reflect
    (fun k => m.choose k * weightedDeficit (k*t) ((m-k)*t) (m-r-k)) (m-r+1)]
  unfold tailCount
  have hlen : m-r+1 = m+1-r := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro q hq
  have hqle : q ≤ m-r := by
    have hq' := Finset.mem_range.mp hq
    omega
  have hidx : m+1-r-1-q = m-(q+r) := by omega
  rw [hidx]
  have hqr : q+r ≤ m := by omega
  rw [Nat.choose_symm hqr]
  have h1 : m-(m-(q+r)) = q+r := by omega
  have h2 : m-r-(m-(q+r)) = q := by omega
  rw [h1, h2]

theorem reflectedGalvin_coeff_tailCount (m t r : ℕ)
    (hr : 1 ≤ r) (hrm : r ≤ m) :
    (reflectedGalvin m t).coeff (m-r) =
      tailCount m t r + if r=1 then 2^(m*t) else 0 := by
  rw [reflectedGalvin, Polynomial.coeff_add, reflectedBranch_coeff_tailCount m t r hrm]
  congr 1
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h : r=1
  · subst r
    simp [coeff_two_add_X_pow]
  · have : ¬m-1 ≤ m-r := by omega
    simp [this, h]

theorem tailCount_two_eq_f2 (m t : ℕ) : tailCount m t 2 = f2 m t := by
  unfold tailCount f2
  have h : m+1-2=m-1 := by omega
  rw [h]

theorem tailCount_lower (m t r : ℕ) (hrm : r ≤ m) :
    m.choose r * 2^((m-r)*t) ≤ tailCount m t r := by
  have hmem : 0 ∈ Finset.range (m+1-r) := by
    simp only [Finset.mem_range]
    omega
  have h := Finset.single_le_sum
    (fun q (_ : q ∈ Finset.range (m+1-r)) =>
      Nat.zero_le (m.choose (q+r) *
        weightedDeficit ((m-(q+r))*t) ((q+r)*t) q)) hmem
  simpa [tailCount, weightedDeficit] using h

theorem reflectedGalvin_lower_first (m t : ℕ) (hm : 1 ≤ m) :
    2^(m*t) ≤ (reflectedGalvin m t).coeff (m-1) := by
  rw [reflectedGalvin_coeff_tailCount m t 1 (by omega) hm]
  simp

theorem reflectedGalvin_middle (m t : ℕ) (hm : 2 ≤ m) :
    (reflectedGalvin m t).coeff (m-2) = f2 m t := by
  rw [reflectedGalvin_coeff_tailCount m t 2 (by omega) hm]
  simp [tailCount_two_eq_f2]

theorem reflectedGalvin_lower_third (m t : ℕ) (hm : 3 ≤ m) :
    m.choose 3 * 2^((m-3)*t) ≤ (reflectedGalvin m t).coeff (m-3) := by
  rw [reflectedGalvin_coeff_tailCount m t 3 (by omega) hm]
  simpa using tailCount_lower m t 3 hm

end ResearchLab
