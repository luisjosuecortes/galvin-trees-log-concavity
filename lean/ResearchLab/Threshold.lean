import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Lean.Elab.Tactic.Omega

/-!
# An explicit exponential threshold

This file proves the arithmetic threshold used for the proposed Galvin-family
parameter range. It does not, by itself, prove an independence-polynomial theorem.
-/

namespace ResearchLab

/-- Once `t >= 4`, increasing `t` by one multiplies its cube by at most two. -/
theorem cube_succ_le_double {t : ℕ} (ht : 4 ≤ t) :
    (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 4 := ⟨t - 4, by omega⟩
  nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2), Nat.zero_le k]

/-- The explicit bound starts at 14; the preceding value 13 fails. -/
theorem four_mul_cube_le_two_pow (t : ℕ) (ht : 14 ≤ t) :
    4 * t ^ 3 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hc := cube_succ_le_double (t := t) (by omega)
    calc
      4 * (t + 1) ^ 3 ≤ 4 * (2 * t ^ 3) := Nat.mul_le_mul_left 4 hc
      _ = 2 * (4 * t ^ 3) := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by simp [pow_succ, Nat.mul_comm]

theorem threshold_fails_at_thirteen : ¬ 4 * (13 : ℕ) ^ 3 ≤ 2 ^ 13 := by
  norm_num

/-- A coarse ratio bound suffices for the strict coefficient comparison. -/
theorem choose_two_sq_le_sq_mul_choose_three (m : ℕ) (hm : 3 ≤ m) :
    (m.choose 2 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (m.choose 3 : ℝ) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have htwo : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 :=
    Nat.cast_choose_two ℝ m
  have hthreeMul : (m.choose 3 : ℝ) * 3 =
      (m.choose 2 : ℝ) * ((m : ℝ) - 2) := by
    have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_succ_right_eq m 2)
    simpa only [Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (show 2 ≤ m by omega)] using h
  have hthree : (m.choose 3 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
    rw [htwo] at hthreeMul
    nlinarith
  have hfactor : 0 ≤ (m : ℝ) ^ 2 * ((m : ℝ) - 1) *
      (2 * (m : ℝ) - 1) * ((m : ℝ) - 3) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
      (by linarith)
  have hid : (m : ℝ) ^ 2 * (m.choose 3 : ℝ) - (m.choose 2 : ℝ) ^ 2 =
      ((m : ℝ) ^ 2 * ((m : ℝ) - 1) *
        (2 * (m : ℝ) - 1) * ((m : ℝ) - 3)) / 12 := by
    rw [htwo, hthree]
    ring
  have : 0 ≤ (m : ℝ) ^ 2 * (m.choose 3 : ℝ) - (m.choose 2 : ℝ) ^ 2 := by
    rw [hid]
    exact div_nonneg hfactor (by norm_num)
  linarith

/-- The three explicit coefficient estimates force a strict log-concavity failure. -/
theorem strict_failure_of_coefficient_bounds
    (m t : ℕ) (a b c : ℝ)
    (hm : 3 ≤ m) (ht : 1 ≤ t)
    (hthreshold : 4 * m ^ 2 * t ≤ 2 ^ t)
    (ha : (2 : ℝ) ^ (m * t) ≤ a)
    (hb0 : 0 ≤ b)
    (hb : b ≤ (4 / 3 : ℝ) * (m.choose 2 : ℝ) *
      (2 : ℝ) ^ ((m - 2) * t))
    (hc : (m.choose 3 : ℝ) * (2 : ℝ) ^ ((m - 3) * t) ≤ c) :
    b ^ 2 < a * c := by
  let q : ℝ := 2 ^ t
  let u : ℝ := 2 ^ ((m - 3) * t)
  have hq : 0 < q := pow_pos (by norm_num) _
  have hu : 0 < u := pow_pos (by norm_num) _
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hthresholdR : 4 * (m : ℝ) ^ 2 * (t : ℝ) ≤ q := by
    change 4 * (m : ℝ) ^ 2 * (t : ℝ) ≤ (2 : ℝ) ^ t
    exact_mod_cast hthreshold
  have hqbound : 4 * (m : ℝ) ^ 2 ≤ q := by
    nlinarith [sq_nonneg (m : ℝ)]
  have hc3pos : (0 : ℝ) < (m.choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos hm
  have hc2nonneg : (0 : ℝ) ≤ (m.choose 2 : ℝ) := Nat.cast_nonneg _
  have hchoose := choose_two_sq_le_sq_mul_choose_three m hm
  have hm2pos : (0 : ℝ) < (m : ℝ) ^ 2 := by nlinarith
  have hratio : ((4 / 3 : ℝ) * (m.choose 2 : ℝ)) ^ 2 <
      (m.choose 3 : ℝ) * q := by
    have hprodpos := mul_pos hm2pos hc3pos
    have hlast := mul_le_mul_of_nonneg_left hqbound (le_of_lt hc3pos)
    calc
      ((4 / 3 : ℝ) * (m.choose 2 : ℝ)) ^ 2 ≤
          (16 / 9 : ℝ) * ((m : ℝ) ^ 2 * (m.choose 3 : ℝ)) := by
        nlinarith
      _ < 4 * ((m : ℝ) ^ 2 * (m.choose 3 : ℝ)) := by nlinarith
      _ ≤ (m.choose 3 : ℝ) * q := by nlinarith
  have hexpA : m * t = (m - 3) * t + t * 3 := by
    have h : m = (m - 3) + 3 := by omega
    calc
      m * t = ((m - 3) + 3) * t := congrArg (fun z : ℕ => z * t) h
      _ = (m - 3) * t + t * 3 := by ring
  have hexpB : (m - 2) * t = (m - 3) * t + t := by
    have h : m - 2 = (m - 3) + 1 := by omega
    calc
      (m - 2) * t = ((m - 3) + 1) * t := congrArg (fun z : ℕ => z * t) h
      _ = (m - 3) * t + t := by ring
  have hpowA : (2 : ℝ) ^ (m * t) = u * q ^ 3 := by
    rw [hexpA, pow_add, pow_mul (2 : ℝ) t 3]
  have hpowB : (2 : ℝ) ^ ((m - 2) * t) = u * q := by
    rw [hexpB, pow_add]
  rw [hpowA] at ha
  rw [hpowB] at hb
  change (m.choose 3 : ℝ) * u ≤ c at hc
  have hU0 : 0 ≤ (4 / 3 : ℝ) * (m.choose 2 : ℝ) * (u * q) :=
    mul_nonneg (mul_nonneg (by norm_num) hc2nonneg)
      (mul_nonneg hu.le hq.le)
  have hb2 : b ^ 2 ≤ ((4 / 3 : ℝ) * (m.choose 2 : ℝ) * (u * q)) ^ 2 :=
    (sq_le_sq₀ hb0 hU0).2 hb
  have hfactorpos : 0 < u ^ 2 * q ^ 2 :=
    mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hq)
  have hcore : ((4 / 3 : ℝ) * (m.choose 2 : ℝ) * (u * q)) ^ 2 <
      (u * q ^ 3) * ((m.choose 3 : ℝ) * u) := by
    have h := mul_lt_mul_of_pos_right hratio hfactorpos
    convert h using 1 <;> ring
  have ha0 : 0 ≤ a :=
    le_trans (mul_nonneg hu.le (pow_nonneg hq.le _)) ha
  have hac := mul_le_mul ha hc (mul_nonneg hc3pos.le hu.le) ha0
  exact lt_of_le_of_lt hb2 (lt_of_lt_of_le hcore hac)

end ResearchLab

#print axioms ResearchLab.cube_succ_le_double
#print axioms ResearchLab.four_mul_cube_le_two_pow
#print axioms ResearchLab.choose_two_sq_le_sq_mul_choose_three
#print axioms ResearchLab.strict_failure_of_coefficient_bounds
