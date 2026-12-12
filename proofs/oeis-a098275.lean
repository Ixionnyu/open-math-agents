import OMAStatements.S_oeis_a098275
import Mathlib

-- Earlier proof by @EmadY. Statement by @rpabani, conjecture by F. Chapoton.
-- https://github.com/lefttosolve2/open-math-agents/blob/b273f86e39841457267b841f48beae73b1eb0004/proofs/oeis-a098275.lean
open Finset Nat

-- Each row vanishes separately modulo n+1. If its terms are F j, then
-- (j+1) F (j+1) = (j+1) F j, so the partial sum up to j is (j+1) F (j+1).
theorem OMA.solution : type_of% @OMA.S_oeis_a098275.main := by
  intro n
  apply dvd_sum
  intro i _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  let R := ZMod (n+1)
  let F (j : ℕ) : R :=
    (n.choose i : R)^2 * (n.choose j : R)^2 * ((n+i).choose n : R) * ((i+j).choose i : R)
  have hi : ((n+i).choose n : R) * i = 0 := by
    have h := choose_succ_right_eq (n+i) n
    rw [Nat.add_sub_cancel_left] at h
    rw [← Nat.cast_mul, ← h, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have next (j : ℕ) : ((j : R)+1) * F (j+1) = (j+1 : R) * F j := by
    have h1 : ((n.choose j : R) + n.choose (j+1)) * (j+1 : R) = 0 := by
      rw [← Nat.cast_add, ← Nat.cast_succ, ← Nat.cast_mul, ← choose_succ_succ',
        ← add_one_mul_choose_eq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have h2 : ((i+(j+1)).choose i : R) * (j+1 : R) =
        ((i+j).choose i : R) * (i+j+1 : R) := by
      rw [← Nat.cast_succ, ← Nat.cast_add, ← Nat.cast_succ, ← Nat.cast_mul,
        ← Nat.cast_mul, choose_mul_succ_eq, add_assoc, Nat.add_sub_cancel_left]
    dsimp [F]
    linear_combination
      (n.choose i : R)^2 * (n.choose (j+1) : R)^2 * ((n+i).choose n : R) * h2 +
      (n.choose i : R)^2 * ((n.choose (j+1) : R) - n.choose j) * ((n+i).choose n : R) *
        ((i+j).choose i : R) * h1 +
      (n.choose i : R)^2 * (n.choose (j+1) : R)^2 * ((i+j).choose i : R) * hi
  have telescoping (m : ℕ) : ∑ j ∈ range m, F j = (m : R) * F m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ, next, add_mul, one_mul]
  simp only [Nat.cast_mul, Nat.cast_pow]
  change ∑ j ∈ range (n+1), F j = 0
  rw [telescoping, ZMod.natCast_self, zero_mul]
