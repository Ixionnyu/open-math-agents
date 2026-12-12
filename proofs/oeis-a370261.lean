import OMAStatements.S_oeis_a370261

-- Earlier proof by @caa1982 (#9728).
-- https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a370261.lean

open Polynomial Polynomial.Chebyshev OMA.S_oeis_a370261

-- The pair (Tₘ, Uₘ₋₁) advances by multiplication by X + √(X² − 1),
-- so its norm stays 1.
private theorem pell (m : ℕ) :
    T ℤ m ^ 2 - (X ^ 2 - 1) * U ℤ ((m : ℤ) - 1) ^ 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := T_eq_X_mul_T_sub_pol_U ℤ ((m : ℤ) - 1)
    have g := U_eq_X_mul_U_add_T ℤ ((m : ℤ) - 1)
    rw [sub_add_cancel, show (m : ℤ) - 1 + 2 = m + 1 by ring] at h
    rw [sub_add_cancel] at g
    rw [Nat.cast_succ, add_sub_cancel_right, h, g]
    linear_combination ih

theorem OMA.solution : type_of% @OMA.S_oeis_a370261.main := by
  intro n hn
  let x : ℤ := 2 * n + 1
  let P := U ℤ ((n : ℤ) - 1)
  -- Uₙ₋₁(1) = n, hence n divides Uₙ₋₁(2n+1).
  have h := sub_dvd_eval_sub x 1 P
  simp [P, x, U_eval_one] at h
  obtain ⟨c, hc⟩ : (n : ℤ) ∣ P.eval x := by
    exact dvd_sub_self_right.mp (dvd_trans (dvd_mul_left _ 2) h)
  have he : (T ℤ (2 * n)).eval x - 1 = 8 * (n : ℤ)^3 * (n + 1) * c^2 := by
    have h₁ := congrArg (eval x) (pell n)
    have h₂ := congrArg (eval x) (T_mul_T ℤ n n)
    simp only [eval_sub, eval_pow, eval_mul, eval_X, eval_one, eval_ofNat, eval_add,
      sub_self, T_zero, ← two_mul] at h₁ h₂
    change (T ℤ n).eval x ^ 2 - (x^2 - 1) * P.eval x ^ 2 = 1 at h₁
    rw [hc] at h₁
    unfold x at *
    linear_combination 2 * h₁ - h₂
  refine ⟨c.natAbs, ?_⟩
  have hc' : (A370259 (2 * n) : ℝ) / (n + 1) = (c : ℝ)^2 := by
    unfold A370259
    push_cast
    rw [← Int.cast_one (R := ℝ), ← Int.cast_sub, he]
    push_cast
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    ring
  rw [a, hc', Real.sqrt_sq_eq_abs]
  simp
