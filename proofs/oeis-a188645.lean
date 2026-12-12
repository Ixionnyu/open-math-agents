import OMAStatements.S_oeis_a188645

-- Earlier proof by @xor2k (#22899).
-- Later contribution by @V16-git (#179248).
-- https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a188645.lean

open OMA.S_oeis_a188645 Polynomial Polynomial.Chebyshev Real

-- The half-trace is integral at n = 1. All later half-traces are
-- obtained by evaluating the integral Chebyshev polynomial Tₙ there.
theorem OMA.solution : type_of% @OMA.S_oeis_a188645.main := by
  intro x y hx hy n
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h : 0 < k x y := by unfold k; positivity
  let z := 2 * x ^ 2 + y
  have hz : cosh (log (k x y)) = (Int.castRingHom ℝ) z := by
    rw [cosh_log h, k]
    have ⟨ht, hy'⟩ : 0 ≤ (x : ℝ) ^ 2 + y ∧ (y : ℝ) ^ 2 = 1 := by
      rcases hy with rfl | rfl <;> push_cast <;> constructor <;> nlinarith
    have hs := sq_sqrt ht
    set s := √((x : ℝ) ^ 2 + y)
    have hu : (s + x) ^ 2 * (s - x) ^ 2 = 1 := by
      linear_combination (s ^ 2 - x ^ 2 + y) * hs + hy'
    rw [inv_eq_of_mul_eq_one_right hu]
    simp [z]
    nlinarith
  refine ⟨(T ℤ n).eval z, ?_⟩
  rw [zpow_neg, zpow_natCast, ← cosh_log (pow_pos h n), log_pow]
  change _ = (Int.castRingHom ℝ) ((T ℤ n).eval z)
  rw [← eval_map_apply, map_T, ← hz, T_real_cosh]
  simp
