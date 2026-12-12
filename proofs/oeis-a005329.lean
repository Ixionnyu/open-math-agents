import OMAStatements.S_oeis_a005329
import Mathlib

-- Earlier proof by @Mapika (#13796). Statement by @Dugongue (#11717).
-- https://github.com/lefttosolve2/open-math-agents/blob/b273f86e39841457267b841f48beae73b1eb0004/proofs/oeis-a005329.lean

open Polynomial Finset OMA.S_oeis_a005329

/-- Translate a polynomial before applying a linear functional.
The common scale s survives the binomial expansion as a single power. -/
private lemma translate_moments (L : ℤ[X] →ₗ[ℤ] ℤ) (P Q : ℤ[X]) (f : ℕ → ℤ) (z s r : ℤ)
    (h : ∀ k : ℕ, L (Q * P^k) = z * s^k * f k) (n : ℕ) :
    L (Q * (P + C (s*r))^n) =
      z * s^n * ∑ k ∈ range (n+1), r^(n-k) * n.choose k * f k := by
  rw [add_pow, mul_sum, map_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have he : Q * (P^k * C (s*r)^(n-k) * (n.choose k : ℤ[X])) =
      ((s*r)^(n-k) * (n.choose k : ℤ)) • (Q * P^k) := by
    simp only [smul_eq_C_mul, map_mul, map_pow, map_natCast]
    ring
  rw [he, map_smul, smul_eq_mul, h, mul_pow]
  have hs : s^n = s^(n-k)*s^k := by rw [← pow_add, Nat.sub_add_cancel (by simpa using hk)]
  rw [hs]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a005329.main := by
  let L : ℤ[X] →ₗ[ℤ] ℤ := lsum fun k => b k • LinearMap.id
  have hx (k : ℕ) : L (1 * X^k) = 1 * 1^k * b k := by
    simp [L, Polynomial.sum_def]
  -- The defining recurrence for b is precisely this moment identity.
  have plus (k : ℕ) : L ((X+1)^k) = 2^k * c k := by
    have e := translate_moments L X 1 b 1 1 1 hx k
    simp only [one_pow, one_mul, map_one] at e
    rw [e]
    cases k with
    | zero => simp [b, c]
    | succ k =>
      rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, b, c,
        Fin.sum_univ_eq_sum_range (fun j => ((k+1).choose j : ℤ) * b j)]
      ring
  intro n
  have he := translate_moments L (X+1) 1 c 1 2 (-1) (by simp [plus]) n
  have sub : X+1+C (2 * (-1) : ℤ) = (X : ℤ[X])-1 := by norm_num; ring
  rw [sub, one_mul, one_mul] at he
  apply mul_left_cancel₀ (by positivity : (2 : ℤ)^n ≠ 0)
  rw [← he]
  clear he
  induction n with
  | zero => simpa [a, b] using (hx 0).symm
  | succ n ih =>
    have step := translate_moments L (X+1) (X+1) b 4 2 (-1) (by
      intro k
      rw [← pow_succ', plus, c]
      ring) n
    have neg := translate_moments L X 1 b 1 1 (-1) hx n
    simp only [one_pow, one_mul, map_neg, map_one, ← sub_eq_add_neg] at neg
    rw [sub, ← neg, add_mul, one_mul, map_add] at step
    rw [pow_succ' (X-1 : ℤ[X]), sub_mul, one_mul, map_sub, a, Finset.prod_Icc_succ_top (by omega)]
    unfold a at ih
    linear_combination -step + (2^(n+2)-2)*ih
