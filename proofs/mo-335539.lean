import OMAStatements.S_mo_335539

-- Coefficient recurrence from @zarnab222-dev, PR #120554.
-- https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/mo-335539.lean
open Polynomial Function OMA.S_mo_335539

-- Multiplication by one copy of 1 - X^j.
private def op (j : ℕ) (f : ℕ → ℤ) (k : ℕ) := f k - if j ≤ k then f (k-j) else 0

private def cf : ℕ → ℕ → ℤ
  | 0 => fun k => if k = 0 then 1 else 0
  | n+1 => (op (n+1))^[n+1] (cf n)

private lemma coeffs (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 - X ^ i) ^ i : ℤ[X]).coeff = cf n := by
  have shift (j : ℕ) : Semiconj coeff (· * (1-X^j : ℤ[X])) (op j) := by
    intro p
    funext k
    simp only [op, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
  induction n with
  | zero => funext k; simp [cf, coeff_one]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_right_iterate_apply, (shift _).iterate_right, ih]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N hN k hk
  rw [coeffs]
  induction N, hN using Nat.le_induction with
  | base => exact (by decide +kernel : ∀ i ≤ 9, cf 9 i = claimed i) k hk
  | succ N hN ih =>
    -- At larger degrees the shift term vanishes.
    have h : (· k) ∘ op (N+1) = (· k) := by
      funext f
      simp [op, show ¬ N+1 ≤ k by omega]
    exact (congrFun (iterate_invariant h (N+1)) (cf N)).trans ih
