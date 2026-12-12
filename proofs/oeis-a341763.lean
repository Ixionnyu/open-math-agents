import OMAStatements.S_oeis_a341763
import Mathlib
-- Earlier proof by @Squee451 (#33782).
-- https://github.com/lefttosolve2/open-math-agents/blob/db58017638aed85dbb8fb400aa88fb85b8a3220d/proofs/oeis-a341763.lean

open OMA.S_oeis_a341763

-- A structurally recursive copy for the finite check.
private def cubes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n=0 then 0 else (n%10)^3 + cubes k (n/10)

private theorem next (n : ℕ) (h : 0 < n) :
    step n = (n%10)^3 + step (n/10) := by
  simp [step, Nat.digits_def' (by decide : 1 < 10) h]

private theorem correct (k n : ℕ) (h : n < k) : cubes k n = step n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hn : n=0
    · simp [cubes, hn, step]
    rw [cubes, if_neg hn, next n (by omega), ih _ (by omega)]

-- Bounding a digit cube by both 81d and 729 gives a linear bound after
-- stripping two digits, so no digit-length estimates are needed.
private theorem bounds (n : ℕ) :
    (0 < n → 0 < step n) ∧ step n % 3 = n % 3 ∧ step n ≤ 81*n ∧
    step n ≤ 729 + 81*(n/10) ∧ step n ≤ 1458 + n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · simp [hz,step]
    obtain ⟨hp,he,h₁,h₂,_⟩ := ih (n/10) (by omega)
    rw [next n (by omega)]
    have digit : ∀ i : Fin 10, i.val ≤ i.val^3 ∧ i.val^3%3=i.val%3 ∧
        i.val^3 ≤ 81*i.val ∧ i.val^3 ≤ 729 := by decide
    have facts := digit ⟨n%10,by omega⟩
    dsimp only at facts
    omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem small : ∀ k : Fin 972, (fun n => cubes (n+1) n)^[13] (3*(k.val+1)) = 153 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a341763.main := by
  intro n hn hd
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2916
    · obtain ⟨k,rfl⟩ := hd
      have hs := small ⟨k-1, by omega⟩
      rw [show (fun n => cubes (n+1) n)=step by funext n; exact correct _ _ (by omega)] at hs
      dsimp only at hs
      rw [show k-1+1=k by omega] at hs
      refine ⟨13,by rw [hs]; decide,?_⟩
      rw [hs]
      norm_num [Narcissistic, Nat.digits_def']
    have dec : step n < n := by
      rw [next n hn]
      have := (bounds (n/10)).2.2.2.2
      have := Nat.pow_le_pow_left (by omega : n%10 ≤ 9) 3
      omega
    obtain ⟨hp,he,_⟩ := bounds n
    obtain ⟨t,ht⟩ := ih (step n) dec (hp hn) (by omega)
    exact ⟨t+1,by simpa only [Function.iterate_succ_apply] using ht⟩
