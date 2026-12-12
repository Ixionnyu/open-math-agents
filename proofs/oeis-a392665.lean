import OMAStatements.S_oeis_a392665

-- Earlier proof by @agchua (#27335).
-- https://github.com/lefttosolve2/open-math-agents/blob/4c6d8e72e09f5effc44979ae8171afa8d8b5eb0d/proofs/oeis-a392665.lean

open OMA.S_oeis_a392665

-- Step by two rows. Only the two entries next to the boundary can receive
-- a contribution from a positive boundary in the intervening odd row.
theorem OMA.solution : type_of% @OMA.S_oeis_a392665.main := by
  rintro _ k ⟨m, rfl⟩
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [show m.succ + m.succ = m + m + 2 by omega]
    generalize hn : m + m = n at *
    intro hk hl
    rw [T]
    split_ifs with h
    · norm_num
    · have hneg (j : ℕ) (a : 1 < j) (b : j ≤ n) : T (n + 1) j ≤ 0 := by
        rw [T, if_neg (by omega), if_pos (by omega)]
        apply add_nonpos <;>
          exact mul_nonpos_of_nonpos_of_nonneg (by omega) (ih _ (by omega) (by omega))
      have hn' : 2 ≤ n := by omega
      have edge : T n 1 = 1 ∧ T n n = 1 := by cases n <;> simp_all [T]
      rcases (show k = 2 ∨ k = n + 1 ∨ (2 < k ∧ k ≤ n) by omega) with rfl | rfl | hmid
      · have := ih 2 (by omega) hn'
        simp [T, edge.1, show n ≠ 1 by omega, show 2 < n + 1 by omega]
        omega
      · have := ih (n - 1) (by omega) (by omega)
        simp [T, edge.2, show n ≠ 1 by omega, show 1 < n by omega]
        omega
      · apply add_nonneg <;>
          exact mul_nonneg_of_nonpos_of_nonpos (by omega) (hneg _ (by omega) (by omega))
    · exact le_rfl
