import OMAStatements.S_mse_1737737

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/1f8c294eb8ce89a1ed00aa916a383fe6b47cfc4a/proofs/mse-1737737.lean

open OMA.S_mse_1737737 Finset

theorem OMA.solution : type_of% @OMA.S_mse_1737737.main := by
  intro K _ _ P _ b hb n hn
  -- Subtract j from the entire right endpoint, so shifting the two
  -- endpoints inward preserves the summand without any side conditions.
  have paired (a m : ℕ) : (pairs a m).length = (m+1)/2 ∧
      eval b (pairs a m) = ∑ j ∈ range m, (weight (a+m-1-j) : K) *
        (b (a+j) * b (a+m-1-j)) := by
    induction m using Nat.twoStepInduction generalizing a with
    | zero => simp [pairs, eval]
    | one => simp [pairs, eval]
    | more k ih _ =>
      obtain ⟨len, h⟩ := ih (a+1)
      constructor
      · simp only [pairs, List.length_cons, len]
        omega
      · change ((weight a + weight (a+k+1) : ℕ) : K) * (b a * b (a+k+1)) +
            eval b (pairs (a+1) k) = _
        rw [h, sum_range_succ (n := k+1), sum_range_succ' (n := k)]
        simp [Nat.add_assoc, Nat.sub_sub]
        ring
  obtain ⟨len, h⟩ := paired 1 (n+1)
  rw [sum_range_succ] at h
  simp [weight, Nat.add_comm 1] at h
  refine ⟨?_, by omega, by omega⟩
  rw [hb n hn, h]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  simp [show n+1-j = n-j+1 by omega]
