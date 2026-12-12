import OMAStatements.S_oeis_a363152
-- Earlier proof by @cclyles (#25387).
-- https://github.com/lefttosolve2/open-math-agents/blob/03b7b8edbf2a7be48432cf9d90d8a0984c36654a/proofs/oeis-a363152.lean
-- Denominator argument adapted from @eliayousf's proof of A363151 (#24955).
-- https://github.com/lefttosolve2/open-math-agents/blob/03b7b8edbf2a7be48432cf9d90d8a0984c36654a/proofs/oeis-a363151.lean

open Finset

-- A common squarefree denominator for the whole initial segment, including B₁.
private theorem bound {j n : ℕ} (hj : j ≤ n) :
    (bernoulli' j).den ∣ primorial (n+2) := by
  obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' j
  · obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega), eq_sub_of_add_eq hz.symm]
    apply (Rat.sub_den_dvd_lcm _ _).trans
    rw [Rat.den_intCast, Nat.lcm_one_left]
    apply (Rat.den_sum_dvd_lcm_den _ _).trans
    apply Finset.lcm_dvd
    intro q hq
    obtain ⟨hq,hp,_⟩ := mem_filter.mp hq
    rw [one_div, Rat.inv_natCast_den_of_pos hp.pos]
    exact hp.dvd_primorial_iff.mpr (by rw [mem_range] at hq; omega)
  · by_cases hk : k = 0
    · subst k
      rw [show 2*0+1=1 by rfl,bernoulli'_one]
      change (1/((2:ℕ):ℚ)).den ∣ primorial (n+2)
      rw [one_div,Rat.inv_natCast_den_of_pos (by decide : 0 < (2:ℕ))]
      exact Nat.prime_two.dvd_primorial_iff.mpr (by omega)
    simp [bernoulli'_eq_zero_of_odd (show Odd (2*k+1) from ⟨k,rfl⟩) (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a363152.main := by
  intro n p hp h
  have H : p^3 ∣ primorial (2*n+2)^2 := by
    refine h.trans ((Rat.den_sum_dvd_lcm_den (range (2*n+1))
      (fun j => bernoulli' j * bernoulli' (2*n-j))).trans ?_)
    rw [sq]
    apply Finset.lcm_dvd
    intro j hj
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul
      (bound (Nat.lt_succ_iff.mp (mem_range.mp hj))) (bound (Nat.sub_le _ _)))
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 (primorial_ne_zero _)),
      Nat.factorization_pow] at H
  have := (Nat.squarefree_iff_factorization_le_one (primorial_ne_zero _)).mp
    (squarefree_primorial (2*n+2)) p
  simp at H
  omega
