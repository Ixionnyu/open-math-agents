import OMAStatements.S_mse_2722327

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/694fff9c979c91f4c43591c9991f8e21d3575128/proofs/mse-2722327.lean

open OMA.S_mse_2722327 Filter Topology Finset

-- Pair consecutive indices. Opposite signs turn each monomial into a
-- difference of degree one less, without needing a shift formula for t.
private lemma moments (n : ℕ) : ∀ j < n, ∑ k ∈ range (2 ^ n), t k * (k : ℤ) ^ j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have pair (f : ℕ → ℤ) (m : ℕ) :
        ∑ k ∈ range (2*m), f k = ∑ k ∈ range m, (f (2*k) + f (2*k+1)) := by
      induction m with
      | zero => simp
      | succ m hm => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, hm, sum_range_succ, add_assoc]
    have rule (k : ℕ) : t k = (-1)^k * t (k/2) := by cases k <;> simp [t]
    rw [pow_succ', pair]
    have step (k : ℕ) :
        t (2*k) * ((2*k : ℕ) : ℤ)^j + t (2*k+1) * ((2*k+1 : ℕ) : ℤ)^j =
          -∑ i ∈ range j, (2:ℤ)^i * j.choose i * (t k * (k:ℤ)^i) := by
      rw [rule (2*k), rule (2*k+1), pow_succ, pow_mul,
        show (2*k+1)/2 = k by omega, show 2*k/2 = k by omega]
      push_cast
      rw [add_pow, sum_range_succ]
      simp only [one_pow, Nat.choose_self, Nat.cast_one, mul_one]
      rw [← sum_neg_distrib]
      simp only [mul_add, mul_sum, mul_pow]
      ring_nf
    simp_rw [step]
    rw [sum_neg_distrib, sum_comm]
    simp only [← mul_sum]
    exact neg_eq_zero.mpr (sum_eq_zero fun i hi => by rw [ih i (by have := mem_range.mp hi; omega), mul_zero])

theorem OMA.solution : type_of% @OMA.S_mse_2722327.main := by
  intro m hm
  apply tendsto_atTop_of_eventually_const (i₀ := m + 1)
  intro n hn
  have key := moments n m hn
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by positivity : 0 < 2 ^ n)] at key
  simp [zero_pow hm.ne'] at key
  simp only [Complex.cpow_natCast]
  exact_mod_cast key
