import OMAStatements.S_oeis_a328959

-- Earlier proof by @cclyles (#16932).
-- https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a328959.lean

open ArithmeticFunction OMA.S_oeis_a328959

-- Appending a new prime power p^k costs k*(r+1) + s - 1 on the
-- right and adds k*d divisors. The old inequality gives d ≥ r+s.
private theorem step (r s d k : ℤ) (hr : 1 ≤ r) (hs : r ≤ s) (hk : 1 ≤ k)
    (ih : 0 ≤ d - 2 - (s - 1) * r) :
    0 ≤ (k + 1) * d - 2 - (k + s - 1) * (1 + r) := by
  have hd : r + s ≤ d := by
    by_cases h : s = 1
    · subst s; omega
    have : 2 ≤ s := by omega
    nlinarith
  nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a328959.main := by
  refine ⟨by simp [a], ?_⟩
  intro n
  induction n using Nat.recOnPrimePow with
  | zero | one => omega
  | prime_pow_mul n p k hp h hk ih =>
    have hc := (hp.coprime_iff_not_dvd.mpr h).pow_left k
    have hn : n ≠ 0 := by rintro rfl; simp at h
    intro _
    rw [a, cardDistinctFactors_mul hc, cardFactors_mul (pow_ne_zero _ hp.ne_zero) hn,
        hc.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range,
        cardFactors_apply_prime_pow hp, cardDistinctFactors_apply_prime_pow hp hk.ne']
    push_cast
    by_cases h1 : n = 1
    · simp [h1]; ring_nf; omega
    have hr := cardDistinctFactors_pos.mpr (show 1 < n by omega)
    have hs : cardDistinctFactors n ≤ cardFactors n := n.primeFactorsList.dedup_sublist.length_le
    exact step _ _ _ _ (by omega) (by omega) (by omega) (ih (by omega))
