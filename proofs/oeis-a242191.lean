import OMAStatements.S_oeis_a242191

-- Earlier proof by @carl2sheriff (#8852).
-- Later contributions by @takanashi898 (#31663) and @dreadloop (#243762).
-- https://github.com/lefttosolve2/open-math-agents/blob/373cefbd096bed6a57b41927d351ad4e442086fd/proofs/oeis-a242191.lean
-- Original PR https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8852

open OMA.S_oeis_a242191 Finset

-- Count the missing levels above each roll's maximum. Switching the
-- sums gives k^n for each level k, with no truncated subtraction.
theorem OMA.solution : type_of% @OMA.S_oeis_a242191.main := by
  intro n hn
  have count (k : ℕ) (hk : k ∈ range 6) :
      k ^ n = ∑ f : Fin n → Fin 6, if highest f ≤ k then 1 else 0 := by
    have low (f : Fin n → Fin 6) : highest f ≤ k ↔ ∀ i, (f i : ℕ) < k := by
      simp [highest, Finset.sup_le_iff]
    simp_rw [low]
    rw [← card_filter, ← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin n => Fin 6)
        (p := fun _ b => (b : ℕ) < k)), Fintype.card_pi]
    have hc : Fintype.card {b : Fin 6 // (b : ℕ) < k} = k := by
      have := mem_range.mp hk
      interval_cases k <;> decide
    simp [hc]
  have total : a n + ∑ k ∈ range 6, k ^ n = 6 ^ (n + 1) := by
    rw [a, sum_congr rfl count, sum_comm (s := range 6), ← sum_add_distrib]
    have all (f : Fin n → Fin 6) :
        highest f + (∑ k ∈ range 6, if highest f ≤ k then 1 else 0) = 6 := by
      have h : highest f ≤ 6 := Finset.sup_le fun i _ => (f i).isLt
      generalize highest f = m at *
      interval_cases m <;> decide
    simp_rw [all]
    simp [pow_succ]
  simp [sum_range_succ, zero_pow (show n ≠ 0 by omega)] at total
  have h := congrArg (Nat.cast : ℕ → ℤ) total
  push_cast at h
  linarith
