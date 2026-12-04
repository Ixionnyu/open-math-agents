import OMAStatements.S_oeis_a360521

-- Reduction oeis-a360521.R1 of A360521: a(0) = 0; for n > 0, a(n) is the smallest positive number not occurring earlier such that neither the binary string a(n-1) + a(n) 
-- Credit: @Ixionnyu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a360521_R1

open OMA.S_oeis_a360521

/-- Every positive odd integer occurs in the sequence. -/
def H1 : Prop := ∀ m : ℕ, Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Every positive even integer occurs in the sequence. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Even m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

private lemma next_positive_fresh (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  let eligible : Set ℕ := {k | 0 < k ∧ k ∉ l ∧
    ¬ binStr (l.getLastD 0 + k) <:+: concatBin l ∧
    ¬ (binStr (l.getLastD 0 + k)).reverse <:+: concatBin l}
  let k := l.sum + 2 ^ (concatBin l).length + 1
  have hk : 0 < k := Nat.succ_pos _
  have fresh : k ∉ l := fun h =>
    (not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right l.sum _))) (List.le_sum_of_mem h)
  let x := l.getLastD 0 + k
  have kx : k ≤ x := Nat.le_add_left _ _
  have hx : 0 < x := hk.trans_le kx
  have lower : 2 ^ (concatBin l).length ≤ x :=
    (Nat.le_add_left _ l.sum).trans ((Nat.le_succ _).trans kx)
  have upper : x < 2 ^ (Nat.digits 2 x).length :=
    Nat.lt_base_pow_length_digits (by decide)
  have long : (concatBin l).length < (binStr x).length := by
    simp only [binStr, if_neg hx.ne', List.length_reverse]
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans lower)) upper
  have candidate : k ∈ eligible := ⟨hk, fresh, fun h => (not_le_of_gt long) h.length_le,
    fun h => (not_le_of_gt long) (by simpa only [List.length_reverse] using h.length_le)⟩
  have h := Nat.sInf_mem ⟨k, candidate⟩
  exact ⟨h.1, h.2.1⟩

private lemma a_succ (n : ℕ) : a (n + 1) = next (terms n) := by
  simp only [a, terms, List.getLastD_concat]

private lemma a_mem_terms {i n : ℕ} (h : i ≤ n) : a i ∈ terms n := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [a, terms]
  | succ n ih =>
    by_cases hi : i ≤ n
    · exact List.mem_append_left _ (ih hi)
    · have : i = n + 1 := by omega
      subst i
      simp [a_succ, terms]

private lemma a_ne_of_lt {i j : ℕ} (h : i < j) : a i ≠ a j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  intro he
  apply (next_positive_fresh (terms n)).2
  rw [← a_succ, ← he]
  exact a_mem_terms (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360521.main := by
  intro coverOdd coverEven
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hpos : 1 ≤ n := hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [a_succ]
    exact (next_positive_fresh (terms i)).1
  · intro i _ j _ he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact a_ne_of_lt h he
    · exact a_ne_of_lt h he.symm
  · intro m hm
    rcases Nat.even_or_odd m with even | odd
    · exact coverEven m hm even
    · exact coverOdd m odd

end OMA.R_oeis_a360521_R1
