import OMAStatements.S_oeis_a118006

-- Source for the symbol invariant: https://github.com/lefttosolve2/open-math-agents/blob/cf99bea2301236d80efa2033e2e8246cffbb5274/proofs/oeis-a118006.lean

open OMA.S_oeis_a118006

private theorem symbol_triple (m j : ℕ) (hj : j < 3 := by decide) :
    symbol (3 * m + j) = image (symbol m) ⟨j, hj⟩ := by
  by_cases h : 3 * m + j = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := by omega
    simp [symbol, image]
  obtain ⟨k, hk⟩ : ∃ k, 3 * m + j = k + 1 := ⟨3 * m + j - 1, by omega⟩
  rw [hk, symbol]
  simp only [show (k + 1) / 3 = m by omega, show (k + 1) % 3 = j by omega]

/-- The parity of a symbol and the relation between successive symbols. -/
private def pairInvariant (n : ℕ) (x y : Fin 4) : Prop :=
  ((x = 1 ∨ x = 3) ↔ n % 2 = 1) ∧
  ((if y = 1 then 1 else 0) + (if x = 2 then 1 else 0) : ℕ) = (n + 1) % 2

private theorem invariant (n : ℕ) : pairInvariant n (symbol n) (symbol (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [pairInvariant, symbol, image]
    obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < 3 ∧ n = 3 * m + j :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by decide), by omega⟩
    have hp := ih m (by omega)
    interval_cases j
    all_goals
      first
      | rw [symbol_triple m 0, show 3 * m + 0 + 1 = 3 * m + 1 by omega, symbol_triple m 1]
      | rw [symbol_triple m 1, show 3 * m + 1 + 1 = 3 * m + 2 by omega, symbol_triple m 2]
      | rw [symbol_triple m 2, show 3 * m + 2 + 1 = 3 * (m + 1) + 0 by omega,
          symbol_triple (m + 1) 0]
    all_goals
      generalize symbol m = x at hp ⊢
      generalize symbol (m + 1) = y at hp ⊢
      fin_cases x <;> fin_cases y <;> simp [pairInvariant, image] at hp ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a118006.main := by
  intro n
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [leftCoefficient, previous, composed, periodic, coefficient, symbol, image, bit]
  obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < 3 ∧ n = 3 * m + j + 2 :=
    ⟨(n - 2) / 3, (n - 2) % 3, Nat.mod_lt _ (by decide), by omega⟩
  have hp := invariant m
  simp only [leftCoefficient, previous, composed, periodic, coefficient,
    show 1 ≤ 3 * m + j + 2 by omega, show 2 ≤ 3 * m + j + 2 by omega,
    if_neg (show 3 * m + j + 2 ≠ 0 by omega), true_and, if_true,
    show 3 * m + j + 2 - 1 = 3 * m + j + 1 by omega, Nat.add_sub_cancel,
    show (3 * m + j) / 3 = m by omega, show (3 * m + j) % 3 = j by omega]
  interval_cases j
  all_goals
    first
    | rw [symbol_triple m 2, symbol_triple m 1, symbol_triple m 0]
    | rw [show 3 * m + 1 + 2 = 3 * (m + 1) + 0 by omega,
        symbol_triple (m + 1) 0, symbol_triple m 2, symbol_triple m 1]
    | rw [show 3 * m + 2 + 2 = 3 * (m + 1) + 1 by omega,
        show 3 * m + 2 + 1 = 3 * (m + 1) + 0 by omega,
        symbol_triple (m + 1) 1, symbol_triple (m + 1) 0, symbol_triple m 2]
  all_goals
    generalize symbol m = x at hp ⊢
    generalize symbol (m + 1) = y at hp ⊢
    fin_cases x <;> fin_cases y <;> simp [pairInvariant, image, bit] at hp ⊢ <;> omega
