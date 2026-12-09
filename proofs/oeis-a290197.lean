import OMAStatements.S_oeis_a290197

/- Rule 721 from Robert Price's OEIS A290197 and David A. Corneth's conjecture.
Statement #16862, first proof #24379, previous version #67027.
The light-cone proof of the stationary pattern also applies to the sister sequence A290196.
Outside the light cone the automaton follows its constant background.
This leaves just one finite patch to identify the stationary configuration. -/

namespace Rule721

open OMA.S_oeis_a290197

private theorem outside (t : ℕ) (x y : ℤ) (h : t < x.natAbs + y.natAbs) :
    state t x y = decide (0 < t) := by
  induction t generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = false
    exact decide_eq_false (by omega)
  | succ t ih =>
    rw [state, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega),
      ih _ _ (by omega), ih _ _ (by omega)]
    cases t <;> simp only [Nat.zero_lt_succ, decide_true] <;> rfl

private def pattern (x y : ℤ) : Bool := if x = 0 ∧ y = 0 then false else true

private theorem fourth (x y : ℤ) : state 4 x y = pattern x y := by
  by_cases h : 4 < x.natAbs + y.natAbs
  · rw [outside _ _ _ h, pattern, if_neg (by omega)]
    rfl
  have hx : -4 ≤ x ∧ x ≤ 4 := by omega
  have hy : -4 ≤ y ∧ y ≤ 4 := by omega
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hy
  interval_cases x <;> interval_cases y <;> rfl

/-- At the origin, the four neighbors are on. Away from the origin, at most one neighbor is off. -/
private theorem stable (t : ℕ) (x y : ℤ) : state (t + 4) x y = pattern x y := by
  induction t generalizing x y with
  | zero => exact fourth x y
  | succ t ih =>
    change state ((t+4)+1) x y = _
    rw [state, ih, ih, ih, ih, ih]
    unfold pattern
    split_ifs <;> first | rfl | omega

end Rule721

open OMA.S_oeis_a290197 Rule721 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290197.main := by
  intro n hn
  have diag (k : ℕ) : state n (k : ℤ) (k : ℤ) = decide (k ≠ 0) := by
    rw [show n = (n - 4) + 4 by omega, stable]
    by_cases hk : k = 0 <;> simp [pattern, hk]
  rw [← show (10 : ℚ) - 1 = 9 by norm_num, ← geom_sum_eq (by norm_num), a,
    Finset.sum_range_succ']
  simp_rw [diag]
  simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, decide_true,
    if_true, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, add_zero]
  push_cast
  simpa only [Nat.sub_sub, Nat.add_comm 1] using
    Finset.sum_range_reflect (fun k => (10 : ℚ) ^ k) n
