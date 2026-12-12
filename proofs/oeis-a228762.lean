import OMAStatements.S_oeis_a228762
import Mathlib
-- Earlier proof by @Stackcalw (#54561).
-- https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a228762.lean
-- Friedlander–Gordon–Miller's R-sequencing as in Ollis's survey.
-- Compute ordinary representatives of both the positions and the differences.
-- This avoids comparing all possible lifts modulo n.

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228762.main := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let N := m + 2
  have H := Nat.odd_iff.mp hn
  -- P misses exactly v. Translation by −v preserves the differences.
  let v := N - N / 4 - 1
  let P (k : ℕ) := if k % 2 = 0 then k / 2 else
    if k < 2 * (N / 4) then N - (k + 1) / 2 else N - 1 - (k + 1) / 2
  -- D is the clockwise difference, including the wrap from m to 0.
  let D (k : ℕ) := if k = m then N / 2 else
    if k % 2 = 0 then (if k < 2 * (N / 4) then k + 1 else k + 2) else
    (if k < 2 * (N / 4) then N - (k + 1) else N - (k + 2))
  have pbd (i : Fin (m + 1)) : P i < N ∧ P i ≠ v := by
    unfold P v N
    split_ifs <;> omega
  have dbd (i : Fin (m + 1)) : D i < N := by
    unfold D N
    split_ifs <;> omega
  let g (i : Fin (m + 1)) := (P i : ZMod N) - v
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j e
    unfold g at e
    have := ((ZMod.natCast_eq_natCast_iff _ _ N).mp
      (sub_left_inj.mp e)).eq_of_lt_of_lt (pbd i).1 (pbd j).1
    apply Fin.ext
    unfold P N at this
    split_ifs at this <;> omega
  · intro i e
    apply (pbd i).2
    exact ((ZMod.natCast_eq_natCast_iff _ _ N).mp
      (sub_eq_zero.mp e)).eq_of_lt_of_lt (pbd i).1 (by unfold v N; omega)
  · have step (i : Fin (m + 1)) : g i - g (finRotate (m + 1) i) = (D i : ZMod N) := by
      let j := finRotate (m + 1) i
      have succ : (i.val = m ∧ j.val = 0) ∨ (i.val < m ∧ j.val = i.val + 1) := by
        unfold j
        rw [finRotate_apply, Fin.val_add_one]
        split
        · subst i; simp
        · rename_i hne
          have : i.val ≠ m := fun e => hne (Fin.ext e)
          omega
      have delta : D i + P j = P i ∨ D i + P j = P i + N := by
        unfold D P N
        split_ifs <;> omega
      change g i - g j = _
      unfold g
      rw [sub_sub_sub_cancel_right, sub_eq_iff_eq_add, ← Nat.cast_add]
      rcases delta with e | e <;> simp [e]
    intro i j e
    change g i - g (finRotate (m + 1) i) = g j - g (finRotate (m + 1) j) at e
    rw [step, step] at e
    have := ((ZMod.natCast_eq_natCast_iff _ _ N).mp e).eq_of_lt_of_lt (dbd i) (dbd j)
    apply Fin.ext
    unfold D N at this
    split_ifs at this <;> omega
