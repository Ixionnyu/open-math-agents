import OMAStatements.S_oeis_a258369
import Mathlib

-- Earlier proof by @lettucrisp (#27845), which also credits an operator plan
-- by @tox5tox5. Statement by @frido22 (#19673).
-- https://github.com/lefttosolve2/open-math-agents/blob/b273f86e39841457267b841f48beae73b1eb0004/proofs/oeis-a258369.lean

open OMA.S_oeis_a258369 Finset

/-- Pascal's rule transfers one forward difference to the coefficients. -/
private lemma next_difference (f : ℕ → ℤ) (n : ℕ) :
    (∑ k ∈ range (n+2), (-1 : ℤ)^(n+1-k) * (n+1).choose k * f k) =
    ∑ k ∈ range (n+1), (-1 : ℤ)^(n-k) * n.choose k * (f (k+1)-f k) := by
  let w := fun k => (-1 : ℤ)^(n-k) * n.choose k * f k
  rw [sum_range_succ']
  have step k (hk : k ∈ range (n+1)) :
      (-1 : ℤ)^(n+1-(k+1)) * (n+1).choose (k+1) * f (k+1) =
      (-1 : ℤ)^(n-k) * n.choose k * (f (k+1)-f k) - (w (k+1) - w k) := by
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    dsimp only [w]
    by_cases h : k = n
    · subst k
      simp
    rw [show n-k = n-(k+1)+1 by simp at hk; omega, pow_succ]
    ring
  rw [sum_congr rfl step, sum_sub_distrib, sum_range_sub]
  simp [w, pow_succ]

theorem OMA.solution : type_of% @OMA.S_oeis_a258369.main := by
  let T (f : ℕ → ℤ) (n : ℕ) :=
    ∑ k ∈ range (n+1), (Nat.stirlingSecond n k : ℤ)*f k
  let L (f : ℕ → ℤ) (k : ℕ) := f k + k*f (k-1)
  let R (f : ℕ → ℤ) (k : ℕ) := f (k+1)
  -- Shifting both indices of the Stirling numbers acts by L on the weight.
  have shift (f : ℕ → ℤ) (n : ℕ) :
      T (L f) n = ∑ k ∈ range (n+1), (Nat.stirlingSecond (n+1) (k+1) : ℤ)*f k := by
    let h := fun k => (Nat.stirlingSecond n k : ℤ)*(k*f (k-1))
    have step := sum_range_succ' h (n+1)
    rw [sum_range_succ] at step
    have hz : h (n+1) = 0 := by simp [h, Nat.stirlingSecond_eq_zero_of_lt]
    rw [hz, show h 0 = 0 by simp [h], add_zero, add_zero] at step
    simp only [T, L, mul_add, sum_add_distrib]
    rw [step, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    simp only [h, Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ]
    push_cast
    ring
  have next (f : ℕ → ℤ) (n : ℕ) : T f (n+1) = T (L (R f)) n := by
    rw [shift]
    unfold T
    rw [sum_range_succ']
    simp [R]
  -- A difference on T(L f) advances the original weights from f to L(R f).
  have diff (f : ℕ → ℤ) (n : ℕ) :
      T (L f) (n+1) - T (L f) n = T (L (L (R f))) n := by
    rw [next]
    simp only [T, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rcases k with _ | _ | k <;> simp [L, R] <;> ring
  have inv (n : ℕ) (f : ℕ → ℤ) :
      T f n = ∑ j ∈ range (n+1), (-1 : ℤ)^(n-j) * n.choose j * T (L f) j := by
    induction n generalizing f with
    | zero => simp [T, L]
    | succ n ih =>
      rw [next, next_difference (T (L f)), ih]
      simp_rw [diff]
  let g := fun k : ℕ => (-1 : ℤ)^k * k.factorial * a027656 k
  have gg : L (L g) = fun k => ((k+1).factorial : ℤ) := by
    funext k
    rcases k with _ | _ | k
    · decide
    · decide
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩ <;>
      simp only [L, g, Nat.add_sub_cancel, Nat.factorial_succ, a027656] <;>
      split_ifs <;> try omega
    all_goals
      rw [show (2*t+1+1)/2 = t+1 by omega]
      simp only [pow_add, pow_mul]
      norm_num
      ring
  intro n
  have e := inv n (L g)
  rw [gg, shift] at e
  simpa only [a258369, g, a005649, T, mul_assoc, mul_comm, mul_left_comm] using e
