import OMAStatements.S_mo_94704

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/fed25fef9d3f908a27d7e318c88682d610854df7/proofs/mo-94704.lean

open OMA.S_mo_94704

-- Following caa1982's decimal splitting argument, isolate one carry.
-- For n=P+d the shorter product has digits d followed by the block n+1.
private theorem digit (d n : ℕ) (hd : d < 10) : s (d + 10 * n) = d + s n := by
  by_cases h : d ≠ 0 ∨ n ≠ 0
  · simp [s, Nat.digits_add 10 (by decide) d n hd h]
  push Not at h
  simp [h.1, h.2]

private theorem blocks (j d n : ℕ) (hd : d < 10 ^ j) :
    s (d + 10 ^ j * n) = s d + s n := by
  induction j generalizing d with
  | zero => simp at hd; simp [hd, s]
  | succ j ih =>
    rw [pow_succ] at hd
    have e := Nat.mod_add_div d 10
    rw [show d + 10 ^ (j+1) * n = d % 10 + 10 * (d / 10 + 10 ^ j * n) by
      rw [pow_succ]; nlinarith, digit _ _ (by omega), ih _ (by omega)]
    conv_rhs => rw [← e, digit _ _ (by omega)]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_94704.main := by
  intro t ht
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  let P := 10 ^ (u+1)
  have hp : 10 ≤ P := le_self_pow₀ (by decide) (by omega)
  have hq : 10 ^ (u+2) = 10 * P := pow_succ' _ _
  have small (d : ℕ) (hd : d < 10) : s (P + d) = d + 1 := by
    rw [show P + d = d + 10 ^ (u+1) * 1 by dsimp [P]; ring,
      blocks _ _ _ (show d < P by omega)]
    exact congrArg₂ (· + ·) (by simpa [s] using digit d 0 hd) (by decide)
  have test (n : ℕ) (hn : n ≤ P + 9) :
      s (n * (P+1)) ≠ s (n * (10 ^ (u+2)+1)) ↔ n = P + 9 := by
    rw [show n * (10 ^ (u+2)+1) = n + 10 ^ (u+2) * n by ring,
      blocks _ _ _ (by omega)]
    by_cases h : n < P
    · rw [show n * (P+1) = n + 10 ^ (u+1) * n by dsimp [P]; ring, blocks _ _ _ h]
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : P ≤ n)
    rw [show (P+d) * (P+1) = d + 10 ^ (u+1) * (P+(d+1)) by dsimp [P]; ring,
      blocks _ _ _ (show d < P by omega), small d (by omega)]
    have sd : s d = d := by simpa [s] using digit d 0 (by omega)
    by_cases hd : d < 9
    · rw [small _ (by omega)]; omega
    have e : s (1 + 10 ^ u) = 2 := by
      cases u with
      | zero => decide
      | succ u =>
        rw [← mul_one (10 ^ (u+1)), blocks _ _ _ (by
          rw [pow_succ]
          have : 0 < 10 ^ u := by positivity
          omega)]
        decide
    rw [show P+(d+1) = 0 + 10 * (1 + 10 ^ u) by
      rw [mul_add, ← pow_succ' 10 u]; omega, digit _ _ (by decide), e]
    omega
  have least : IsLeast {n : ℕ | 1 ≤ n ∧ s (n * (P+1)) ≠ s (n * (10 ^ (u+2)+1))} (P+9) := by
    refine ⟨⟨by omega, (test _ le_rfl).mpr rfl⟩, ?_⟩
    rintro n ⟨_, h⟩
    by_contra! hlt
    exact hlt.ne ((test n hlt.le).mp h)
  refine ⟨least, ?_⟩
  intro M hM
  obtain ⟨n, hn, hm, he⟩ := hM (P+1) _ (by omega) (by omega) le_rfl
  exact (least.2 ⟨hn, he⟩).trans hm
