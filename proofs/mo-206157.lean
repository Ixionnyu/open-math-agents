import OMAStatements.S_mo_206157

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/6a74eeee20b71ca60c938426c75a903662d952b0/proofs/mo-206157.lean

-- Ordinary quotients have a factor three. At the fourth division only
-- residues 3 and 5 modulo eight remain, and the quotient factors.
theorem OMA.solution : type_of% @OMA.S_mo_206157.main := by
  intro p h a k l u q
  have := h.eq_one_or_self_of_dvd 2
  have := h.eq_one_or_self_of_dvd 3
  have := q.eq_one_or_self_of_dvd 3
  have := Nat.pow_le_pow_left a 2
  have : p^2%48=1 ∨ p^2%48=25 ∧ (p%8=3 ∨ p%8=5) := by
    have := Nat.mod_lt p (by decide : 0<48)
    rw [Nat.pow_mod]
    interval_cases r : p%48 <;> norm_num [r] <;> omega
  have : k=4 ∧ (p%8=3 ∨ p%8=5) := by interval_cases k <;> omega
  obtain ⟨x,y,hx,hy,e⟩ : ∃ x y, x≠1 ∧ y≠1 ∧ p^2=16*(x*y)+9 := by
    obtain ⟨t,rfl|rfl⟩ : ∃ t,p=8*t+3 ∨ p=8*t+5 := ⟨p/8,by omega⟩
    · exact ⟨t,4*t+3,by omega,by omega,by ring⟩
    · exact ⟨4*t+1,t+1,by omega,by omega,by ring⟩
  obtain ⟨rfl,_⟩ := this
  apply Nat.not_prime_mul hx hy
  convert q using 1
  omega
