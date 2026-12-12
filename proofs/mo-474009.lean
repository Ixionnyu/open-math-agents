import OMAStatements.S_mo_474009

-- Earlier proof by @cclyles, PR #25547.
-- https://github.com/lefttosolve2/open-math-agents/blob/db58017638aed85dbb8fb400aa88fb85b8a3220d/proofs/mo-474009.lean
-- Compare the two digit representatives 0 and p^(n-1) directly.
theorem OMA.solution : type_of% @OMA.S_mo_474009.main := by
  rintro p n hp _ hn ⟨f,h⟩
  have a := h 0 (pow_pos hp.pos _)
  have b := h _ (Nat.pow_lt_pow_right hp.one_lt (show n-1 < n by omega))
  simp [Nat.div_self (pow_pos hp.pos _)] at a b
  have d := Polynomial.sub_dvd_eval_sub ((p:ℤ)^(n-1)) 0 f
  rw [sub_zero] at d
  have e := (Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (by omega)).trans d))
  have := Int.modEq_iff_dvd.mp (a.symm.trans (e.trans b))
  simp at this
  exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast this))
