import OMAStatements.S_mo_265143

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/adc5ed1b81de56322eacf1b404a198b5991a90e6/proofs/mo-265143.lean

-- Three unit vectors give two overlap coordinates while the bound is one.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265143.main) := by
  intro h
  let e (i j : Fin 3) := decide (j = i)
  have := h 3 2 (Finset.univ.image e) (by decide) (by decide) (e 0) (by decide) (by decide)
  change ((2 : ℕ) : ℝ) ≤ ((2 : ℕ) - ((1 : ℕ) : ℝ) + (1 : ℕ)) / 2 at this
  norm_num at this
