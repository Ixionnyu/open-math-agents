import OMAStatements.S_mo_476807

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/ddd383825e17c7d628ee6f950a8e0cc65f8355d3/proofs/mo-476807.lean

open OMA.S_mo_476807 Matrix
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476807.main) := by
  intro h
  let w : SpecialLinearGroup (Fin 3) ℂ := ⟨!![0,1,0;0,0,1;1,0,0], by simp [det_fin_three]⟩
  let I : Set (Fin (3-1)) := {0}
  have hw : w ∈ opp I * par Iᶜ := by
    rw [h ℂ 3 (by decide) I Iᶜ (Set.union_compl_self _)]
    trivial
  obtain ⟨a, ha, b, hb, hab⟩ := hw
  -- The product's first column is a scalar multiple of the first column of a.
  specialize hb 0 (by decide)
  have e (i : Fin 3) : a.1 i 0 * b.1 0 0 = w.1 i 0 := by
    simpa [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_three,
      hb 1 0 (by decide) (by decide), hb 2 0 (by decide) (by decide)] using
      congrArg (fun g : SpecialLinearGroup (Fin 3) ℂ => g.1 i 0) hab
  have bn := right_ne_zero_of_mul_eq_one (show a.1 2 0 * b.1 0 0 = 1 from e 2)
  have z (i : Fin 3) (hi : w.1 i 0 = 0) := (mul_eq_zero.mp ((e i).trans hi)).resolve_right bn
  -- Both outer columns of a would then be supported in the last row.
  specialize ha 1 (by decide)
  have hd : a.1.det = 1 := a.property
  rw [det_fin_three] at hd
  simp [z 0 rfl, z 1 rfl, ha 0 2 (by decide) (by decide),
    ha 1 2 (by decide) (by decide)] at hd
