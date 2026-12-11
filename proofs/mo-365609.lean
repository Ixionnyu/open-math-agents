import OMAStatements.S_mo_365609

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/ddd383825e17c7d628ee6f950a8e0cc65f8355d3/proofs/mo-365609.lean

open OMA.S_mo_365609

-- With equally spaced points the whole finite comparison can be done over ℚ.
private noncomputable def pts (i : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(i.val : ℝ) / 2]

private def w (i j : Fin 3) : ℚ := 1 - |(i.val : ℚ) / 2 - (j.val : ℚ) / 2|

private lemma dist_pts (i j : Fin 3) :
    dist (pts i) (pts j) = |(i.val : ℝ) / 2 - (j.val : ℝ) / 2| := by
  rw [EuclideanSpace.dist_eq]
  simp [pts, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365609.main) := by
  intro h
  have inj : Function.Injective pts := by
    intro i j e
    simpa [pts, Fin.ext_iff] using congrArg (fun x => x 0) e
  have bound (i j) : dist (pts i) (pts j) ≤ 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [dist_pts]
  have score_eq (p) : score pts p = ((tripleScore w p : ℚ) : ℝ) := by
    simp [score, tripleScore, dist_pts, w, apply_ite Rat.cast]
  have top (p) : score pts p ≤ score pts 1 := by
    rw [score_eq, score_eq, Rat.cast_le]
    revert p
    decide +kernel
  have bad := h 1 3 pts inj bound ⟨0, 2, by norm_num [dist_pts]⟩ 1 top 0 1 (by decide)
  have avg (i j) : meanBefore (score pts) i j = ((meanBefore (tripleScore w) i j : ℚ) : ℝ) := by
    simp [meanBefore, score_eq]
  rw [avg, avg, Rat.cast_le] at bad
  exact absurd bad (by decide +kernel)
