import OMAStatements.S_mo_339499

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/fed25fef9d3f908a27d7e318c88682d610854df7/proofs/mo-339499.lean

open Matrix

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private def upper : Subalgebra ℚ Mat where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    change (a * b) 1 0 = 0
    simp [mul_apply, Fin.sum_univ_two, show a 1 0 = 0 from ha, show b 1 0 = 0 from hb]
  add_mem' := by
    intro a b ha hb
    change (a + b) 1 0 = 0
    simp [show a 1 0 = 0 from ha, show b 1 0 = 0 from hb]
  algebraMap_mem' := by
    intro r
    change (algebraMap ℚ Mat r) 1 0 = 0
    simp [Mat, algebraMap_matrix_apply]

theorem OMA.solution : type_of% @OMA.S_mo_339499.main := by
  intro H
  have hs : Function.Surjective upper.val := by
    apply H ℚ upper Mat
    intro C _ g h agree
    have key (U : Mat) (hU : U 1 0 = 0) : g U = h U :=
      RingHom.congr_fun agree ⟨U, hU⟩
    refine RingHom.ext fun M => ?_
    -- Matrices with zero first column still have zero first column after left multiplication.
    have col (U : Mat) (h₀ : U 0 0 = 0) (h₁ : U 1 0 = 0) : g M * h U = h M * h U := by
      rw [← key U h₁, ← map_mul, key (M * U) (by simp [mul_apply, Fin.sum_univ_two, h₀, h₁]),
        map_mul, key U h₁]
    -- E₁₂ and E₂₂ generate the whole ring as a right ideal.
    have one : (!![0,1;0,0] * !![0,0;1,0] + !![0,0;0,1] : Mat) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have eq : g M * h 1 = h M * h 1 := by
      rw [← one, map_add, map_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
        col !![0,1;0,0] rfl rfl, col !![0,0;0,1] rfl rfl]
    simpa using eq
  obtain ⟨U, hU⟩ := hs !![0,0;1,0]
  have z : upper.val U 1 0 = 0 := U.property
  simp [hU] at z
