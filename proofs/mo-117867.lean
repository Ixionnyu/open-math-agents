import OMAStatements.S_mo_117867

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/mo-117867.lean

open OMA.S_mo_117867

theorem OMA.solution : type_of% @OMA.S_mo_117867.main := by
  intro m
  -- Only one input needs a reflection. The negative identity works in every basis.
  let family (n : ℕ) (T : M) (i : Fin (m+2)) := if i.val = n then T else -1
  let d : Fin 2 → ℝ := ![-1, 1]
  have lift (n : ℕ) (T U : M) (ho : T.transpose * T = 1)
      (hv : T.mulVec (input n) = -(input n)) (hu : U.det ≠ 0)
      (hd : T * U = U * Matrix.diagonal d) : fits (family n T) := by
    refine ⟨?_, U, hu, ?_⟩
    · intro i
      by_cases h : i.val = n
      · simp [family, h, ho, hv]
      · simp [family, h]
        ext j; fin_cases j <;> rfl
    · intro i
      by_cases h : i.val = n
      · exact ⟨d, by simpa [family, h] using hd⟩
      · refine ⟨fun _ => -1, ?_⟩
        rw [← Matrix.diagonal_neg (fun _ : Fin 2 => (1 : ℝ)), Matrix.diagonal_one]
        simp [family, h]
  let A : M := Matrix.diagonal d
  let B : M := !![0,-1;-1,0]
  let H : M := !![1,1;1,-1]
  have hne : A * B ≠ B * A := by
    intro he
    have := congrArg (fun T : M => T 0 1) he
    norm_num [A,B,d,Matrix.mul_apply,Matrix.diagonal,Fin.sum_univ_two] at this
  refine ⟨family 0 A, family 1 B, lift 0 A 1 ?_ ?_ (by simp) (by simp [A]),
    lift 1 B H ?_ ?_ (by norm_num [H, Matrix.det_fin_two_of]) ?_, by simpa [family, Fin.val_one] using hne⟩
  all_goals
    first | ext i j; fin_cases i <;> fin_cases j | ext i; fin_cases i
    all_goals norm_num [A,B,H,d,input,Matrix.mul_apply,Matrix.diagonal,Matrix.mulVec,
      dotProduct,Fin.sum_univ_two]
