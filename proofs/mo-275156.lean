import OMAStatements.S_mo_275156
import Mathlib

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-275156.lean

open scoped Matrix.Norms.Elementwise
open OMA.S_mo_275156
namespace Counter
private def X : M := !![0,0,0,0;0,0,1,0;0,-1,0,0;0,0,0,0]
private def Y : M := !![0,0,0,0;0,0,0,0;0,0,0,1;0,0,-1,0]
private def oneform (k : Fin 4) (Z : M) : Field := fun i _ => if i = k then Z else 0
private theorem good (k : Fin 4) (Z : M) (h : Z.transpose * η + η * Z = 0) :
    spin (oneform k Z) ∧ flat (oneform k Z) := by
  have hd (i : Fin 4) : fderiv ℝ (oneform k Z i) = 0 := fderiv_const _
  constructor
  · intro i
    refine ⟨contDiff_const, fun p => ?_⟩
    by_cases e : i = k <;> simp [oneform, e, h]
  · intro p i j
    simp [hd]
    by_cases a : i = k <;> by_cases b : j = k <;> simp [oneform, a, b]

end Counter

open Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275156.main) := by
  rintro ⟨S, hS, _⟩
  have rot : X.transpose * η + η * X = 0 ∧ Y.transpose * η + η * Y = 0 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [X, Y, η, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
  have hA := (hS _).2 (good 0 X rot.1)
  have hB := (hS _).2 (good 1 Y rot.2)
  have hO := (hS _).2 (good 0 0 (by simp))
  let C : Field := oneform 0 X + oneform 1 Y
  have hC : C ∈ S := by
    convert S.smul_vsub_vadd_mem (1 : ℝ) hA hO hB using 1
    ext i p
    simp [C, oneform]
  -- The constant coefficients would have to commute at every point.
  have hd (i : Fin 4) : fderiv ℝ (C i) = 0 := by
    change fderiv ℝ (Function.const E (C i 0)) = 0
    exact fderiv_const _
  have hf := ((hS _).1 hC).2 (0 : E) 0 1
  rw [hd, hd] at hf
  have hc := congrArg (fun m : M => m 1 3) hf
  norm_num [C, oneform, X, Y, Matrix.mul_apply, Fin.sum_univ_four] at hc
  exact one_ne_zero (show (1 : ℝ) = 0 from hc)
