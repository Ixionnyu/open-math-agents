import OMAStatements.S_mo_390293
import Mathlib

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-390293.lean

namespace OMA.P390293
open OMA.S_mo_390293 Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def L (e c : ℝ) : Mat := !![e, 0; c, 1]
noncomputable def D : Mat := !![0, 0; 2, 0]
noncomputable def S : Mat := !![0, 2; 2, 0]

theorem valid (e c : ℝ) (he : 0 < e) (h : e ≤ 1) (hc : c ^ 2 = 1) :
    (L e c * (L e c).transpose).PosDef ∧
    (∀ i j, (L e c * (L e c).transpose) i j ≤ 2) ∧
    IsCholFactor (L e c) (L e c * (L e c).transpose) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · have hinj : Function.Injective (L e c).vecMul :=
      vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (by simp [L, Matrix.det_fin_two_of, he.ne'])))
    simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.mul_conjTranspose_self (L e c) hinj
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (e - c)]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  · intro i
    fin_cases i <;> simp [L, he]

theorem specNorm_pos (X : Mat) (hX : X ≠ 0) : 0 < specNorm X := by
  exact norm_pos_iff.mpr (fun h => hX ((EmbeddingLike.map_eq_zero_iff).mp h))

end OMA.P390293

-- The two signs give a constant difference D in the factors,
-- while their Gram matrices differ by e • S, which tends to zero.
open OMA.P390293 OMA.S_mo_390293 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390293.main) := by
  intro h
  obtain ⟨ω, -, -, hω, hineq⟩ := h 2 2 (by norm_num)
  have hD := specNorm_pos D (by intro h; simpa [D] using congrFun (congrFun h 1) 0)
  have hS := specNorm_pos S (by intro h; simpa [S] using congrFun (congrFun h 0) 1)
  have ht : Tendsto (fun e : ℝ => e * specNorm S) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.continuousWithinAt
        (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto.mul_const (specNorm S))
    · filter_upwards [self_mem_nhdsWithin] with e he using mul_pos he hS
  apply hD.not_ge
  apply ge_of_tendsto (hω.comp ht)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with e (he : 0 < e) (he' : e < 1)
  obtain ⟨hp, bp, cp⟩ := valid e 1 he he'.le (by norm_num)
  obtain ⟨hm, bm, cm⟩ := valid e (-1) he he'.le (by norm_num)
  have dL : L e 1 - L e (-1) = D := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [L, D]
  have dA : L e 1 * (L e 1).transpose - L e (-1) * (L e (-1)).transpose = e • S := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, S, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  simpa [dL, dA, specNorm, norm_smul, abs_of_pos he] using hineq _ _ _ _ hp hm bp bm cp cm
