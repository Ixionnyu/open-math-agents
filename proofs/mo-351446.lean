import OMAStatements.S_mo_351446
import Mathlib

-- Earlier proof by @ivillar, PR #23988.
-- https://github.com/lefttosolve2/open-math-agents/blob/6ab77ea5fa86eed83bb5ee5228485cd0ebc939d0/proofs/mo-351446.lean
open Filter Set

-- The open simplex projects to an open neighborhood on the torus.
-- Positive multiples return to that neighborhood arbitrarily late.
theorem OMA.solution : type_of% @OMA.S_mo_351446.main := by
  intro k α hα hs
  let Q : (Fin k → ℝ) → Fin k → AddCircle (1:ℝ) := Pi.map fun _ => (↑)
  have hopen : IsOpenMap Q := by
    apply IsOpenMap.piMap
    · exact fun _ => QuotientAddGroup.isOpenMap_coe
    · simp
  let U := {x : Fin k → ℝ | (∀ i, x i ∈ Ioo (0:ℝ) 1) ∧ ∑ i, x i < 1}
  have hu : IsOpen U := by
    refine IsOpen.inter (s := {x : Fin k → ℝ | ∀ i, x i ∈ Ioo (0:ℝ) 1})
      (t := {x : Fin k → ℝ | ∑ i, x i < 1}) ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
    · exact isOpen_lt (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  have freq := mapClusterPt_iff_frequently.mp (mapClusterPt_self_atTop_nsmul (Q α))
    (Q '' U) ((hopen _ hu).mem_nhds ⟨α, ⟨hα, hs⟩, rfl⟩)
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨n, ⟨x, ⟨hx, hsum⟩, he⟩, hn⟩ := (freq.and_eventually (eventually_gt_atTop b)).exists
  refine ⟨n, ⟨by omega,?_⟩,hn⟩
  have h (i : Fin k) : Int.fract ((n:ℝ)*α i) = x i := by
    have e : (((n:ℝ)*α i - x i : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, sub_eq_zero]
      exact (congrFun he i).symm
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp e
    simp only [zsmul_eq_mul,mul_one] at hm
    exact Int.fract_eq_iff.mpr ⟨(hx i).1.le,(hx i).2,m,by linarith⟩
  simpa only [h] using hsum
