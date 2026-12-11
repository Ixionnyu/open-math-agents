import OMAStatements.S_mo_477283
import Mathlib

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/ddd383825e17c7d628ee6f950a8e0cc65f8355d3/proofs/mo-477283.lean

open OMA.S_mo_477283 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477283.main) := by
  intro h
  -- In the plane the tangents at antipodal points are parallel.
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hne : e ≠ -e := by
    intro heq
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) heq
    norm_num [e] at this
  obtain ⟨s, hs⟩ := h 2 le_rfl ![e, -e] (by intro i; fin_cases i <;> simp [he])
    (affineIndependent_of_ne ℝ hne)
  have tangent (i : Fin 2) : tangentHyperplane (![e, -e] i) ∈ Set.range (facetHyperplane s) := by
    rw [hs]
    exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := tangent 0
  obtain ⟨j, hj⟩ := tangent 1
  -- Any two sides of a triangle contain a common vertex.
  obtain ⟨k, hki, hkj⟩ :=
    (show ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j by decide) i j
  have mem (l : Fin 3) (hl : k ≠ l) : s.points k ∈ facetHyperplane s l :=
    subset_affineSpan ℝ _ ⟨k, hl, rfl⟩
  have h₁ := mem i hki
  have h₂ := mem j hkj
  rw [hi] at h₁
  rw [hj] at h₂
  simp [tangentHyperplane, inner_sub_left, inner_add_left, he] at h₁ h₂
  linarith
