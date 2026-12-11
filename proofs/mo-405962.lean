import OMAStatements.S_mo_405962

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/fed25fef9d3f908a27d7e318c88682d610854df7/proofs/mo-405962.lean

open Finset OMA.S_mo_405962

-- Each cover is a triangle and a square. Beyond the final two cycles
-- only edges 03, 05 and 35 remain. As 0, 3 and 5 are independent on
-- the cover, each possible final deletion strands a degree-one vertex.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_405962.main := by
  intro h
  let σ (k : ℕ) : Equiv.Perm (Fin 7) := [
    c[0,1,4] * c[2,3,5,6], c[0,2,3] * c[1,4,5,6],
    c[0,1,6] * c[2,3,4,5], c[0,1,5] * c[2,3,4,6],
    c[0,1,3] * c[2,4,5,6], c[0,1,3] * c[2,4,6,5],
    c[0,3,6] * c[1,2,4,5], c[1,2,5] * c[0,3,4,6],
    c[3,4,6] * c[0,2,1,5], c[3,4,6] * c[0,1,2,5],
    c[0,1,2] * c[3,5,4,6], c[0,1,2] * c[3,4,5,6]].getD k 1
  let v (k : ℕ) : Fin 7 := [4,1,1,2,6,1,2,6,1,2,4].getD k 0
  let edge (k : ℕ) := s(v k, σ k (v k))
  let E (k : ℕ) := (range k).image edge
  let G (k : ℕ) : SimpleGraph (Fin 7) := (⊤ : SimpleGraph (Fin 7)).deleteEdges (E k)
  have covers : ∀ k ≤ 11, ∀ i, σ k i ≠ i ∧ σ k (σ k i) ≠ i ∧ s(i, σ k i) ∉ E k := by
    decide +kernel
  have terminal : ∀ i : Fin 7, ∃ u v : Fin 7, ∀ w : Fin 7,
      u ≠ w → s(u,w) ∉ E 11 → s(u,w) ≠ s(i, σ 11 i) → w = v := by
    decide +kernel
  have run : IsRun 11 G σ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext
      simp [G, E]
    · intro k hk i
      obtain ⟨a,b,c⟩ := covers k hk i
      exact ⟨a,b,by simp [G, SimpleGraph.deleteEdges_adj, a.symm, c]⟩
    · intro k _
      refine ⟨v k, ?_⟩
      ext
      simp only [G, E, range_add_one, image_insert, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, mem_coe, mem_insert, edge]
      tauto
    · rintro i ⟨τ, hτ⟩
      obtain ⟨u,v,hv⟩ := terminal i
      have unique (w) (hw : ((G 11).deleteEdges {s(i, σ 11 i)}).Adj u w) : w = v := by
        simp only [G, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, mem_coe,
          Set.mem_singleton_iff] at hw
        exact hv _ hw.1.1 hw.1.2 hw.2
      obtain ⟨_, hne, hb⟩ := hτ (τ.symm u)
      rw [Equiv.apply_symm_apply] at hne hb
      exact hne ((unique _ (hτ u).2.2).trans (unique _ hb.symm).symm)
  obtain ⟨k,hk,hcycle⟩ := h 7 11 G σ (by decide) run
  have split : ∀ j ≤ 11, ∃ x y, σ j x ≠ x ∧ (σ j ^ 3) x = x ∧ (σ j ^ 3) y ≠ y := by
    decide +kernel
  obtain ⟨x,y,hx,he,hy⟩ := split k hk
  have hp := hcycle.pow_eq_one_iff.mpr ⟨x,hx,he⟩
  exact hy (by rw [hp]; rfl)
