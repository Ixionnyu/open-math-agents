import OMAStatements.S_mo_160400

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/fed25fef9d3f908a27d7e318c88682d610854df7/proofs/mo-160400.lean

open Finset

-- On K₄ take multiplicities 1,3,2,2,2,2. Each copy then contributes five
-- pairs of parallel edges. Every edge of the target can hold only one pair.
theorem OMA.solution : type_of% @OMA.S_mo_160400.main := by
  classical
  intro h
  let m (e : Sym2 (Fin 4)) : ℕ :=
    if e.IsDiag then 0 else if e = s(0,1) then 1 else if e = s(0,2) then 3 else 2
  obtain ⟨N,H,C,φ,hC,_,map,total⟩ := h 4 m 3 (by decide) (by decide)
    ⟨s(0,2), by decide⟩ ⟨s(0,1), by decide⟩
  let E := H.edgeSet.toFinset
  let F (d : ℕ) (f : Sym2 (Fin N)) := ∑ c, ∑ e with Sym2.map (φ c) e = f, m e / d
  have count (d : ℕ) : ∑ f ∈ E, F d f = C * ∑ e, m e / d := by
    unfold F
    rw [sum_comm]
    suffices ∀ c, (∑ f ∈ E, ∑ e with Sym2.map (φ c) e = f, m e / d) = ∑ e, m e / d by
      simp [this]
    intro c
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_subset (filter_subset _ _) ?_
    intro e he hn
    have hz : m e = 0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨he, by simpa [E] using map c e hne⟩)
    simp [hz]
  have bound : 3 * ∑ f ∈ E, F 2 f ≤ ∑ f ∈ E, F 1 f := by
    rw [mul_sum]
    refine sum_le_sum fun f hf => ?_
    have ht : F 1 f = 3 := by simpa [F] using total f (by simpa [E] using hf)
    have : 2 * F 2 f ≤ F 1 f := by
      simp only [F, mul_sum]
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by omega
    omega
  rw [count, count, show (∑ e, m e / 2) = 5 by decide, show (∑ e, m e / 1) = 12 by decide] at bound
  omega
