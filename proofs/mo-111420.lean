import OMAStatements.S_mo_111420

open OMA.S_mo_111420

theorem OMA.solution : type_of% @OMA.S_mo_111420.main := by
  let E : Fin 1 → Fin 2 × Fin 2 := fun _ => (0, 1)
  have joined : (SimpleGraph.fromRel fun a b => ∃ e, E e = (a, b)).Adj 0 1 := by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨by decide, Or.inl ⟨0, rfl⟩⟩
  have balanced (σ : Equiv.Perm (Fin 1)) : Balanced E σ := by
    have positive (e : Fin 1) : Positive E σ e := by
      have first : σ.symm e = 0 := Subsingleton.elim _ _
      simp [Positive, deg, E, first]
    intro L x f _ _
    simp [positive]
  refine ⟨2, 1, E, ⟨fun a b => ?_⟩, ?_, fun σ τ =>
    ⟨fun _ => balanced τ, fun _ => balanced σ⟩⟩
  · fin_cases a <;> fin_cases b <;>
      first | exact .refl _ | exact joined.reachable | exact joined.symm.reachable
  · rintro ⟨_, φ, _, _⟩
    have := Fintype.card_congr φ
    simp at this
