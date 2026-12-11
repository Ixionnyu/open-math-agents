import OMAStatements.S_mo_335895

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/fed25fef9d3f908a27d7e318c88682d610854df7/proofs/mo-335895.lean

-- Pull a coloring of ivillar's matrix back to its four blocks. Every
-- assignment of three colors to those blocks collides in a row.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335895.main) := by
  intro h
  let c (x : Fin 3 × Fin 3) : Fin 4 := ![![2,0,1], ![0,2,3], ![1,3,3]] x.1 x.2
  obtain ⟨f, _, same, row⟩ := h 3 (Setoid.ker c)
    (by decide : ∀ i j, c (i,j) = c (j,i))
  let r : Fin 4 → Fin 3 × Fin 3 := ![(0,1),(0,2),(0,0),(1,2)]
  have e (x) : f x = f (r (c x)) :=
    same _ _ ((by decide : ∀ z, c z = c (r (c z))) x)
  have clash : ∀ g : Fin 4 → Fin 3, ∃ i j k,
      c (i,j) ≠ c (i,k) ∧ g (c (i,j)) = g (c (i,k)) := by decide +kernel
  obtain ⟨i,j,k,d,t⟩ := clash (f ∘ r)
  exact d (row _ _ (Or.inl rfl) ((e _).trans (t.trans (e _).symm)))
