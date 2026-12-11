import OMAStatements.S_mo_44013

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/b15457ec332122467bb10ad6a92cb8a962d81f96/proofs/mo-44013.lean

open OMA.S_mo_44013

-- All subsets of three points, except the mask 6. Its closure is the top.
-- Two disjoint pairs yield the three atoms among their intersections.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44013.main) := by
  intro h
  have pair {T : Type} [Lattice T] [OrderBot T] (x y : T) (hne : x ≠ y) (hd : x ⊓ y = ⊥) :
      MutuallyDisjoint ({x,y} : Set T) := by
    rintro z (rfl | rfl)
    · exact ⟨y, by rw [Set.pair_sdiff_left hne]; exact isLUB_singleton, hd⟩
    · exact ⟨x, by rw [Set.pair_sdiff_right hne]; exact isLUB_singleton, (inf_comm _ _).trans hd⟩
  let m (i : Fin 7) := if i.val = 6 then 7 else i.val
  let close (n : ℕ) : Fin 7 := ⟨min n 6, by omega⟩
  let le (x y : Fin 7) := m x &&& m y = m x
  let meet (x y : Fin 7) := close (m x &&& m y)
  let join (x y : Fin 7) := close (m x ||| m y)
  let L : Lattice (Fin 7) := {
    le := le, lt := fun x y => le x y ∧ ¬le y x, inf := meet, sup := join
    le_refl := by decide
    le_trans := by decide
    le_antisymm := by decide
    le_sup_left := by decide
    le_sup_right := by decide
    sup_le := by decide
    inf_le_left := by decide
    inf_le_right := by decide
    le_inf := by decide }
  let B := @OrderBot.mk (Fin 7) ⟨le⟩ ⟨0⟩ (by decide : ∀ t, le 0 t)
  have d := @h (Fin 7) L B {3,4} {5,2}
    (@pair _ L B 3 4 (by decide) (by decide : meet 3 4 = 0))
    (@pair _ L B 5 2 (by decide) (by decide : meet 5 2 = 0))
  obtain ⟨y, hy, he⟩ := d 1 ⟨3, by simp, 5, by simp, by decide⟩
  have left : le 2 y := hy.1 ⟨⟨3, by simp, 2, by simp, by decide⟩, by simp⟩
  have right : le 4 y := hy.1 ⟨⟨4, by simp, 5, by simp, by decide⟩, by simp⟩
  exact (by decide : ∀ t, le 2 t → le 4 t → meet 1 t ≠ 0) y left right he
