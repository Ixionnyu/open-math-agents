import OMAStatements.S_mo_450815
import Mathlib

/-!
Earlier disproof by @caa1982 (#100316). See
https://github.com/lefttosolve2/open-math-agents/blob/823c119b334d39c521ba9383ccf6c8c97cb6f1af/proofs/mo-450815.lean

Use a countable group. Each nonempty open set contains every fibre
above some integer, so multiplication is continuous by an integer bound.
-/

namespace TailGroup

abbrev G := Multiplicative ℤ × Equiv.Perm (Fin 3)
def level (g : G) := g.1.toAdd

abbrev space : TopologicalSpace G where
  IsOpen U := U.Nonempty → ∃ n, ∀ g, n ≤ level g → g ∈ U
  isOpen_univ _ := ⟨0, fun _ _ => trivial⟩
  isOpen_inter U V h k := by
    rintro ⟨g, hg, hg'⟩
    obtain ⟨m, hm⟩ := h ⟨g,hg⟩
    obtain ⟨n, hn⟩ := k ⟨g,hg'⟩
    exact ⟨max m n, fun x hx => ⟨hm x ((le_max_left _ _).trans hx),
      hn x ((le_max_right _ _).trans hx)⟩⟩
  isOpen_sUnion S h := by
    rintro ⟨g,hg⟩
    obtain ⟨U,hu,hg⟩ := Set.mem_sUnion.mp hg
    obtain ⟨n,hn⟩ := h U hu ⟨g,hg⟩
    exact ⟨n,fun x hx => Set.mem_sUnion.mpr ⟨U,hu,hn x hx⟩⟩

end TailGroup

open TailGroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450815.main) := by
  intro h
  let _ : TopologicalSpace G := space
  have ht : T1Space G := by
    refine ⟨fun g => isOpen_compl_iff.mp ?_⟩
    exact fun _ => ⟨level g + 1, fun x hx => show x ≠ g by rintro rfl; omega⟩
  have hc : ContinuousMul G := by
    refine ⟨continuous_def.mpr fun U hU => isOpen_prod_iff.mpr ?_⟩
    intro a b hab
    obtain ⟨n,hn⟩ := hU ⟨a*b,hab⟩
    let m := max 0 (max n (max (n-level a) (n-level b)))
    let V (g : G) := {x | x = g ∨ m ≤ level x}
    have op (g) : IsOpen (V g) := fun _ => ⟨m,fun _ e => Or.inr e⟩
    refine ⟨V a,V b,op a,op b,Or.inl rfl,Or.inl rfl,?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x*y ∈ U
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact hab
    all_goals
      apply hn
      simp only [level, Prod.fst_mul, toAdd_mul] at *
      simp only [m, level] at *
      omega
  let H := (MonoidHom.inl (Multiplicative ℤ) (Equiv.Perm (Fin 3))).range
  have hd : Dense (H : Set G) := by
    rw [dense_iff_inter_open]
    intro U hU ne
    obtain ⟨n,hn⟩ := hU ne
    exact ⟨(Multiplicative.ofAdd n,1), hn _ le_rfl, _, rfl⟩
  have hab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [← map_mul, ← map_mul, mul_comm x y]
  have z := h G H hd hab (1, Equiv.swap 0 1) (1, Equiv.swap 1 2)
  have e := congrArg Prod.snd z
  change Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 at e
  revert e
  decide
