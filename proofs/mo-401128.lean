import OMAStatements.S_mo_401128
import Mathlib

/-!
Retains the previous proof's left Bol argument. Reversing both products exchanges the
left and right Bol identities and swaps the first two maps of the isotopy.
Previous proof: https://github.com/lefttosolve2/open-math-agents/blob/a687c377d8549e28cf7d8adc2f000388d1e214c4/proofs/mo-401128.lean
-/

open OMA.S_mo_401128

namespace OMA.MO401128

universe u v

theorem left_cancel {L : Type*} {mul : L → L → L} {e : L} (hL : IsLoop mul e) {a x y : L}
    (h : mul a x = mul a y) : x = y := by
  obtain ⟨z, -, hz⟩ := hL.left_div a (mul a x)
  exact (hz x rfl).trans (hz y h.symm).symm

theorem right_cancel {L : Type*} {mul : L → L → L} {e : L} (hL : IsLoop mul e) {a x y : L}
    (h : mul x a = mul y a) : x = y := by
  obtain ⟨z, -, hz⟩ := hL.right_div a (mul x a)
  exact (hz x rfl).trans (hz y h.symm).symm

theorem left_part (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M)
    (e' : M) (α β γ : L ≃ M) (hL : IsLoop mul e) (hM : IsLoop mul' e')
    (hI : IsIsotopy mul mul' α β γ) (hB : LeftBol mul) : LeftBol mul' := by
  have hI' : ∀ x y, γ (mul x y) = mul' (α x) (β y) := hI
  have hB' : ∀ x y z, mul (mul x (mul y x)) z = mul x (mul y (mul x z)) := hB
  obtain ⟨f, hαf⟩ : ∃ f, α f = e' := ⟨α.symm e', by simp⟩
  obtain ⟨g, hβg⟩ : ∃ g, β g = e' := ⟨β.symm e', by simp⟩
  have hβ : ∀ b, β b = γ (mul f b) := by
    intro b; rw [hI', hαf, hM.one_mul]
  have hα : ∀ a, α a = γ (mul a g) := by
    intro a; rw [hI', hβg, hM.mul_one]
  obtain ⟨h, hh, -⟩ := hL.right_div f e
  have lip : ∀ z, mul h (mul f z) = z := by
    intro z
    apply left_cancel hL (a := f)
    have := hB' f h z
    rw [hh, hL.mul_one] at this
    exact this.symm
  have hβs : ∀ m, γ.symm m = mul f (β.symm m) := by
    intro m; rw [Equiv.symm_apply_eq, ← hβ, Equiv.apply_symm_apply]
  have hαs : ∀ m, γ.symm m = mul (α.symm m) g := by
    intro m; rw [Equiv.symm_apply_eq, ← hα, Equiv.apply_symm_apply]
  have key : ∀ m n : M, γ.symm (mul' m n) = mul (α.symm m) (mul h (γ.symm n)) := by
    intro m n
    rw [hβs n, lip, Equiv.symm_apply_eq, hI', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  intro u v w
  apply γ.symm.injective
  have hX : α.symm (mul' u (mul' v u)) =
      mul (α.symm u) (mul (mul h (mul (α.symm v) h)) (α.symm u)) := by
    apply right_cancel hL (a := g)
    rw [← hαs, key, key, hαs u, ← hB' h (α.symm v) (mul (α.symm u) g),
      ← hB' (α.symm u) (mul h (mul (α.symm v) h)) g]
  simp only [key]
  rw [hX, ← hB' h (α.symm v) (mul (α.symm u) (mul h (γ.symm w))),
    ← hB' (α.symm u) (mul h (mul (α.symm v) h)) (mul h (γ.symm w))]

private theorem opposite_loop {L : Type*} {mul : L → L → L} {e : L} (h : IsLoop mul e) :
    IsLoop (Function.swap mul) e :=
  ⟨h.mul_one, h.one_mul, h.right_div, h.left_div⟩

end OMA.MO401128

open OMA.MO401128 in
theorem OMA.solution : type_of% @OMA.S_mo_401128.main := by
  refine ⟨left_part, ?_⟩
  intro L M mul e mul' e' α β γ hL hM hI hR
  have h := left_part L M (Function.swap mul) e (Function.swap mul') e' β α γ
    (opposite_loop hL) (opposite_loop hM) (fun x y => hI y x)
    (fun x y z => (hR x y z).symm)
  exact fun x y z => (h x y z).symm
