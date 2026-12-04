import OMAStatements.S_mo_11596
import Mathlib

-- Problem mo-11596: over F_q (q a power of 2) and for d >= q - 1, the minimum positive value of
-- sum_{f,g} A(f) A(g) psi(f + g) is 2.
-- Upstream: statements/mo-11596.lean (declaration OMA.S_mo_11596.main)
--
-- Lower bound: transpose each off-diagonal pair (f, g) and (g, f). Their contributions cancel
-- modulo 2. On the diagonal, f + f = 0 and ψ(0) = q is even.
-- Value 2: A = [x^(q-1) - 1] - [0] gives 2 psi(0) - 2 psi(x^(q-1) - 1) = 2q - 2(q - 1).

namespace OMA.P_mo_11596

open OMA.S_mo_11596 Polynomial Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

theorem psi_self (f : K[X]) : (ψ (f + f) : ℤ) = Fintype.card K := by
  simp [CharTwo.add_self_eq_zero f, ψ]

private theorem card_cast_zmod : (Fintype.card K : ZMod 2) = 0 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  exact (CharP.cast_eq_zero_iff K 2 _).mp (FiniteField.cast_card_eq_zero K)

/-- After reduction modulo two, transpose each off-diagonal pair of polynomials.
Its two contributions cancel, and the diagonal is zero because the field has even size. -/
theorem form_even (A : K[X] →₀ ℤ) : Even (form A) := by
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  unfold form Finsupp.sum
  push_cast
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨f, g⟩ _
    dsimp
    rw [add_comm g f, mul_comm (A g : ZMod 2) (A f : ZMod 2), CharTwo.add_self_eq_zero]
  · rintro ⟨f, g⟩ _ hn he
    have ge : g = f := congrArg Prod.fst he
    subst g
    apply hn
    have hcard : ψ (f + f) = Fintype.card K := by exact_mod_cast psi_self f
    simp [hcard, card_cast_zmod (K := K)]
  · intro p hp
    exact Finset.mem_product.mpr (Finset.mem_product.mp hp).symm
  · intro p hp
    exact Prod.swap_swap p

omit [CharP K 2] in
theorem form_eq_of_subset (A : K[X] →₀ ℤ) (T : Finset K[X]) (hT : A.support ⊆ T) :
    form A = ∑ f ∈ T, ∑ g ∈ T, A f * A g * (ψ (f + g) : ℤ) := by
  unfold form
  rw [Finsupp.sum_of_support_subset A hT]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finsupp.sum_of_support_subset A hT]
    intro g _
    simp
  · intro f _
    simp [Finsupp.sum]

omit [CharP K 2] in
theorem psi_p : (ψ ((X : K[X]) ^ (Fintype.card K - 1) - 1 + 0) : ℤ) = Fintype.card K - 1 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  rw [add_zero]
  unfold ψ
  have : (Finset.univ.filter fun x : K =>
      ((X : K[X]) ^ (Fintype.card K - 1) - 1).eval x = 0) = Finset.univ.erase 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    constructor
    · rintro h rfl
      rw [zero_pow (by omega)] at h
      exact zero_ne_one h
    · intro hx
      exact FiniteField.pow_card_sub_one_eq_one x hx
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  push_cast [Nat.one_le_iff_ne_zero.mpr (by omega : Fintype.card K ≠ 0)]
  ring

end OMA.P_mo_11596

open OMA.S_mo_11596 OMA.P_mo_11596 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_11596.main := by
  intro K _ _ _ d hd
  classical
  constructor
  · have hq : 1 < Fintype.card K := Fintype.one_lt_card
    set p : K[X] := (X : K[X]) ^ (Fintype.card K - 1) - 1 with hpdef
    have hp0 : p ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp only [hpdef, eval_sub, eval_pow, eval_X, eval_one, eval_zero] at this
      rw [zero_pow (by omega)] at this
      norm_num at this
    have hpd : p.natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_X_pow, natDegree_one]
      omega
    refine ⟨by norm_num, Finsupp.single p 1 + Finsupp.single 0 (-1), ?_, ?_⟩
    · intro f hf
      have := Finsupp.support_add hf
      rw [Finset.mem_union] at this
      rcases this with h | h
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
        exact hpd
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
        simp
    · have hsub : (Finsupp.single p 1 + Finsupp.single 0 (-1) : K[X] →₀ ℤ).support ⊆ {p, 0} :=
        fun f hf => by
          have := Finsupp.support_add hf
          rw [Finset.mem_union] at this
          rcases this with h | h
          · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
          · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      rw [form_eq_of_subset _ _ hsub, Finset.sum_pair hp0, Finset.sum_pair hp0,
        Finset.sum_pair hp0]
      have h1 : (Finsupp.single p 1 + Finsupp.single 0 (-1) : K[X] →₀ ℤ) p = 1 := by
        simp [hp0]
      have h2 : (Finsupp.single p 1 + Finsupp.single 0 (-1) : K[X] →₀ ℤ) 0 = -1 := by
        simp [hp0.symm]
      have h3 : (ψ (0 + p) : ℤ) = Fintype.card K - 1 := by rw [add_comm]; exact psi_p
      rw [h1, h2, psi_self, psi_self, psi_p, h3]
      ring
  · rintro v ⟨hv, A, -, rfl⟩
    obtain ⟨k, hk⟩ := form_even A
    omega
