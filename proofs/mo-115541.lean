import OMAStatements.S_mo_115541
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

open Function OMA.S_mo_115541
open scoped BigOperators

private noncomputable def fromDisplacement {p : ℕ} (a s : ZMod p) : ℕ :=
  if a = 0 ∨ s = 0 then 1 else if a = 1 then p else orderOf a

private theorem classify {p : ℕ} [Fact p.Prime] (a c x : ZMod p) :
    period a c x = fromDisplacement a (step a c x - x) := by
  let y := step a c x
  have hy : step a c y - y = a * (y - x) := by dsimp [y, step]; ring
  change minimalPeriod (step a c) y = fromDisplacement a (y - x)
  unfold fromDisplacement
  split
  next hf =>
    apply minimalPeriod_eq_one_iff_isFixedPt.mpr
    apply sub_eq_zero.mp
    rw [hy]
    rcases hf with h | h <;> simp [h]
  next hn =>
    have moved : step a c y - y ≠ 0 := by
      rw [hy]
      exact mul_ne_zero (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
    split
    next ha =>
      subst a
      have hc : c ≠ 0 := by simpa [step] using moved
      rw [show step (1 : ZMod p) c = (c + ·) from funext (by simp [step, add_comm])]
      apply minimalPeriod_eq_prime
      · simp [IsPeriodicPt, IsFixedPt, nsmul_eq_mul]
      · simpa [IsFixedPt] using hc
    next ha =>
      -- The displacement conjugates the affine map to multiplication by a.
      let displacement (z : ZMod p) := step a c z - z
      have conjugate : Semiconj displacement (step a c) (a * ·) := by
        intro z
        dsimp [displacement, step]
        ring
      have injective : Injective displacement := by
        intro u v h
        apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
        dsimp [displacement, step] at h
        linear_combination h
      change minimalPeriod (step a c) y = minimalPeriod (a * ·) 1
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro n
      rw [isPeriodicPt_mul_iff_pow_eq_one]
      calc
        (step a c)^[n] y = y ↔ displacement ((step a c)^[n] y) = displacement y := injective.eq_iff.symm
        _ ↔ a ^ n = 1 := by
          rw [conjugate.iterate_right n y, mul_left_iterate_apply]
          exact ⟨fun h => mul_right_cancel₀ moved (by simpa only [one_mul] using h),
            fun h => by rw [h, one_mul]⟩

private theorem card_order_filter {p : ℕ} [Fact p.Prime] (d : ℕ) :
    (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ orderOf a = d).card =
      if d ∣ p - 1 then d.totient else 0 := by
  classical
  let E : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, Units.val_injective⟩
  have hord (u : (ZMod p)ˣ) : orderOf (u : ZMod p) = orderOf u :=
    orderOf_injective (Units.coeHom _) Units.val_injective u
  have hcard := ZMod.card_units p
  have hset : (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ orderOf a = d) =
      (Finset.univ.filter fun u : (ZMod p)ˣ => orderOf u = d).map E := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hn, ho⟩
      refine ⟨Units.mk0 a hn, ?_, rfl⟩
      rw [← hord]
      exact ho
    · rintro ⟨u, ho, rfl⟩
      exact ⟨u.ne_zero, (hord u).trans ho⟩
  rw [hset, Finset.card_map]
  by_cases hd : d ∣ p - 1
  · rw [if_pos hd]
    exact IsCyclic.card_orderOf_eq_totient (hcard.symm ▸ hd)
  · rw [if_neg hd, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have ho := (Finset.mem_filter.mp hu).2
    exact hd (by rw [← ho, ← hcard]; exact orderOf_dvd_card (x := u))

theorem OMA.solution : type_of% @OMA.S_mo_115541.main := by
  classical
  intro p hp x d
  have hprime : p.Prime := hp.out
  let E : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    (Equiv.prodCongrRight fun a => Equiv.subRight (a * x - x)).symm
  let S := Finset.univ.filter fun q : ZMod p × ZMod p => fromDisplacement q.1 q.2 = d
  have hcount : periodCount x d = S.card := by
    unfold periodCount
    rw [← Finset.card_map E.toEmbedding]
    refine congrArg Finset.card ?_
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, ← E.eq_symm_apply, exists_eq_right, S, classify]
    change fromDisplacement q.1 (step q.1 (q.2 - (q.1 * x - x)) x - x) = d ↔
      fromDisplacement q.1 q.2 = d
    rw [show step q.1 (q.2 - (q.1 * x - x)) x - x = q.2 by unfold step; ring]
  rw [hcount]
  have hp2 : 2 ≤ p := hprime.two_le
  have hp1 : p ≠ 1 := hprime.ne_one
  have horder (a : ZMod p) (ha : a ≠ 0) : orderOf a ≠ p := by
    intro h
    have hd := ZMod.orderOf_dvd_card_sub_one ha
    rw [h] at hd
    exact (not_le_of_gt (by omega : p - 1 < p)) (Nat.le_of_dvd (by omega) hd)
  let nonzero : Finset (ZMod p) := Finset.univ.erase 0
  have hnonzero : nonzero.card = p - 1 := by simp [nonzero]
  by_cases hd₁ : d = 1
  · subst d
    rw [if_pos rfl]
    have hperiod (a s : ZMod p) : fromDisplacement a s = 1 ↔ a = 0 ∨ s = 0 := by
      unfold fromDisplacement
      by_cases h : a = 0 ∨ s = 0
      · simp [h]
      · rw [if_neg h]
        by_cases ha : a = 1
        · have hs : s ≠ 0 := fun hs => h (Or.inr hs)
          simp [ha, hp1, hs]
        · simp [ha, h, orderOf_eq_one_iff]
    let A : Finset (ZMod p × ZMod p) := {0} ×ˢ Finset.univ
    let B : Finset (ZMod p × ZMod p) := nonzero ×ˢ {0}
    have hset : S = A ∪ B := by
      ext q
      rcases q with ⟨a, s⟩
      simp only [S, A, B, nonzero, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, hperiod, and_true]
      tauto
    have hab : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      rintro ⟨a, s⟩ ha hb
      have ha₀ : a = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp ha).1
      have hb₀ : a ∈ nonzero := (Finset.mem_product.mp hb).1
      exact (Finset.mem_erase.mp hb₀).1 ha₀
    rw [hset, Finset.card_union_of_disjoint hab]
    simp [A, B, hnonzero]
    omega
  · rw [if_neg hd₁]
    by_cases hdp : d = p
    · subst d
      rw [if_pos rfl]
      have hperiod (a s : ZMod p) : fromDisplacement a s = p ↔ a = 1 ∧ s ≠ 0 := by
        by_cases ha : a = 0
        · simp [fromDisplacement, ha, hp1.symm]
        · by_cases hs : s = 0
          · simp [fromDisplacement, hs, hp1.symm]
          · by_cases hb : a = 1
            · simp [fromDisplacement, hs, hb]
            · simp [fromDisplacement, ha, hs, hb, horder a ha]
      have hset : S = ({1} : Finset (ZMod p)) ×ˢ nonzero := by
        ext q
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hperiod,
          Finset.mem_product, Finset.mem_singleton, nonzero, Finset.mem_erase, and_true]
      simp [hset, hnonzero]
    · rw [if_neg hdp]
      have hperiod (a s : ZMod p) : fromDisplacement a s = d ↔
          (a ≠ 0 ∧ orderOf a = d) ∧ s ≠ 0 := by
        by_cases ha : a = 0
        · simp [fromDisplacement, ha, Ne.symm hd₁]
        · by_cases hs : s = 0
          · simp [fromDisplacement, hs, Ne.symm hd₁]
          · by_cases hb : a = 1
            · simp [fromDisplacement, hs, hb, Ne.symm hd₁, Ne.symm hdp]
            · simp [fromDisplacement, ha, hs, hb]
      have hset : S = (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ orderOf a = d) ×ˢ nonzero := by
        ext q
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hperiod,
          Finset.mem_product, nonzero, Finset.mem_erase, and_true]
      rw [hset, Finset.card_product, card_order_filter, hnonzero]
      split <;> simp [Nat.mul_comm]
