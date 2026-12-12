import OMAReductions.R_mo_179168_R1
import Mathlib

-- uses note #1902287
/-!
# Multiplicities modulo four in the Alon–Jaeger–Tarsi problem

Source: https://mathoverflow.net/questions/179168.
The matrix equivalence below uses @KHudali17, desk note #1902287,
and the change-of-basis proof by @para1lel in
https://github.com/lefttosolve2/open-math-agents/pull/251753.
For background on polynomial coefficients in this problem see J. Nagy
and P. P. Pach, https://arxiv.org/abs/2107.03956, Section 5.

We expand the product of the output coordinates on the multiplicative
torus. Character orthogonality recovers each sum of coefficients with
a common profile of exponents modulo four. In particular we keep all
terms with exponents exceeding three. We also lift through an invertible
minor whenever a column has at most three nonzero entries. Applying
both this step and the permanent test to the inverse as well leaves
only the two cases below.
-/

namespace OMA.R_mo_179168_R1_H1_R2

open Finset Matrix

variable {n : ℕ}

private lemma expansion (M : Matrix (Fin n) (Fin n) (ZMod 5)) (x : Fin n → ZMod 5) :
    (∏ i, M.mulVec x i) = ∑ f : Fin n → Fin n, (∏ i, M i (f i)) *
      ∏ j, x j ^ (univ.filter (fun i => f i = j)).card := by
  simp only [Matrix.mulVec, dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib]
  refine sum_congr rfl fun f _ => congrArg (_ * ·) ?_
  simpa only [prod_const] using (Finset.prod_fiberwise_of_maps_to' (s := univ)
    (t := univ) (g := f) (fun _ _ => mem_univ _) x).symm

private lemma character (d : ℕ) (u : Fin 4) :
    (∑ t : (ZMod 5)ˣ, (t : ZMod 5)^d * (t : ZMod 5)^(4-u.val)) =
       if (Fin.ofNat 4 d) = u then -1 else 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp_rw [← pow_add]
  rw [FiniteField.sum_pow_units, ZMod.card]
  simp only [← Fin.val_inj, Fin.val_ofNat]
  split_ifs <;> first | rfl | omega

private lemma orthogonality (d : Fin n → ℕ) (r : Fin n → Fin 4) :
    (∑ x : Fin n → (ZMod 5)ˣ, (∏ j, (x j : ZMod 5)^(d j)) *
       ∏ j, (x j : ZMod 5)^(4-(r j).val)) =
       if (fun j => (Fin.ofNat 4 (d j))) = r then (-1)^n else 0 := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => (ZMod 5)ˣ)
    (fun j t => (t : ZMod 5)^(d j) * (t : ZMod 5)^(4-(r j).val))]
  simp_rw [character]
  split_ifs with h
  · have hh (j) : (Fin.ofNat 4 (d j)) = r j := congrFun h j
    simp only [hh, if_true, prod_const, card_univ, Fintype.card_fin]
  · have ⟨j, hj⟩ : ∃ j, (Fin.ofNat 4 (d j)) ≠ r j := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (if_neg hj)

private lemma reduce_power (x : ZMod 5) (hx : x ≠ 0) (d : ℕ) :
    x ^ d = x ^ (Fin.ofNat 4 d).val := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht : x^4 = 1 := ZMod.pow_card_sub_one_eq_one hx
  rw [Fin.val_ofNat]
  calc
    x ^ d = x ^ (d % 4 + 4 * (d / 4)) := by rw [Nat.mod_add_div]
    _ = x ^ (d % 4) := by rw [pow_add, pow_mul, ht, one_pow, mul_one]

/-- The nonzero profile criterion is exact, with no bound on the number
of occurrences of any input variable. Invertibility is not required here. -/
theorem profile_iff (M : Matrix (Fin n) (Fin n) (ZMod 5)) :
    (∃ x : Fin n → ZMod 5, (∀ j, x j ≠ 0) ∧ ∀ i, M.mulVec x i ≠ 0) ↔
    ∃ r : Fin n → Fin 4,
      (∑ f : Fin n → Fin n with
        (fun j => Fin.ofNat 4 (univ.filter (fun i => f i = j)).card) = r, ∏ i, M i (f i)) ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d (f : Fin n → Fin n) (j : Fin n) := (univ.filter (fun i => f i = j)).card
  let R (f : Fin n → Fin n) (j : Fin n) := Fin.ofNat 4 (d f j)
  let c (f : Fin n → Fin n) := ∏ i, M i (f i)
  constructor
  · rintro ⟨x, hx, hM⟩
    change ∃ r, (∑ f : Fin n → Fin n with R f = r, c f) ≠ 0
    by_contra! h
    apply (prod_ne_zero_iff.mpr (fun i _ => hM i) : (∏ i, M.mulVec x i) ≠ 0)
    rw [expansion, ← sum_fiberwise univ R]
    refine sum_eq_zero fun r _ => ?_
    have he (f) (hf : f ∈ univ.filter (fun f => R f = r)) :
        (∏ j, x j ^ (d f j)) = ∏ j, x j ^ (r j).val := by
      rw [← (mem_filter.mp hf).2]
      exact prod_congr rfl fun j _ => reduce_power _ (hx j) _
    calc
      _ = ∑ f : Fin n → Fin n with R f = r, c f * ∏ j, x j ^ (r j).val :=
        sum_congr rfl fun f hf => congrArg (c f * ·) (he f hf)
      _ = 0 := by rw [← sum_mul, h, zero_mul]
  · rintro ⟨r, hr⟩
    change (∑ f : Fin n → Fin n with R f = r, c f) ≠ 0 at hr
    by_contra! h
    have hz (x : Fin n → (ZMod 5)ˣ) :
        (∏ i, M.mulVec (fun j => (x j : ZMod 5)) i) = 0 := by
      obtain ⟨i, hi⟩ := h (fun j => (x j : ZMod 5)) (fun j => (x j).ne_zero)
      exact prod_eq_zero (mem_univ i) hi
    let w (x : Fin n → (ZMod 5)ˣ) := ∏ j, (x j : ZMod 5)^(4-(r j).val)
    have hsum : (∑ x : Fin n → (ZMod 5)ˣ,
        (∏ i, M.mulVec (fun j => (x j : ZMod 5)) i) * w x) = 0 := by
      simp only [hz, zero_mul, sum_const_zero]
    simp only [expansion, sum_mul, mul_assoc] at hsum
    rw [sum_comm] at hsum
    apply mul_ne_zero hr (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    rw [sum_filter, sum_mul]
    refine Eq.trans (sum_congr rfl fun f _ => ?_) hsum
    rw [← mul_sum, orthogonality (d f) r]
    change (if R f = r then c f else 0) * (-1)^n =
      c f * (if R f = r then (-1)^n else 0)
    split <;> simp

/-- Deleting a suitable row and a sparse column leaves an invertible
minor. After solving it, at most three of four possible nonzero values
at the deleted coordinate can spoil an output. -/
private lemma lift_minor
    (ih : ∀ M : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit M.det → (∃ x : Fin n → ZMod 5, (∀ j, x j ≠ 0) ∧ ∀ i, M.mulVec x i ≠ 0))
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod 5)) (hM : IsUnit M.det)
    (j : Fin (n+1)) (hj : (univ.filter (fun i => M i j ≠ 0)).card ≤ 3) :
    ∃ x : Fin (n+1) → ZMod 5, (∀ j, x j ≠ 0) ∧ ∀ i, M.mulVec x i ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd := hM.ne_zero
  rw [Matrix.det_succ_column M j] at hd
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hi' : M i j ≠ 0 := fun h => hi (by rw [h, mul_zero, zero_mul])
  have hm : IsUnit (M.submatrix i.succAbove j.succAbove).det :=
    isUnit_iff_ne_zero.mpr (fun h => hi (by rw [h, mul_zero]))
  obtain ⟨y, hy, hv⟩ := ih _ hm
  let b (u : Fin (n+1)) := ∑ t, M u (j.succAbove t) * y t
  let S := univ.filter (fun u => M u j ≠ 0)
  let bad := insert 0 (S.image fun u => -(b u) / M u j)
  have hc : bad.card < (univ : Finset (ZMod 5)).card := by
    have hh : bad.card ≤ S.card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    rw [card_univ, ZMod.card]
    change S.card ≤ 3 at hj
    omega
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hc
  let x : Fin (n+1) → ZMod 5 := j.insertNth a y
  refine ⟨x, ?_, ?_⟩
  · intro l
    by_cases h : l = j
    · subst l
      rw [show x j = a from Fin.insertNth_apply_same _ _ _]
      exact fun he => ha (he.symm ▸ mem_insert_self _ _)
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
      simpa only [x, Fin.insertNth_apply_succAbove] using hy l
  · intro u
    have hx : M.mulVec x u = M u j * a + b u := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ j]
      simp only [x, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, b]
    rw [hx]
    by_cases hu : M u j = 0
    · have hne : u ≠ i := fun h => hi' (h ▸ hu)
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [hu, zero_mul, zero_add]
      exact hv u
    · intro hz
      apply ha
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, ?_⟩
      rw [div_eq_iff hu, mul_comm a, eq_neg_of_add_eq_zero_left hz]

/-- The all-ones profile is exactly the permanent. A map in this fibre
is surjective because each column occurs at least once. -/
theorem permanent_profile (M : Matrix (Fin n) (Fin n) (ZMod 5)) :
    (∑ f : Fin n → Fin n with
      (fun j => Fin.ofNat 4 (univ.filter (fun i => f i = j)).card) = (fun _ => 1),
          ∏ i, M i (f i)) = M.permanent := by
  rw [← Matrix.permanent_transpose M, Matrix.permanent]
  symm
  refine sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _, funext fun j => ?_⟩
    have hh : univ.filter (fun i => σ i = j) = {σ.symm j} := by
      ext i
      simp [σ.eq_symm_apply]
    rw [hh, card_singleton]
    rfl
  · intro σ _ τ _ eq
    exact Equiv.ext (congrFun eq)
  · intro f hf
    have hsur : Function.Surjective f := by
      intro j
      have hh := congrFun (mem_filter.mp hf).2 j
      have hne : (univ.filter (fun i => f i = j)).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty.mp he, card_empty] at hh
        exact (by decide : Fin.ofNat 4 0 ≠ 1) hh
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, (mem_filter.mp hi).2⟩
    exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsur), mem_univ _, rfl⟩
  · intros
    rfl

private lemma permanent_solution (M : Matrix (Fin n) (Fin n) (ZMod 5))
    (h : M.permanent ≠ 0) : (∃ x : Fin n → ZMod 5, (∀ j, x j ≠ 0) ∧ ∀ i, M.mulVec x i ≠ 0) := by
  exact (profile_iff M).mpr ⟨fun _ => 1, (permanent_profile M).symm ▸ h⟩

private lemma inverse_solution (M : Matrix (Fin n) (Fin n) (ZMod 5)) (hM : IsUnit M.det)
    (h : ∃ x : Fin n → ZMod 5, (∀ j, x j ≠ 0) ∧ ∀ i, M⁻¹.mulVec x i ≠ 0) :
    (∃ x : Fin n → ZMod 5, (∀ j, x j ≠ 0) ∧ ∀ i, M.mulVec x i ≠ 0) := by
  obtain ⟨x, hx, hy⟩ := h
  refine ⟨M⁻¹.mulVec x, hy, ?_⟩
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  exact hx

-- Adapted from @para1lel, PR #251753, basis_in_span and the proof of main.
private lemma basis_in_span {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {S : Set V} (W : Submodule K V) [FiniteDimensional K W]
    (hS : LinearIndepOn K id S) (hSW : S ⊆ W) :
    ∃ b : Module.Basis (Fin (Module.finrank K W)) K W,
      ∀ x (hx : x ∈ S), (⟨x, hSW hx⟩ : W) ∈ Set.range b := by
  let v (x : S) : W := ⟨x, hSW x.property⟩
  have hind : LinearIndependent K v := LinearIndependent.of_comp W.subtype hS
  let b := Module.Basis.extend hind.linearIndepOn_id
  let e := b.indexEquiv (Module.finBasis K W)
  refine ⟨b.reindex e, fun x hx => ?_⟩
  rw [Module.Basis.range_reindex]
  change _ ∈ Set.range (Module.Basis.extend hind.linearIndepOn_id)
  rw [Module.Basis.range_extend]
  exact (Module.Basis.subset_extend hind.linearIndepOn_id) ⟨⟨x, hx⟩, rfl⟩

private lemma from_matrix
    (solve : ∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit M.det →
      ∃ x : Fin n → ZMod 5, (∀ j, x j ≠ 0) ∧ ∀ i, M.mulVec x i ≠ 0) :
    OMA.R_mo_179168_R1.H1 := by
  classical
  intro K V _ _ _ _ A B hK hAfin hBfin hA hB
  let W := Submodule.span K (A ∪ B)
  let : FiniteDimensional K W := FiniteDimensional.span_of_finite K (hAfin.union hBfin)
  obtain ⟨a, ha⟩ := basis_in_span W hA (fun _ hx => Submodule.subset_span (Or.inl hx))
  obtain ⟨b, hb⟩ := basis_in_span W hB (fun _ hx => Submodule.subset_span (Or.inr hx))
  let n := Module.finrank K W
  let ea := a.constr K (M' := K)
  let eb := b.constr K (M' := K)
  let g := ea.trans eb.symm
  let M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' g.toLinearMap
  have hM : IsUnit M.det := by
    rw [show M.det = LinearMap.det g.toLinearMap from LinearMap.det_toMatrix' _]
    exact g.isUnit_det'
  let e := ZMod.ringEquivOfPrime K (by decide : Nat.Prime 5) hK
  let N := M.map e.symm
  have hN : IsUnit N.det := by
    exact e.symm.map_det M ▸ hM.map e.symm.toRingHom
  obtain ⟨x, hx, hy⟩ := solve n N hN
  let u : Fin n → K := fun i => e (x i)
  have hg (i : Fin n) : g u i = e (N.mulVec x i) := by
    apply e.symm.injective
    have hm : M.mulVec u = g u := LinearMap.toMatrix'_mulVec g.toLinearMap u
    rw [← hm, e.symm_apply_apply]
    have hu : e.symm.toRingHom ∘ u = x := funext fun j => e.symm_apply_apply (x j)
    change e.symm.toRingHom ((M.mulVec u) i) = N.mulVec x i
    rw [RingHom.map_mulVec, hu]
    rfl
  refine ⟨ea u, ?_⟩
  intro z hz
  rcases hz with hza | hzb
  · obtain ⟨i, hi⟩ := ha z hza
    rw [← hi, Module.Basis.constr_basis]
    exact fun h => hx i (e.injective (h.trans e.map_zero.symm))
  · obtain ⟨i, hi⟩ := hb z hzb
    have hae : ea u = eb (g u) := (eb.apply_symm_apply (ea u)).symm
    rw [← hi, hae, Module.Basis.constr_basis, hg]
    exact fun h => hy i (e.injective (h.trans e.map_zero.symm))

-- Standard basis and rows as in @KHudali17, note #1902287.
private lemma to_matrix (h : OMA.R_mo_179168_R1.H1)
    (M : Matrix (Fin n) (Fin n) (ZMod 5)) (hM : IsUnit M.det) :
    ∃ x : Fin n → ZMod 5, (∀ j, x j ≠ 0) ∧ ∀ i, M.mulVec x i ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let a := Pi.basisFun (ZMod 5) (Fin n)
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero hM.ne_zero
  obtain ⟨f, hf⟩ := h (ZMod 5) (Fin n → ZMod 5) (Set.range a) (Set.range M.row)
    (ZMod.card 5) (Set.finite_range _) (Set.finite_range _)
    a.linearIndependent.linearIndepOn_id hi.linearIndepOn_id
  obtain ⟨g, hg⟩ := f.exists_extend
  have hn (z) (hz : z ∈ Set.range a ∪ Set.range M.row) : g z ≠ 0 := by
    exact (LinearMap.congr_fun hg (⟨z, Submodule.subset_span hz⟩ : Submodule.span (ZMod 5)
      (Set.range a ∪ Set.range M.row))).symm ▸ hf z hz
  refine ⟨fun j => g (a j), fun j => hn _ (.inl ⟨j, rfl⟩), fun i => ?_⟩
  have hh := hn (M.row i) (.inr ⟨i, rfl⟩)
  have hrow : M.row i = ∑ j, M i j • a j := by
    exact (a.sum_repr (M.row i)).symm
  rw [hrow, map_sum] at hh
  simpa only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct] using hh

/-- Boundary case. In either orientation, the permanent test fails
and every column has at least four nonzero entries. One column has exactly four. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit M.det →
    M.permanent = 0 → M⁻¹.permanent = 0 →
    (∀ j, 4 ≤ (univ.filter (fun i => M i j ≠ 0)).card) →
    (∀ j, 4 ≤ (univ.filter (fun i => M⁻¹ i j ≠ 0)).card) →
    (∃ j, (univ.filter (fun i => M i j ≠ 0)).card = 4) →
    ∃ r : Fin n → Fin 4,
      (∑ f : Fin n → Fin n with
        (fun j => Fin.ofNat 4 (univ.filter (fun i => f i = j)).card) = r, ∏ i, M i (f i)) ≠ 0

/-- Interior case. Both permanents vanish and all columns of the
matrix and its inverse have at least five nonzero entries. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit M.det →
    M.permanent = 0 → M⁻¹.permanent = 0 →
    (∀ j, 5 ≤ (univ.filter (fun i => M i j ≠ 0)).card) →
    (∀ j, 5 ≤ (univ.filter (fun i => M⁻¹ i j ≠ 0)).card) →
    ∃ r : Fin n → Fin 4,
      (∑ f : Fin n → Fin n with
        (fun j => Fin.ofNat 4 (univ.filter (fun i => f i = j)).card) = r, ∏ i, M i (f i)) ≠ 0

theorem exact_criterion : OMA.R_mo_179168_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun _ M hM _ _ _ _ _ => (profile_iff M).mp (to_matrix h M hM),
      fun _ M hM _ _ _ _ => (profile_iff M).mp (to_matrix h M hM)⟩
  · rintro ⟨h1, h2⟩
    apply from_matrix
    intro n
    induction n with
    | zero =>
      intro M _
      exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro M hM
      have hI := M.isUnit_nonsing_inv_det hM
      by_cases hp : M.permanent ≠ 0
      · exact permanent_solution M hp
      push Not at hp
      by_cases hpi : M⁻¹.permanent ≠ 0
      · exact inverse_solution M hM (permanent_solution _ hpi)
      push Not at hpi
      by_cases hs : ∃ j, (univ.filter (fun i => M i j ≠ 0)).card ≤ 3
      · obtain ⟨j, hj⟩ := hs
        exact lift_minor ih M hM j hj
      by_cases ht : ∃ j, (univ.filter (fun i => M⁻¹ i j ≠ 0)).card ≤ 3
      · obtain ⟨j, hj⟩ := ht
        exact inverse_solution M hM (lift_minor ih _ hI j hj)
      push Not at hs ht
      by_cases hd : ∃ j, (univ.filter (fun i => M i j ≠ 0)).card = 4
      · exact (profile_iff M).mpr (h1 _ M hM hp hpi hs ht hd)
      by_cases he : ∃ j, (univ.filter (fun i => M⁻¹ i j ≠ 0)).card = 4
      · apply inverse_solution M hM
        apply (profile_iff M⁻¹).mpr
        refine h1 _ M⁻¹ hI hpi ?_ ht ?_ he <;> rw [M.nonsing_inv_nonsing_inv hM]
        · exact hp
        · exact hs
      push Not at hd he
      refine (profile_iff M).mpr (h2 _ M hM hp hpi (fun j => ?_) (fun j => ?_))
      · exact Nat.lt_of_le_of_ne (hs j) (hd j).symm
      · exact Nat.lt_of_le_of_ne (ht j) (he j).symm

theorem main : H1 → H2 → OMA.R_mo_179168_R1.H1 := by
  exact fun h1 h2 => exact_criterion.mpr ⟨h1, h2⟩

end OMA.R_mo_179168_R1_H1_R2
