import OMAReductions.R_wp_kusner_conjecture_R1
import Mathlib

/-!
# A finite lattice test for each dimension in Kusner's conjecture

In the open part of the Manhattan equilateral-set problem, it suffices to
exclude 2d+1 points on an explicit integer grid. The common distance can be
taken even and at most (2d²)!. Conversely a grid witness is a real one.

The weighted-path interpretation was discussed by @joe-salamy-2 in
Left to Solve notes #916076 and #916585. We use its prefix cuts, one per
gap in a sorted coordinate. An inclusion-minimal nonnegative representation
of the all-ones distance vector has independent columns. A nonsingular
zero-one minor then gives a common denominator by Cramer's rule, bounded
by its order factorial. Rebuilding the paths from the integer gap weights
gives the claimed grid without changing any pairwise distance ratios.
-/

namespace OMA.R_wp_kusner_conjecture_R1_H3_R2

open Finset

/-- At distances two modulo four the parity vector together with the
coordinate sum modulo four must distinguish the points. -/
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ D : ℕ, 6 ≤ D → D%4 = 2 → D ≤ (2*d^2).factorial →
    ∀ x : Fin (2*d+1) → Fin d → ℕ, (∀ p i, x p i ≤ D) →
      (∀ p q, p ≠ q → (∀ i, x p i % 2 = x q i % 2) →
        (∑ i, x p i) % 4 ≠ (∑ i, x q i) % 4) →
      ¬ ∀ p q, p ≠ q → (∑ i, Nat.dist (x p i) (x q i)) = D

/-- At distances divisible by four we need only test configurations
occupying more than one coordinatewise parity class. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ D : ℕ, 4 ≤ D → D%4 = 0 → D ≤ (2*d^2).factorial →
    ∀ x : Fin (2*d+1) → Fin d → ℕ, (∀ p i, x p i ≤ D) →
      (∃ p q i, x p i % 2 ≠ x q i % 2) →
      ¬ ∀ p q, p ≠ q → (∑ i, Nat.dist (x p i) (x q i)) = D

open OMA.S_wp_kusner_conjecture

private lemma cast_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private lemma even_length {d D : ℕ} (hd : 5 ≤ d)
    (x : Fin (2*d+1) → Fin d → ℕ) (h : ∀ p q, p ≠ q →
      (∑ i, Nat.dist (x p i) (x q i)) = D) : Even D := by
  let a : Fin (2*d+1) := ⟨0, by omega⟩
  let b : Fin (2*d+1) := ⟨1, by omega⟩
  let c : Fin (2*d+1) := ⟨2, by omega⟩
  have hh : Even (D + D + D) := by
    conv =>
      arg 1
      lhs
      lhs
      rw [← h a b (by simp [a,b])]
    conv =>
      arg 1
      lhs
      rhs
      rw [← h b c (by simp [b,c])]
    conv =>
      arg 1
      rhs
      rw [← h c a (by simp [a,c])]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply Finset.even_sum
    intro i _
    simp only [Nat.even_iff, Nat.dist]
    omega
  rw [Nat.even_iff] at hh ⊢
  omega

/-- The gap at index j crosses the cut immediately after the j-th point. -/
private lemma telescope {m : ℕ} (g : Fin (m+1) → ℝ) (a : Fin (m+1)) :
    (∑ j : Fin m, if j.val < a.val then g j.succ - g j.castSucc else 0) = g a - g 0 := by
  induction a using Fin.induction with
  | zero => simp
  | succ k ih =>
    have h (j : Fin m) :
        (if j.val < k.succ.val then g j.succ - g j.castSucc else 0) =
        (if j.val < k.castSucc.val then g j.succ - g j.castSucc else 0) +
        (if j = k then g k.succ - g k.castSucc else 0) := by
      by_cases hj : j = k
      · subst j; simp
      · have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
        have he : j.val < k.succ.val ↔ j.val < k.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega
        simp only [he, if_neg hj, add_zero]
    simp_rw [h]
    rw [sum_add_distrib, ih]
    simp

private lemma path_dist {m : ℕ} (a b : Fin (m+1)) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
    |(∑ j : Fin m, if j.val < a.val then w j else 0) - (∑ j : Fin m, if j.val < b.val then w j else 0)| =
    ∑ j : Fin m, ((if (j.val < a.val ↔ j.val < b.val) then (0 : ℤ) else 1 : ℤ) : ℝ) * w j := by
  have aux (p q : Fin (m+1)) (hpq : p ≤ q) :
      |(∑ j : Fin m, if j.val < q.val then w j else 0) - (∑ j : Fin m, if j.val < p.val then w j else 0)| =
      ∑ j : Fin m, ((if (j.val < p.val ↔ j.val < q.val) then (0 : ℤ) else 1 : ℤ) : ℝ) * w j := by
    rw [abs_of_nonneg, ← sum_sub_distrib]
    · refine sum_congr rfl fun j _ => ?_
      split_ifs <;> first | omega | norm_num
    · apply sub_nonneg.mpr
      refine sum_le_sum fun j _ => ?_
      split_ifs <;> first | exact le_rfl | exact hw j | omega
  rcases le_total a b with h | h
  · rw [abs_sub_comm]
    exact aux a b h
  · simpa only [iff_comm] using aux b a h

/-- Nonnegative solutions can be restricted to independent columns.
If two vectors have the same image, move the weights along their difference
until the first coefficient vanishes, contradicting minimality. -/
private lemma independent_support {R C : Type} [Fintype C]
    (A : Matrix R C ℝ) (u : C → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hs : ∀ i, ∑ j, A i j * u j = 1) :
    ∃ (T : Finset C) (w : T → ℝ), (∀ j, 0 ≤ w j) ∧
      (∀ i, ∑ j, A i j.val * w j = 1) ∧
      Function.Injective (Matrix.mulVec (A.submatrix id (fun j : T => j.val))) := by
  classical
  let good (T : Finset C) := ∃ w : C → ℝ, (∀ j, 0 ≤ w j) ∧
    (∀ i, ∑ j ∈ T, A i j * w j = 1)
  have he : (univ.filter good).Nonempty :=
    ⟨univ, mem_filter.mpr ⟨mem_univ _, u, hu, hs⟩⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image (univ.filter good) card he
  obtain ⟨w, hw, hsum⟩ := (mem_filter.mp hT).2
  have hw' (i : R) : ∑ j : T, A i j.val * w j.val = 1 := by
    rw [sum_coe_sort T (fun j => A i j * w j), hsum]
  refine ⟨T, fun j => w j.val, fun j => hw _, hw', ?_⟩
  let B : Matrix R T ℝ := A.submatrix id (fun j : T => j.val)
  have le (x y : T → ℝ) (hxy : B.mulVec x = B.mulVec y) (a : T) : x a ≤ y a := by
    by_contra! h
    let z := x - y
    have hz : B.mulVec z = 0 := by rw [show z = x-y from rfl, Matrix.mulVec_sub, hxy, sub_self]
    let P := univ.filter fun j : T => 0 < z j
    have hP : P.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _, sub_pos.mpr h⟩⟩
    obtain ⟨b, hb, hr⟩ := exists_min_image P (fun j => w j.val / z j) hP
    have hb' : 0 < z b := (mem_filter.mp hb).2
    let t := w b.val / z b
    have ht : 0 ≤ t := div_nonneg (hw _) hb'.le
    let v (j : C) := if hj : j ∈ T then w j - t * z ⟨j,hj⟩ else 0
    have hv (j : T) : v j.val = w j.val - t * z j := dif_pos j.property
    have hv0 (j : C) : 0 ≤ v j := by
      by_cases hj : j ∈ T
      · rw [show v j = _ from hv ⟨j,hj⟩, sub_nonneg]
        by_cases hpos : 0 < z ⟨j,hj⟩
        · exact (le_div_iff₀ hpos).mp (hr _ (mem_filter.mpr ⟨mem_univ _, hpos⟩))
        · exact (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hpos)).trans (hw _)
      · simp [v, hj]
    have hvb : v b.val = 0 := by rw [hv, show t = w b.val / z b from rfl, div_mul_cancel₀ _ hb'.ne', sub_self]
    have hgood : good (T.erase b.val) := by
      refine ⟨v, hv0, fun i => ?_⟩
      have hfix := sum_erase_add T (fun j => A i j * v j) b.property
      rw [hvb, mul_zero, add_zero] at hfix
      rw [hfix]
      rw [← sum_coe_sort T (fun j => A i j * v j)]
      calc
        _ = ∑ j : T, (A i j.val * w j.val - t * (A i j.val * z j)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [hv]
          ring
        _ = 1 := by
          have hzi : ∑ j : T, A i j.val * z j = 0 := congrFun hz i
          rw [sum_sub_distrib, hw', ← mul_sum, hzi, mul_zero, sub_zero]
    exact (card_erase_lt_of_mem b.property).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_univ _, hgood⟩))
  exact fun {x y} hxy => funext fun a => le_antisymm (le x y hxy a) (le y x hxy.symm a)

open Matrix

/-- Extract a nonsingular integer minor using a basis of the real row space. -/
private lemma minor_of_injective {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C ℤ) (h : Function.Injective (Matrix.mulVec (A.map (Int.castRingHom ℝ)))) :
    ∃ f : C → R, (A.submatrix f id).det ≠ 0 := by
  classical
  let B := A.map (Int.castRingHom ℝ)
  have he : B.rank = Fintype.card C := by
    have hh : Function.Injective B.mulVecLin := h
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hh, Module.finrank_pi]
  obtain ⟨S,sub,span,hS⟩ := exists_linearIndependent ℝ (Set.range B.row)
  let : Fintype S := ((Set.finite_range B.row).subset sub).fintype
  have hc : Fintype.card S = Fintype.card C := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hS, Subtype.range_val, Set.finrank, span,
      ← Matrix.rank_eq_finrank_span_row,he]
  let e := Fintype.equivOfCardEq hc.symm
  choose f hf using fun i : C => sub (e i).property
  refine ⟨f,fun hz => ?_⟩
  let M := (Int.castRingHom ℝ).mapMatrix (A.submatrix f id)
  have hm : LinearIndependent ℝ M.row := by
    have eq : M.row = Subtype.val ∘ e := by
      funext i
      exact hf i
    rw [eq]
    exact hS.comp _ e.injective
  have mn : M.det ≠ 0 :=
    (M.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp hm)).ne_zero
  apply mn
  unfold M
  rw [← RingHom.map_det, hz,map_zero]

private lemma det01 {C : Type} [Fintype C] [DecidableEq C] (A : Matrix C C ℤ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) : A.det.natAbs ≤ (Fintype.card C).factorial := by
  have ha : |A.det| ≤ (↑(Fintype.card C).factorial : ℤ) := by
    rw [Matrix.det_apply']
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _s : Equiv.Perm C, (1:ℤ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
        have hprod : ∀ i j, |A i j| ≤ 1 := by
          intro i j
          rcases hA i j with h|h <;> simp [h]
        exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hprod _ _)
      _ = _ := by simp [Fintype.card_perm]
  rw [← Int.natCast_natAbs] at ha
  exact_mod_cast ha

/-- Clear all coordinates at once with the absolute determinant of a row minor. -/
private lemma scale01 {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C ℤ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (h : Function.Injective (Matrix.mulVec (A.map (Int.castRingHom ℝ))))
    (w : C → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : Matrix.mulVec (A.map (Int.castRingHom ℝ)) w = fun _ => 1) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card C).factorial ∧
      ∀ j, ∃ t : ℕ, (t : ℝ) = (D : ℝ) * w j := by
  obtain ⟨f,hf⟩ := minor_of_injective A h
  let M := A.submatrix f id
  let B := (Int.castRingHom ℝ).mapMatrix M
  have hb : B *ᵥ w = fun _ => 1 := by
    funext j
    exact congrFun hs (f j)
  have hd : B.det = (M.det:ℝ) := (RingHom.map_det (Int.castRingHom ℝ) M).symm
  have hg : B.adjugate *ᵥ (fun _ => 1) = B.det • w := by
    rw [← hb, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨M.det.natAbs,Int.natAbs_pos.mpr hf,det01 M (fun i j => hA (f i) j),?_⟩
  intro j
  let z : ℤ := ∑ i, M.adjugate j i
  have hz : (z:ℝ) = (M.det:ℝ) * w j := by
    have e := congrFun hg j
    rw [hd,Pi.smul_apply,smul_eq_mul] at e
    unfold B at e
    rw [← RingHom.map_adjugate] at e
    simpa [Matrix.mulVec,dotProduct,z] using e
  have hn (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact ⟨z.natAbs,by rw [hn,hn,hz,abs_mul,abs_of_nonneg (hw j)]⟩

open scoped symmDiff

/-- Two threshold bits per coordinate preserve distance. Subtract the
zeroth word by symmetric difference. The other words would form an
intersecting family of 2d distinct pairs on 2d letters. -/
private lemma no_two {d : ℕ} (hd : 5 ≤ d) (x : Fin (2*d+1) → Fin d → ℕ)
    (hx : ∀ p i, x p i ≤ 2)
    (he : ∀ p q, p ≠ q → (∑ i, Nat.dist (x p i) (x q i)) = 2) : False := by
  classical
  let e : Fin (2*d) ≃ Fin d × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let W (p : Fin (2*d+1)) := Finset.univ.filter fun k : Fin (2*d) =>
    (e k).2.val < x p (e k).1
  have pair (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
      (∑ j : Fin 2, if (j.val < a ∧ ¬ j.val < b) ∨ (j.val < b ∧ ¬ j.val < a) then 1 else 0)
      = Nat.dist a b := by
    interval_cases a <;> interval_cases b <;> decide
  have size (p q : Fin (2*d+1)) (h : p ≠ q) : (W p ∆ W q).card = 2 := by
    apply Eq.trans _ (he p q h)
    let F (v : Fin d × Fin 2) : ℕ :=
      if (v.2.val < x p v.1 ∧ ¬ v.2.val < x q v.1) ∨
        (v.2.val < x q v.1 ∧ ¬ v.2.val < x p v.1) then 1 else 0
    calc
      _ = ∑ k : Fin (2*d), F (e k) := by
        unfold F
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext k
        simp [Finset.mem_symmDiff,W]
      _ = ∑ v, F v := e.sum_comp F
      _ = _ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => pair _ _ (hx p i) (hx q i)
  let V (i : Fin (2*d)) := W i.succ ∆ W 0
  have sz (i : Fin (2*d)) : (V i).card = 2 := size i.succ 0 (Fin.succ_ne_zero i)
  have pd (i j : Fin (2*d)) (h : i ≠ j) : (V i ∆ V j).card = 2 := by
    unfold V
    rw [symmDiff_right_comm,symmDiff_assoc,symmDiff_symmDiff_cancel_right]
    exact size i.succ j.succ (fun eq => h (Fin.succ_injective _ eq))
  have hij : Function.Injective V := by
    intro i j eq
    by_contra h
    have := pd i j h
    simp [eq] at this
  let S := Finset.univ.image V
  have szS : (S : Set (Finset (Fin (2*d)))).Sized 2 := by
    intro s h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact sz i
  have intS : (S : Set (Finset (Fin (2*d)))).Intersecting := by
    intro s hs t ht dis
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    have hne : i ≠ j := by
      rintro rfl
      have hh : V i = ∅ := disjoint_self.mp dis
      have := sz i
      simp [hh] at this
    have hh := pd i j hne
    rw [dis.symmDiff_eq_sup,Finset.sup_eq_union,Finset.card_union_of_disjoint dis,sz,sz] at hh
    omega
  have hcard := Finset.erdos_ko_rado intS szS (by omega)
  unfold S at hcard
  rw [Finset.card_image_of_injective _ hij,Finset.card_univ,Fintype.card_fin,
    show 2-1=1 by rfl,Nat.choose_one_right] at hcard
  omega

private lemma int_weights {R C : Type} [Fintype R] [Fintype C]
    (A : Matrix R C ℤ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (u : C → ℝ) (hu : ∀ j, 0 ≤ u j) (hs : ∀ i, ∑ j, (A i j : ℝ) * u j = 1) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card C).factorial ∧
      ∃ v : C → ℕ, ∀ i, ∑ j, (A i j : ℝ) * v j = (D : ℝ) := by
  classical
  obtain ⟨T, w, hw, hsum, hinj⟩ := independent_support (A.map (Int.castRingHom ℝ)) u hu hs
  let B : Matrix R T ℤ := A.submatrix id (fun j : T => j.val)
  obtain ⟨D, hD, hDb, hv⟩ := scale01 B (fun i j => hA i j.val) hinj w hw (funext hsum)
  choose t ht using hv
  let v (j : C) := if hj : j ∈ T then t ⟨j,hj⟩ else 0
  have hcard : Fintype.card T ≤ Fintype.card C := Fintype.card_le_of_injective
    (fun j : T => j.val) Subtype.val_injective
  refine ⟨D, hD, hDb.trans (Nat.factorial_le hcard), v, fun i => ?_⟩
  rw [← sum_subset (subset_univ T) (by intro j _ hj; simp [v, hj])]
  rw [← sum_coe_sort T (fun j => (A i j : ℝ) * (v j : ℝ))]
  calc
    _ = ∑ j : T, (D : ℝ) * ((A i j.val : ℝ) * w j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [show v j.val = t j from dif_pos j.property, ht]
      ring
    _ = D := by
      have hh : ∑ j : T, (A i j.val : ℝ) * w j = 1 := hsum i
      rw [← mul_sum, hh, mul_one]

/-- Rebuild the ordered coordinates using integral gap weights. -/
private lemma lattice {d : ℕ} (x : Fin (2*d+1) → Fin d → ℝ) (r : ℝ) (hr : 0 < r)
    (hx : ∀ p q, p ≠ q → l1dist (x p) (x q) = r) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2*d^2).factorial ∧
      ∃ y : Fin (2*d+1) → Fin d → ℕ, (∀ p i, y p i ≤ D) ∧
        ∀ p q, p ≠ q → (∑ i, Nat.dist (y p i) (y q i)) = D := by
  classical
  let V := Fin (2*d+1)
  let R := {e : V × V // e.1 ≠ e.2}
  let C := Fin d × Fin (2*d)
  let σ (i : Fin d) := Tuple.sort (fun p : V => x p i)
  let rank (i : Fin d) (p : V) := (σ i).symm p
  let g (i : Fin d) (p : V) := x (σ i p) i
  have hg (i : Fin d) : Monotone (g i) := Tuple.monotone_sort (fun p : V => x p i)
  let gap (c : C) := g c.1 c.2.succ - g c.1 c.2.castSucc
  have hgap (c : C) : 0 ≤ gap c := sub_nonneg.mpr (hg c.1 (Fin.castSucc_le_succ c.2))
  let A : Matrix R C ℤ := Matrix.of fun e c =>
    if (c.2.val < (rank c.1 e.val.1).val ↔ c.2.val < (rank c.1 e.val.2).val) then 0 else 1
  have hA (e : R) (c : C) : A e c = 0 ∨ A e c = 1 := by
    dsimp [A]
    split <;> simp
  have hsum (e : R) : ∑ c, (A e c : ℝ) * (gap c / r) = 1 := by
    simp_rw [← mul_div_assoc]
    rw [← sum_div, div_eq_iff hr.ne', one_mul, ← hx e.val.1 e.val.2 e.property,
      Fintype.sum_prod_type, l1dist]
    refine sum_congr rfl fun i _ => ?_
    have h := path_dist (rank i e.val.1) (rank i e.val.2)
      (fun j => gap (i,j)) (fun j => hgap (i,j))
    apply h.symm.trans
    unfold gap
    dsimp only
    rw [telescope, telescope, sub_sub_sub_cancel_right]
    simp [g, rank]
  obtain ⟨D, hD, hDb, v, hv⟩ :=
    int_weights A hA (fun c => gap c / r) (fun c => div_nonneg (hgap c) hr.le) hsum
  let y (p : V) (i : Fin d) := ∑ j : Fin (2*d), if j.val < (rank i p).val then v (i,j) else 0
  have hy (p q : V) (hpq : p ≠ q) : (∑ i, Nat.dist (y p i) (y q i)) = D := by
    suffices h : (∑ i, (Nat.dist (y p i) (y q i) : ℝ)) = D by exact_mod_cast h
    rw [← hv ⟨(p,q),hpq⟩, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [cast_dist]
    simp only [y, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    exact path_dist (rank i p) (rank i q) (fun j => (v (i,j) : ℝ)) (fun j => by positivity)
  have hc : Fintype.card C = 2*d^2 := by simp [C]; ring
  rw [hc] at hDb
  refine ⟨D, hD, hDb, y, ?_, hy⟩
  intro p i
  let q := σ i 0
  have hq : y q i = 0 := by simp [y, q, rank]
  by_cases hp : p = q
  · rw [hp, hq]; exact Nat.zero_le _
  · have hh := single_le_sum (f := fun j => Nat.dist (y p j) (y q j))
      (fun j _ => Nat.zero_le _) (mem_univ i)
    rwa [hy p q hp, hq, Nat.dist_zero_right] at hh

private lemma parity_test {d D : ℕ} (hD : D%4 = 2) (x : Fin (2*d+1) → Fin d → ℕ)
    (he : ∀ p q, p ≠ q → (∑ i, Nat.dist (x p i) (x q i)) = D) :
    ∀ p q, p ≠ q → (∀ i, x p i % 2 = x q i % 2) →
      (∑ i, x p i) % 4 ≠ (∑ i, x q i) % 4 := by
  intro p q hpq hpar
  have hh : (∑ i, (Nat.dist (x p i) (x q i) + x p i)) ≡ ∑ i, x q i [MOD 4] := by
    refine Nat.ModEq.sum fun i _ => ?_
    have := hpar i
    unfold Nat.ModEq Nat.dist
    omega
  rw [sum_add_distrib, he p q hpq] at hh
  unfold Nat.ModEq at hh
  omega

private lemma exclude_grid (h1 : H1) (h2 : H2) {d D : ℕ} (hd : 5 ≤ d) (hD : 0 < D)
    (hDb : D ≤ (2*d^2).factorial) (x : Fin (2*d+1) → Fin d → ℕ) (hx : ∀ p i, x p i ≤ D)
    (he : ∀ p q, p ≠ q → (∑ i, Nat.dist (x p i) (x q i)) = D) : False := by
  induction D using Nat.strong_induction_on generalizing x with
  | h D ih =>
    have hEven := even_length hd x he
    rw [Nat.even_iff] at hEven
    by_cases htwo : D = 2
    · subst D
      exact no_two hd x hx he
    by_cases hr : D%4 = 2
    · exact h1 d hd D (by omega) hr hDb x hx (parity_test hr x he) he
    by_cases hpar : ∃ p q i, x p i % 2 ≠ x q i % 2
    · exact h2 d hd D (by omega) (by omega) hDb x hx hpar he
    push Not at hpar
    refine ih (D/2) (by omega) (by omega) (by omega) (fun p i => x p i / 2)
      (fun p i => Nat.div_le_div_right (hx p i)) ?_
    intro p q hpq
    have hh := he p q hpq
    have aux (i : Fin d) : Nat.dist (x p i) (x q i) =
        2 * Nat.dist (x p i / 2) (x q i / 2) := by
      have := hpar p q i
      unfold Nat.dist
      omega
    simp_rw [aux] at hh
    rw [← mul_sum] at hh
    omega

theorem main : H1 → H2 → OMA.R_wp_kusner_conjecture_R1.H3 := by
  classical
  rintro h1 h2 d hd S ⟨r, hr⟩
  by_contra! hbig
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show 2*d+1 ≤ S.card by omega)
  let e : Fin (2*d+1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let x (p : Fin (2*d+1)) := (e p).val
  have hinj : Function.Injective x := Subtype.val_injective.comp e.injective
  have hx (p q : Fin (2*d+1)) (h : p ≠ q) : l1dist (x p) (x q) = r :=
    hr _ (hT (e p).property) _ (hT (e q).property) (hinj.ne h)
  let a : Fin (2*d+1) := ⟨0, by omega⟩
  let b : Fin (2*d+1) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hr' : 0 < r := by
    rw [← hx a b hab]
    exact OMA.R_wp_kusner_conjecture_R1.l1dist_pos (hinj.ne hab)
  obtain ⟨D, hp, hb, y, hy, he⟩ := lattice x r hr' hx
  exact exclude_grid h1 h2 hd hp hb y hy he

/-- The bound on real sets excludes every grid witness, regardless of the parity filters. -/
private lemma exclude_of_real (h : OMA.R_wp_kusner_conjecture_R1.H3)
    {d D : ℕ} (hd : 5 ≤ d) (hD : 0 < D) (x : Fin (2*d+1) → Fin d → ℕ)
    (he : ∀ p q, p ≠ q → (∑ i, Nat.dist (x p i) (x q i)) = D) : False := by
  classical
  let y (p : Fin (2*d+1)) (i : Fin d) := (x p i : ℝ)
  have hy (p q : Fin (2*d+1)) (hpq : p ≠ q) : l1dist (y p) (y q) = (D : ℝ) := by
    unfold l1dist y
    simp_rw [← cast_dist]
    exact_mod_cast he p q hpq
  have hinj : Function.Injective y := by
    intro p q heq
    by_contra hpq
    have hh := hy p q hpq
    rw [heq] at hh
    have hz : (0 : ℝ) = D := by simpa [l1dist] using hh
    exact (Nat.cast_pos.mpr hD).ne hz
  have hcard := h d hd (univ.image y) (by
    refine ⟨D, ?_⟩
    intro a ha b hb hab
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    obtain ⟨q, _, rfl⟩ := mem_image.mp hb
    exact hy p q (fun heq => hab (congrArg y heq)))
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hcard
  omega

theorem grid_iff : OMA.R_wp_kusner_conjecture_R1.H3 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => main h.1 h.2⟩
  · intro d hd D hp _ _ x _ _
    exact exclude_of_real h hd (by omega) x
  · intro d hd D hp _ _ x _ _
    exact exclude_of_real h hd (by omega) x

end OMA.R_wp_kusner_conjecture_R1_H3_R2
