import OMAReductions.R_arxiv_2611_17855_R1_H2_R2
import Mathlib
/-!
# Orthogonal resolutions and a modular rank obstruction for equidistant permutations

Source https://arxiv.org/pdf/2611.17855#page=10, Adriaensen, Bamberg and
Williford, Conjecture 2.15. We treat the n=2k+1 uniform case isolated
by @YouXiangyu in PR #172799. Table 4 of the paper reports numerical
bounds for small n. The exclusion of k=3 here is a direct argument.

Take the permutations as points and occupied cells as blocks. Each pair
of points occurs in one block, and each point occurs once per row and
column. Thus we get a Steiner design on k(2k-1) points with a pair of
orthogonal resolutions. Conversely the block incidences recover an
index-one family of permutations. The reduction proves both implications.

The new constraints concern every prime divisor p of k. Work in the field
of p elements. Let R and C be the two matrices recording which blocks
lie in each resolution class. With X = R Cᵀ set D = C + XᵀR. Orthogonality
to the centered incidence matrix bounds the rank of the Gram matrix of
D from above. Its lower bound uses the matrix E of empty cells. Each
line has exactly two holes, so EᵀE-I has diagonal one and at most three
nonzero entries in each column. The resulting nullity bound is stronger
in characteristic three.

For k=3, a nonconstant zero-sum coloring is forced. Every triple is
monochromatic or has all three colors. Each color would occur five
times. Its twenty ordered pairs cannot be partitioned into six per
monochromatic triple. This eliminates that case entirely.
-/

namespace OMA.R_arxiv_2611_17855_R1_H2_R2_H2_R1
open OMA.S_arxiv_2611_17855 Finset

/-- Even block size, with a large space of zero-sum block colorings
in every prime characteristic dividing the block size. -/
def H1 : Prop :=
  ∀ n k : ℕ, n=2*k+1 → 4 ≤ k → Even k →
    ∀ (P B : Type) [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
    (inc : P → B → Prop) [∀ x b, Decidable (inc x b)] (row col : B → Fin n),
    Fintype.card P = k*(2*k-1) → Fintype.card B = (2*k+1)*(2*k-1) →
    (∀ x y, (univ.filter fun b => inc x b ∧ inc y b).card = if x=y then 2*k+1 else 1) →
    (∀ x i, (univ.filter fun b => inc x b ∧ row b = i).card = 1) →
    (∀ x i, (univ.filter fun b => inc x b ∧ col b = i).card = 1) →
    (∀ i, (univ.filter fun b => row b = i).card = 2*k-1) →
    (∀ i, (univ.filter fun b => col b = i).card = 2*k-1) →
    Function.Injective (fun b => (row b,col b)) →
    (∀ b, (univ.filter fun x => inc x b).card = k) →
    (∀ (p : ℕ) [Fact p.Prime], p ∣ k →
      2*k+1 ≤ 6 * Module.finrank (ZMod p)
        (LinearMap.ker (Matrix.mulVecLin (Matrix.of fun b x =>
          if inc x b then (1:ZMod p) else 0))) + (if p=3 then 0 else 3)) → False

/-- Odd block size, with a large space of zero-sum block colorings
in every prime characteristic dividing the block size. -/
def H2 : Prop :=
  ∀ n k : ℕ, n=2*k+1 → 4 ≤ k → Odd k →
    ∀ (P B : Type) [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
    (inc : P → B → Prop) [∀ x b, Decidable (inc x b)] (row col : B → Fin n),
    Fintype.card P = k*(2*k-1) → Fintype.card B = (2*k+1)*(2*k-1) →
    (∀ x y, (univ.filter fun b => inc x b ∧ inc y b).card = if x=y then 2*k+1 else 1) →
    (∀ x i, (univ.filter fun b => inc x b ∧ row b = i).card = 1) →
    (∀ x i, (univ.filter fun b => inc x b ∧ col b = i).card = 1) →
    (∀ i, (univ.filter fun b => row b = i).card = 2*k-1) →
    (∀ i, (univ.filter fun b => col b = i).card = 2*k-1) →
    Function.Injective (fun b => (row b,col b)) →
    (∀ b, (univ.filter fun x => inc x b).card = k) →
    (∀ (p : ℕ) [Fact p.Prime], p ∣ k →
      2*k+1 ≤ 6 * Module.finrank (ZMod p)
        (LinearMap.ker (Matrix.mulVecLin (Matrix.of fun b x =>
          if inc x b then (1:ZMod p) else 0))) + (if p=3 then 0 else 3)) → False

section Converse

/-- Two orthogonal resolutions define one permutation per point. Incidence
on the common block of two points is their unique agreement. -/
private theorem design_to_array (bound : OMA.R_arxiv_2611_17855_R1_H2_R2.H2)
    {n k : ℕ} (hn : n=2*k+1) (hk : 4 ≤ k)
    (P B : Type) [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
    (inc : P → B → Prop) [∀ x b, Decidable (inc x b)] (row col : B → Fin n)
    (hv : Fintype.card P = k*(2*k-1))
    (hp : ∀ x y, (univ.filter fun b => inc x b ∧ inc y b).card = if x=y then 2*k+1 else 1)
    (hr : ∀ x i, (univ.filter fun b => inc x b ∧ row b = i).card = 1)
    (hc : ∀ x i, (univ.filter fun b => inc x b ∧ col b = i).card = 1)
    (hinj : Function.Injective fun b => (row b,col b))
    (hs : ∀ b, (univ.filter fun x => inc x b).card = k) : False := by
  classical
  have rwit (x : P) (i : Fin n) : ∃ w, ∀ b, inc x b ∧ row b = i ↔ b=w := by
    obtain ⟨w,hw⟩ := card_eq_one.mp (hr x i)
    exact ⟨w,fun b => by simpa only [mem_filter,mem_univ,true_and,mem_singleton] using
      (show b ∈ univ.filter (fun b => inc x b ∧ row b = i) ↔ b ∈ ({w} : Finset B) by rw [hw])⟩
  have cwit (x : P) (i : Fin n) : ∃ w, ∀ b, inc x b ∧ col b = i ↔ b=w := by
    obtain ⟨w,hw⟩ := card_eq_one.mp (hc x i)
    exact ⟨w,fun b => by simpa only [mem_filter,mem_univ,true_and,mem_singleton] using
      (show b ∈ univ.filter (fun b => inc x b ∧ col b = i) ↔ b ∈ ({w} : Finset B) by rw [hw])⟩
  choose r er using rwit
  choose c ec using cwit
  have rhi (x : P) (i : Fin n) := (er x i _).mpr rfl
  have chi (x : P) (i : Fin n) := (ec x i _).mpr rfl
  let f (x : P) : Equiv.Perm (Fin n) :=
    { toFun := fun i => col (r x i)
      invFun := fun i => row (c x i)
      left_inv := fun i => by
        change row (c x (col (r x i))) = i
        have h := (ec x (col (r x i)) _).mp ⟨(rhi x i).1,rfl⟩
        rw [← h]
        exact (rhi x i).2
      right_inv := fun i => by
        change col (r x (row (c x i))) = i
        have h := (er x (row (c x i)) _).mp ⟨(chi x i).1,rfl⟩
        rw [← h]
        exact (chi x i).2 }
  have key (x : P) (b : B) : f x (row b) = col b ↔ inc x b := by
    change col (r x (row b)) = col b ↔ _
    constructor
    · intro he
      have hh := hinj (Prod.ext (rhi x (row b)).2 he)
      exact (er x _ b).mpr hh.symm |>.1
    · intro hx
      rw [← (er x _ _).mp ⟨hx,rfl⟩]
  have agree (x y : P) (hxy : x ≠ y) :
      (univ.filter fun i => f x i = f y i).card = 1 := by
    obtain ⟨b,hb⟩ := card_eq_one.mp ((hp x y).trans (if_neg hxy))
    have common (t : B) : inc x t ∧ inc y t ↔ t=b := by
      simpa only [mem_filter,mem_univ,true_and,mem_singleton] using
        (show t ∈ univ.filter (fun t => inc x t ∧ inc y t) ↔ t ∈ ({b} : Finset B) by rw [hb])
    refine card_eq_one.mpr ⟨row b,?_⟩
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro he
      have hy : inc y (r x i) := by
        rw [← key,(rhi x i).2,← he]
        rfl
      have heq := (common _).mp ⟨(rhi x i).1,hy⟩
      rw [← heq,(rhi x i).2]
    · rintro rfl
      obtain ⟨hx,hy⟩ := (common b).mpr rfl
      exact ((key x b).mpr hx).trans ((key y b).mpr hy).symm
  have fi : Function.Injective f := by
    intro x y he
    by_contra hxy
    have := agree x y hxy
    simp [he] at this
    omega
  let A := univ.image f
  have hA : IsIndexOneArray A := by
    intro a ha b hb hab
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact agree x y (fun he => hab (congrArg f he))
  have hu (i j : Fin n) (hne : (A.filter fun σ => σ i = j).card ≠ 0) :
      (A.filter fun σ => σ i = j).card = k := by
    obtain ⟨σ,hσ⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hσ,hij⟩ := mem_filter.mp hσ
    obtain ⟨x,_,rfl⟩ := mem_image.mp hσ
    have hset : (A.filter fun σ => σ i = j) =
        (univ.filter fun y => inc y (r x i)).image f := by
      ext τ
      simp only [A,mem_filter,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨⟨y,rfl⟩,hy⟩
        refine ⟨y,?_,rfl⟩
        rw [← key,(rhi x i).2,hy]
        exact hij.symm
      · rintro ⟨y,hy,rfl⟩
        have ht := (key y _).mpr hy
        rw [(rhi x i).2] at ht
        exact ⟨⟨y,rfl⟩,ht.trans hij⟩
    rw [hset,card_image_of_injective _ fi,hs]
  have hb := bound n k (by omega) (by omega) A hA hu
  unfold A at hb
  rw [card_image_of_injective _ fi,card_univ,hv,hn] at hb
  have ht : 2*k-1+1 = 2*k := by omega
  nlinarith [congrArg (fun z => k*z) ht]

private lemma no_even_design (bound : OMA.R_arxiv_2611_17855_R1_H2_R2.H2) : H1 := by
  intro n k hn hk _ P B _ _ _ _ inc _ row col hv _ hp hr hc _ _ hinj hs _
  exact design_to_array bound hn hk P B inc row col hv hp hr hc hinj hs

private lemma no_odd_design (bound : OMA.R_arxiv_2611_17855_R1_H2_R2.H2) : H2 := by
  intro n k hn hk _ P B _ _ _ _ inc _ row col hv _ hp hr hc _ _ hinj hs _
  exact design_to_array bound hn hk P B inc row col hv hp hr hc hinj hs

end Converse

/-- Exactly two holes in each row of the array of blocks. -/
theorem row_holes {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    {k : ℕ} (hk : 3 ≤ k) (row col : B → I) (hi : Fintype.card I = 2*k+1)
    (hrow : ∀ i, (Finset.univ.filter fun b => row b = i).card = 2*k-1)
    (hinj : Function.Injective fun b => (row b,col b)) (i : I) :
    (Finset.univ.filter fun j => ¬ ∃ b, row b = i ∧ col b = j).card = 2 := by
  have he : (univ.filter fun j => ∃ b, row b = i ∧ col b = j) =
      (univ.filter fun b => row b = i).image col := by
    ext j
    simp
  have hj : Set.InjOn col ↑(univ.filter fun b => row b = i) := by
    intro b hb c hc e
    exact hinj (Prod.ext (((mem_filter.mp hb).2).trans (mem_filter.mp hc).2.symm) e)
  have hh := card_filter_add_card_filter_not (s := univ) (fun j => ∃ b, row b = i ∧ col b = j)
  rw [he, card_image_of_injOn hj, hrow, card_univ, hi] at hh
  omega

/-- Exactly two holes in each column. -/
theorem col_holes {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    {k : ℕ} (hk : 3 ≤ k) (row col : B → I) (hi : Fintype.card I = 2*k+1)
    (hcol : ∀ i, (Finset.univ.filter fun b => col b = i).card = 2*k-1)
    (hinj : Function.Injective fun b => (row b,col b)) (j : I) :
    (Finset.univ.filter fun i => ¬ ∃ b, row b = i ∧ col b = j).card = 2 := by
  have hinj' : Function.Injective fun b => (col b,row b) := fun _ _ he =>
    hinj (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  simpa only [and_comm] using row_holes hk col row hi hcol hinj' j

/-- Count a rectangular incidence relation in both directions. -/
private lemma incidence_sum {P B : Type} [Fintype P] [Fintype B] (g : P → B → Prop)
    [∀ x b, Decidable (g x b)] :
    (∑ x, (univ.filter fun b => g x b).card) = ∑ b, (univ.filter fun x => g x b).card := by
  simp only [card_filter]
  exact sum_comm

/-- Each parallel class has v/k blocks. -/
private lemma parallel_count {P B I : Type} [Fintype P] [Fintype B] [DecidableEq I]
    {k : ℕ} (hk : 0 < k) (inc : P → B → Prop) [∀ x b, Decidable (inc x b)] (f : B → I)
    (hv : Fintype.card P = k*(2*k-1)) (hs : ∀ b, (univ.filter fun x => inc x b).card = k)
    (hf : ∀ x i, (univ.filter fun b => inc x b ∧ f b = i).card = 1) (i : I) :
    (univ.filter fun b => f b = i).card = 2*k-1 := by
  have ht := incidence_sum (fun x b => inc x b ∧ f b = i)
  have h (b : B) : (univ.filter fun x => inc x b ∧ f b = i).card =
      if f b = i then k else 0 := by
    by_cases h : f b = i <;> simp [h, hs]
  simp only [hf, h, sum_const, card_univ, smul_eq_mul, mul_one, hv] at ht
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm] at ht
  exact Nat.eq_of_mul_eq_mul_right hk ht.symm

/-- Count all point-block incidences through one fixed point, with multiplicity. -/
private lemma points_count {P B : Type} [Fintype P] [Fintype B] [DecidableEq P]
    {k : ℕ} (hk : 0 < k) (inc : P → B → Prop) [∀ x b, Decidable (inc x b)] (x : P)
    (hp : ∀ x y, (univ.filter fun b => inc x b ∧ inc y b).card =
      if x = y then 2*k+1 else 1)
    (hs : ∀ b, (univ.filter fun x => inc x b).card = k) :
    Fintype.card P = k*(2*k-1) := by
  have hx : (univ.filter fun b => inc x b).card = 2*k+1 := by simpa using hp x x
  have ht := incidence_sum (fun y b => inc x b ∧ inc y b)
  have h1 (y : P) : (univ.filter fun b => inc x b ∧ inc y b).card =
      (if x = y then 2*k else 0) + 1 := by
    rw [hp]
    split <;> simp
  have h2 (b : B) : (univ.filter fun y => inc x b ∧ inc y b).card =
      if inc x b then k else 0 := by
    by_cases h : inc x b <;> simp [h, hs]
  simp only [h1, h2] at ht
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ x),
    ← sum_filter, sum_const, sum_const, hx] at ht
  simp only [card_univ, smul_eq_mul, mul_one] at ht
  have hd : 2*k-1+1 = 2*k := by omega
  nlinarith [congrArg (fun m => k*m) hd]

/-- Regard permutations as points and occupied cells as blocks.
This converts a uniform counterexample into two orthogonal resolutions. -/
private theorem array_to_design {n k : ℕ} (hn : 3 ≤ n) (hnk : n-1 = 2*k)
    (A : Finset (Equiv.Perm (Fin n))) (hA : IsIndexOneArray A)
    (hU : ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 →
      (A.filter fun τ => τ i = j).card = k)
    (hbad : n^2+8 < 4*A.card) :
    let B := {z : Fin n × Fin n // ∃ σ ∈ A, σ z.1 = z.2}
    let inc (x : A) (b : B) := x.val b.val.1 = b.val.2
    let row (b : B) := b.val.1
    let col (b : B) := b.val.2
    3 ≤ k ∧ Fintype.card A = k*(2*k-1) ∧ Fintype.card B = (2*k+1)*(2*k-1) ∧
    Fintype.card (Fin n) = 2*k+1 ∧
    (∀ x y, (univ.filter fun b => inc x b ∧ inc y b).card = if x=y then 2*k+1 else 1) ∧
    (∀ x i, (univ.filter fun b => inc x b ∧ row b = i).card = 1) ∧
    (∀ x i, (univ.filter fun b => inc x b ∧ col b = i).card = 1) ∧
    (∀ i, (univ.filter fun b => row b = i).card = 2*k-1) ∧
    (∀ i, (univ.filter fun b => col b = i).card = 2*k-1) ∧
    (Function.Injective fun b => (row b,col b)) ∧
    (∀ b, (univ.filter fun x => inc x b).card = k) := by
  intro B inc row col
  have hi : Fintype.card (Fin n) = 2*k+1 := by rw [Fintype.card_fin]; omega
  have hk : 0 < k := by omega
  have hinj : Function.Injective fun b => (row b,col b) := fun _ _ h => Subtype.ext h
  have hs (b : B) : (univ.filter fun x => inc x b).card = k := by
    obtain ⟨σ, hσ, he⟩ := b.property
    have hh := hU _ _ (card_pos.mpr ⟨σ, mem_filter.mpr ⟨hσ, he⟩⟩).ne'
    rw [← hh]
    apply card_bij (fun x _ => x.val)
    · exact fun x hx => mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro τ hτ
      obtain ⟨hτ, hu⟩ := mem_filter.mp hτ
      exact ⟨⟨τ,hτ⟩, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
  let cell (x : A) (i : Fin n) : B := ⟨(i,x.val i), x.val, x.property, rfl⟩
  have hr (x : A) (i : Fin n) : (univ.filter fun b => inc x b ∧ row b = i).card = 1 := by
    apply card_eq_one.mpr
    refine ⟨cell x i, ?_⟩
    ext b
    rw [mem_filter, mem_singleton, and_iff_right (mem_univ b)]
    constructor
    · rintro ⟨hx,hb⟩
      exact hinj (Prod.ext hb (hx.symm.trans (congrArg x.val hb)))
    · rintro rfl
      exact ⟨rfl,rfl⟩
  have hc (x : A) (i : Fin n) : (univ.filter fun b => inc x b ∧ col b = i).card = 1 := by
    apply card_eq_one.mpr
    refine ⟨cell x (x.val.symm i), ?_⟩
    ext b
    rw [mem_filter, mem_singleton, and_iff_right (mem_univ b)]
    constructor
    · rintro ⟨hx,hb⟩
      have hh := x.val.injective ((hx.trans hb).trans (x.val.apply_symm_apply i).symm)
      exact hinj (Prod.ext hh (hb.trans (x.val.apply_symm_apply i).symm))
    · rintro rfl
      exact ⟨rfl,x.val.apply_symm_apply i⟩
  have hp (x y : A) : (univ.filter fun b => inc x b ∧ inc y b).card =
      if x=y then 2*k+1 else 1 := by
    have hh : (univ.filter fun i => x.val i = y.val i).card =
        if x=y then 2*k+1 else 1 := by
      split
      · next e => simp [e, hi]
      · next e => exact hA _ x.property _ y.property (fun h => e (Subtype.ext h))
    rw [← hh]
    apply card_bij (fun b _ => row b)
    · intro b hb
      obtain ⟨hx,hy⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _, hx.trans hy.symm⟩
    · intro b hb c hc he
      have hx := (mem_filter.mp hb).2.1
      have hy := (mem_filter.mp hc).2.1
      exact hinj (Prod.ext he (hx.symm.trans ((congrArg x.val he).trans hy)))
    · intro i hi
      exact ⟨cell x i, mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hi).2.symm⟩, rfl⟩
  obtain ⟨σ,hσ⟩ := card_pos.mp (show 0 < A.card by omega)
  have hv := points_count hk inc ⟨σ,hσ⟩ hp hs
  have hk3 : 3 ≤ k := by
    have ha : A.card = k*(2*k-1) := by simpa using hv
    have hnk' : n = 2*k+1 := by omega
    rw [ha, hnk'] at hbad
    by_contra! h
    interval_cases k <;> norm_num at hbad
  have hrow := parallel_count hk inc row hv hs hr
  have hcol := parallel_count hk inc col hv hs hc
  have hb : Fintype.card B = (2*k+1)*(2*k-1) := by
    have ht := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := row)
      (fun _ _ => mem_univ _)
    simpa only [hrow, sum_const, card_univ, smul_eq_mul, hi] using ht
  exact ⟨hk3, hv, hb, hi, hp, hr, hc, hrow, hcol, hinj, hs⟩

/-- A zero-sum colouring of a Steiner triple system on 15 points is constant.
A nonconstant colouring would have three fibres of size five. Each fibre is
closed under completing a pair, so its 20 ordered pairs would split into
groups of six, one group per monochromatic block. -/
private theorem triple_color {P B : Type} [Fintype P] [Fintype B] [DecidableEq P]
    [DecidableEq B] (inc : P → B → Prop) [∀ x b, Decidable (inc x b)]
    (hv : Fintype.card P = 15) (hk : ∀ b, (Finset.univ.filter fun x => inc x b).card = 3)
    (hp : ∀ x y, (Finset.univ.filter fun b => inc x b ∧ inc y b).card =
      if x=y then 7 else 1)
    (c : P → ZMod 3) (hc : ∀ b, (∑ x : P, if inc x b then c x else 0) = 0) :
    ∀ x y, c x = c y := by
  let v (a : ZMod 3) (x : P) : ℕ := if c x = a then 1 else 0
  let n (a : ZMod 3) := ∑ x, v a x
  let t (a : ZMod 3) (b : B) := ∑ x : P, if inc x b then v a x else 0
  have patterns (b : B) :
      (∃ d, (∀ x, inc x b → c x = d) ∧ ∀ a, t a b = if d = a then 3 else 0) ∨
      ∀ a, t a b = 1 := by
    obtain ⟨i, j, k, hij, hik, hjk, h⟩ := Finset.card_eq_three.mp (hk b)
    have hsum := hc b
    rw [← sum_filter, h, sum_insert (by simp [hij,hik]), sum_insert (by simp [hjk]),
      sum_singleton] at hsum
    have ht (a) : t a b = v a i + (v a j + v a k) := by
      unfold t
      rw [← sum_filter, h, sum_insert (by simp [hij,hik]), sum_insert (by simp [hjk]),
        sum_singleton]
    have tri : ∀ u v w : ZMod 3, u + (v + w) = 0 → (u=v ∧ u=w) ∨
        ∀ a, (if u=a then 1 else 0 : ℕ) +
          ((if v=a then 1 else 0) + (if w=a then 1 else 0)) = 1 := by decide +kernel
    rcases tri _ _ _ hsum with ⟨hij',hik'⟩ | he
    · left
      refine ⟨c i, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ univ.filter (fun y => inc y b) := mem_filter.mpr ⟨mem_univ _,hx⟩
        rw [h] at hx'
        simp only [mem_insert, mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · rfl
        · exact hij'.symm
        · exact hik'.symm
      · intro a
        rw [ht]
        by_cases ha : c i = a <;> simp [v, ← hij', ← hik', ha]
    · right
      intro a
      rw [ht]
      exact he a
  -- Sum the counts on the seven blocks through a fixed point.
  have around (a : ZMod 3) (x : P) :
      (∑ b, if inc x b then t a b else 0) = n a + 6 * v a x := by
    calc
      _ = ∑ y, ∑ b, if inc x b ∧ inc y b then v a y else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        by_cases h : inc x b <;> simp [t,h]
      _ = ∑ y, (v a y + if x = y then 6 * v a y else 0) := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, hp]
        split <;> omega
      _ = _ := by simp [sum_add_distrib, n]
  have equal (x : P) {a d : ZMod 3} (ha : c x ≠ a) (hd : c x ≠ d) : n a = n d := by
    have h : (∑ b, if inc x b then t a b else 0) =
        ∑ b, if inc x b then t d b else 0 := by
      refine sum_congr rfl fun b _ => ?_
      by_cases hxb : inc x b
      · rw [if_pos hxb, if_pos hxb]
        rcases patterns b with ⟨e, he, ht⟩ | ht
        · rw [ht, ht, ← he x hxb, if_neg ha, if_neg hd]
        · rw [ht,ht]
      · simp [hxb]
    simpa [around, v, ha, hd] using h
  intro x y
  by_contra hxy
  let e := -(c x + c y)
  have he : c x ≠ e ∧ c y ≠ e := by
    exact (show ∀ u v : ZMod 3, u ≠ v → u ≠ -(u + v) ∧ v ≠ -(u + v) by
      decide +kernel) _ _ hxy
  have hn (a : ZMod 3) : n a = n e := by
    by_cases h : c x = a
    · exact equal y (fun ha => hxy (h.trans ha.symm)) he.2
    · exact equal x h he.1
  have h5 : n e = 5 := by
    have htotal : ∑ a, n a = 15 := by
      unfold n
      rw [sum_comm]
      simp [v,hv]
    rw [sum_congr rfl (fun a _ => hn a), sum_const, card_univ, ZMod.card, smul_eq_mul] at htotal
    omega
  have weighted (f : B → ℕ) :
      (∑ b, t e b * f b) = ∑ z : P, v e z * ∑ b, if inc z b then f b else 0 := by
    unfold t
    simp only [sum_mul, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [sum_comm]
  have first : (∑ b, t e b) = 35 := by
    have h7 (z : P) : (∑ b, if inc z b then 1 else 0 : ℕ) = 7 := by
      simpa using hp z z
    have h := weighted (fun _ => 1)
    simp only [h7, mul_one, ← sum_mul] at h
    change (∑ b, t e b) = n e * 7 at h
    omega
  have second : (∑ b, t e b * t e b) = 55 := by
    rw [weighted]
    have h (z : P) : v e z * (∑ b, if inc z b then t e b else 0) = v e z * 11 := by
      rw [around, h5]
      by_cases hz : c z = e <;> simp [v,hz]
    simp only [h, ← sum_mul]
    change n e * 11 = 55
    omega
  have local_eq (b : B) : t e b * t e b = t e b + 6 * (if t e b = 3 then 1 else 0) := by
    rcases patterns b with ⟨d, _, ht⟩ | ht
    · rw [ht]
      split <;> decide
    · rw [ht]
      decide
  simp only [local_eq, sum_add_distrib, ← mul_sum, first] at second
  omega

section
open Matrix Module

private lemma rank_add_bound {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (M N : Matrix I J K) : (M+N).rank ≤ M.rank + N.rank := by
  have h : (M+N).mulVecLin.range ≤ M.mulVecLin.range ⊔ N.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨M.mulVecLin x,⟨x,rfl⟩, N.mulVecLin x,⟨x,rfl⟩,
      by simp⟩
  apply (Submodule.finrank_mono h).trans
  exact le_of_le_of_eq (Nat.le_add_right _ _)
    (Submodule.finrank_sup_add_finrank_inf_eq M.mulVecLin.range N.mulVecLin.range)

private lemma zero_gram_range {K I J B : Type} [Field K] [Fintype B] [Fintype J]
    {M : Matrix I B K} {N : Matrix J B K} (h : M * Nᵀ = 0) :
    Nᵀ.mulVecLin.range ≤ M.mulVecLin.ker := by
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]

private lemma restricted_gram {K I B : Type} [Field K] [Fintype B] [Fintype I]
    (M : Matrix I B K) (U : Submodule K (B → K)) (h : Mᵀ.mulVecLin.range ≤ U) :
    (M * Mᵀ).rank + finrank K ↥(U ⊓ M.mulVecLin.ker) ≤ finrank K U := by
  have he := (M.mulVecLin.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq U (M.mulVecLin.comp U.subtype).ker,
    LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype] at he
  rw [← he]
  apply Nat.add_le_add_right
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_mono (Submodule.map_mono h)

/-- The isotropic space of point differences counts twice. Remove the first
resolution as a nonsingular summand, then count the Gram rank of the second. -/
private lemma orthogonal_ranks {K P I B : Type} [Field K] [Fintype P]
    [Fintype B] [Fintype I] [DecidableEq I] (A : Matrix P B K) (R D : Matrix I B K)
    (ha : A * Aᵀ = 0) (har : A * Rᵀ = 0) (had : A * Dᵀ = 0)
    (hr : R * Rᵀ = -1) (hrd : R * Dᵀ = 0) :
    2*A.rank + Fintype.card I + (D * Dᵀ).rank ≤ Fintype.card B := by
  have h₀ : A.rank + finrank K A.mulVecLin.ker = Fintype.card B := by
    rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  have h₁ := restricted_gram R _ (zero_gram_range har)
  have h₂ := restricted_gram D _ (le_inf (zero_gram_range had) (zero_gram_range hrd))
  have hra : R * Aᵀ = 0 := by simpa using congrArg Matrix.transpose har
  have hda : D * Aᵀ = 0 := by simpa using congrArg Matrix.transpose had
  have h₃ := Submodule.finrank_mono (le_inf
    (le_inf (zero_gram_range ha) (zero_gram_range hra)) (zero_gram_range hda))
  change Aᵀ.rank ≤ _ at h₃
  rw [Matrix.rank_transpose] at h₃
  have h₄ : Fintype.card I ≤ (R * Rᵀ).rank := by
    rw [hr]
    have h := Matrix.rank_mul_le_left (-1 : Matrix I I K) (-1 : Matrix I I K)
    simpa using h
  omega

/-- Basis columns must cover every row with a nonzero diagonal entry. -/
private lemma sparse_rank {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [DecidableEq K] (M : Matrix I I K) (hd : ∀ i, M i i ≠ 0)
    (hs : ∀ j, (univ.filter fun i => M i j ≠ 0).card ≤ 3) :
    Fintype.card I ≤ 3*M.rank := by
  obtain ⟨κ, a, hai, hspan, hli⟩ := exists_linearIndependent' K M.col
  let : Fintype κ := Fintype.ofInjective a hai
  have he : M.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let S := fun j : κ => univ.filter fun i => M i (a j) ≠ 0
  have hall : univ ⊆ univ.biUnion S := by
    intro i _
    by_contra hn
    have hzero : Submodule.span K (Set.range M.col) ≤
        LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K) := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      change M i (a j) = 0
      by_contra h
      exact hn (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have hz := hzero (Submodule.subset_span (show M.col i ∈ Set.range M.col from ⟨i,rfl⟩))
    exact hd i hz
  rw [he, ← card_univ]
  apply (card_le_card hall).trans
  apply card_biUnion_le.trans
  simpa [mul_comm] using (sum_le_sum (s := univ) (fun j _ => hs (a j)))

private lemma indicator_gram {P Q B : Type} [Fintype B] (K : Type) [Field K]
    (h : P → B → Prop) [∀ i b, Decidable (h i b)]
    (g : Q → B → Prop) [∀ j b, Decidable (g j b)] (i : P) (j : Q) :
    ((Matrix.of fun i b => if h i b then (1:K) else 0) *
      (Matrix.of fun j b => if g j b then (1:K) else 0)ᵀ) i j =
      ((univ.filter fun b => h i b ∧ g j b).card : K) := by
  rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro b _
  by_cases hh : h i b <;> by_cases hg : g j b <;> simp [hh,hg]

/-- Every column of the hole matrix has two ones. The corresponding column of
its Gram matrix minus the identity has support at most three and diagonal one. -/
private lemma holes_rank {K I : Type} [Field K] [Fintype I] [DecidableEq I] [DecidableEq K]
    (H : I → I → Prop) [∀ i j, Decidable (H i j)]
    (hr : ∀ i, (univ.filter fun j => H i j).card = 2)
    (hc : ∀ j, (univ.filter fun i => H i j).card = 2)
    (E : Matrix I I K) (he : ∀ i j, E i j = if H i j then 1 else 0) :
    Fintype.card I ≤ 3*(Eᵀ*E-1).rank := by
  apply sparse_rank
  · intro j
    have heq : Eᵀ = Matrix.of fun i j => if H j i then (1:K) else 0 := by
      ext i j
      exact he j i
    have h := indicator_gram K (fun i j => H j i) (fun i j => H j i) j j
    rw [← heq, Matrix.transpose_transpose] at h
    simp [h, hc, show (2:K)-1=1 by ring]
  intro j
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp (hc j)
  let S := fun a => univ.filter (H a)
  have ha : j ∈ S a := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp
    (show a ∈ univ.filter (fun i => H i j) by rw [hab]; simp)).2⟩
  have hb : j ∈ S b := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp
    (show b ∈ univ.filter (fun i => H i j) by rw [hab]; simp)).2⟩
  have hcard : (S a ∪ S b).card ≤ 3 := by
    have hpos := card_pos.mpr (show (S a ∩ S b).Nonempty from ⟨j,mem_inter.mpr ⟨ha,hb⟩⟩)
    have hu := card_union_add_card_inter (S a) (S b)
    have hsa : (S a).card = 2 := hr a
    have hsb : (S b).card = 2 := hr b
    omega
  apply le_trans (card_le_card ?_) hcard
  intro i hi
  by_cases hij : i = j
  · subst i
    exact mem_union_left _ ha
  by_contra hn
  apply (mem_filter.mp hi).2
  rw [Matrix.sub_apply, Matrix.one_apply, if_neg hij, sub_zero, Matrix.mul_apply]
  apply sum_eq_zero
  intro c _
  rw [Matrix.transpose_apply, he, he]
  by_cases hcj : H c j
  · have hcab : c ∈ ({a,b} : Finset I) := by
      rw [← hab]
      exact mem_filter.mpr ⟨mem_univ _,hcj⟩
    have hci : ¬ H c i := by
      intro hi
      have hm : i ∈ S c := mem_filter.mpr ⟨mem_univ _,hi⟩
      rcases mem_insert.mp hcab with h|h
      · exact hn (mem_union_left _ (h ▸ hm))
      · exact hn (mem_union_right _ ((mem_singleton.mp h) ▸ hm))
    rw [if_neg hci, zero_mul]
  · rw [if_neg hcj, mul_zero]

private lemma subtract_row {K P B Q : Type} [Field K] [Fintype B]
    (N : Matrix P B K) (U : Matrix P B K) (x₀ : P) (hu : ∀ i j, U i j = N x₀ j)
    (M : Matrix Q B K) (h : ∀ i j, (N*Mᵀ) i j = 1) :
    (N-U)*Mᵀ = 0 := by
  ext i j
  have he : (U*Mᵀ) i j = (N*Mᵀ) x₀ j := by simp only [Matrix.mul_apply, hu]
  rw [Matrix.sub_mul, Matrix.sub_apply, he, h, h, sub_self, Matrix.zero_apply]

/-- Centre the point rows, and clear the cross term between the two
resolutions by adding the row projection to the column matrix. -/
private lemma resolution_ranks {K P B I : Type} [Field K] [Fintype P]
    [Fintype B] [Fintype I] [DecidableEq I] (x₀ : P) (N : Matrix P B K)
    (R C : Matrix I B K) (hn : ∀ x y, (N*Nᵀ) x y = 1)
    (hnr : ∀ x i, (N*Rᵀ) x i = 1) (hnc : ∀ x i, (N*Cᵀ) x i = 1)
    (hr : R * Rᵀ = -1) (hc : C * Cᵀ = -1) :
    2*N.rank + Fintype.card I + ((R*Cᵀ)ᵀ*(R*Cᵀ)-1).rank ≤ Fintype.card B + 2 := by
  let U := Matrix.vecMulVec (fun _ : P => (1:K)) (N x₀)
  have hu (i j) : U i j = N x₀ j := one_mul _
  have bound : N.rank ≤ (N-U).rank + 1 := by
    have hh := rank_add_bound (N-U) U
    rw [sub_add_cancel] at hh
    exact hh.trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _)
  let A := N-U
  have han : A*Nᵀ = 0 := subtract_row N U x₀ hu N hn
  have har : A*Rᵀ = 0 := subtract_row N U x₀ hu R hnr
  have hac : A*Cᵀ = 0 := subtract_row N U x₀ hu C hnc
  have hau : A*Uᵀ = 0 := by
    ext x y
    have he : (A*Uᵀ) x y = (A*Nᵀ) x x₀ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hu]
    rw [he, han, Matrix.zero_apply, Matrix.zero_apply]
  have ha : A*Aᵀ = 0 := by
    change A*(N-U)ᵀ = 0
    rw [Matrix.transpose_sub, Matrix.mul_sub, han, hau, sub_zero]
  let X := R*Cᵀ
  let D := C + Xᵀ*R
  have dt : Dᵀ = Cᵀ + Rᵀ*X := by simp [D]
  have had : A*Dᵀ = 0 := by
    rw [dt, Matrix.mul_add, ← Matrix.mul_assoc, har, hac, Matrix.zero_mul, zero_add]
  have hrd : R*Dᵀ = 0 := by
    rw [dt, Matrix.mul_add, ← Matrix.mul_assoc, hr, Matrix.neg_mul, Matrix.one_mul]
    exact add_neg_cancel X
  have hdd : D*Dᵀ = Xᵀ*X-1 := by
    calc D*Dᵀ = C*Dᵀ + Xᵀ*(R*Dᵀ) := by
                        rw [← Matrix.mul_assoc, ← Matrix.add_mul]
         _ = Xᵀ*X-1 := by
                        rw [hrd, Matrix.mul_zero, add_zero, dt, Matrix.mul_add, hc,
                          ← Matrix.mul_assoc, show C*Rᵀ = Xᵀ by simp [X], sub_eq_add_neg, add_comm]
  have hh := orthogonal_ranks A R D ha har had hr hrd
  rw [hdd] at hh
  change N.rank ≤ A.rank + 1 at bound
  change 2*N.rank + Fintype.card I + (Xᵀ*X-1).rank ≤ Fintype.card B + 2
  omega

/-- Over characteristic dividing k, (J-E)ᵀ(J-E) = EᵀE - 3J
for the hole incidence E. The correction vanishes in characteristic three. -/
private lemma cross_rank {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (hn : (Fintype.card I : ZMod p) = 1)
    (H : I → I → Prop) [∀ i j, Decidable (H i j)]
    (hr : ∀ i, (univ.filter fun j => H i j).card = 2)
    (hc : ∀ j, (univ.filter fun i => H i j).card = 2)
    (X : Matrix I I (ZMod p)) (hx : ∀ i j, X i j = 1 - if H i j then 1 else 0) :
    Fintype.card I ≤ 3*(Xᵀ*X-1).rank + (if p=3 then 0 else 3) := by
  let E := Matrix.of fun i j => if H i j then (1:ZMod p) else 0
  have he (j : I) : ∑ i, E i j = 2 := by
    change (∑ i, if H i j then (1:ZMod p) else 0) = 2
    rw [← sum_filter, sum_const, hc]
    simp
  have hxe (i j) : X i j = 1 - E i j := hx i j
  let U := Matrix.vecMulVec (fun _ : I => (3:ZMod p)) (fun _ : I => (1:ZMod p))
  have hg : Eᵀ*E-1 = (Xᵀ*X-1) + U := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, hxe,
      show ∀ a b : ZMod p, (1-a)*(1-b) = a*b+1-a-b by intros; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, he, Finset.sum_const,
      card_univ, nsmul_eq_mul, hn, U, Matrix.vecMulVec_apply]
    ring
  have h := holes_rank H hr hc E (fun _ _ => rfl)
  rw [hg] at h
  have hbound := rank_add_bound (Xᵀ*X-1) U
  have hu : U.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  split
  · next hp =>
      have hz : (3:ZMod p) = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff 3 p).mpr (show p ∣ 3 by rw [hp])
      have hu0 : U = 0 := by ext; simp [U,Matrix.vecMulVec_apply,hz]
      rw [hu0, add_zero] at h
      omega
  · omega

private lemma class_gram {B I : Type} [Fintype B] [DecidableEq I] {k p : ℕ}
    [Fact p.Prime] (hk : 3 ≤ k) (hkp : (k : ZMod p) = 0)
    (r : B → I) (hr : ∀ i, (univ.filter fun b => r b = i).card = 2*k-1)
    (R : Matrix I B (ZMod p)) (he : ∀ i b, R i b = if r b = i then 1 else 0) :
    R * Rᵀ = -1 := by
  ext i j
  have h := indicator_gram (ZMod p) (fun i b => r b = i) (fun i b => r b = i) i j
  rw [← show R = Matrix.of (fun i b => if r b = i then (1:ZMod p) else 0)
    from Matrix.ext_iff.mp he] at h
  rw [h, Matrix.neg_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [hr, Nat.cast_sub (show 1 ≤ 2*k by omega), hkp]
  · have hempty : (univ.filter fun b => r b = i ∧ r b = j) = ∅ := by
      exact filter_eq_empty_iff.mpr fun _ _ h => hij (h.1.symm.trans h.2)
    simp [hempty,hij]

private lemma occupied_gram {B I K : Type} [Field K] [Fintype B] [DecidableEq B]
    [DecidableEq I] (row col : B → I) (hinj : Function.Injective fun b => (row b,col b))
    (i j : I) :
    ((Matrix.of fun i b => if row b = i then (1:K) else 0) *
      (Matrix.of fun j b => if col b = j then (1:K) else 0)ᵀ) i j =
      1 - (if ¬ ∃ b, row b = i ∧ col b = j then 1 else 0) := by
  rw [indicator_gram K (fun i b => row b = i) (fun j b => col b = j) i j]
  by_cases h : ∃ b, row b = i ∧ col b = j
  · rw [if_neg (not_not.mpr h)]
    obtain ⟨b,hb,hb'⟩ := h
    have he : (univ.filter fun c => row c = i ∧ col c = j) = {b} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hc => hinj (Prod.ext (hc.1.trans hb.symm) (hc.2.trans hb'.symm)),
        fun hc => hc ▸ ⟨hb,hb'⟩⟩
    rw [he, card_singleton, Nat.cast_one, sub_zero]
  · have he : (univ.filter fun c => row c = i ∧ col c = j) = ∅ :=
      filter_eq_empty_iff.mpr fun c _ hc => h ⟨c,hc⟩
    rw [he, card_empty, Nat.cast_zero, if_pos h, sub_self]

/-- For every prime p dividing k the space of point colourings over the
prime field whose sum on every block is zero has large dimension. -/
theorem rank_obstruction {P B I : Type} [Fintype P] [Fintype B] [Fintype I]
    [DecidableEq P] [DecidableEq B] [DecidableEq I] {k p : ℕ} (hk : 3 ≤ k)
    [Fact p.Prime] (hpk : p ∣ k) (inc : P → B → Prop) [∀ x b, Decidable (inc x b)]
    (row col : B → I) (hv : Fintype.card P = k*(2*k-1))
    (hb : Fintype.card B = (2*k+1)*(2*k-1)) (hi : Fintype.card I = 2*k+1)
    (hp : ∀ x y, (univ.filter fun b => inc x b ∧ inc y b).card = if x=y then 2*k+1 else 1)
    (hr : ∀ x i, (univ.filter fun b => inc x b ∧ row b = i).card = 1)
    (hc : ∀ x i, (univ.filter fun b => inc x b ∧ col b = i).card = 1)
    (hrow : ∀ i, (univ.filter fun b => row b = i).card = 2*k-1)
    (hcol : ∀ i, (univ.filter fun b => col b = i).card = 2*k-1)
    (hinj : Function.Injective fun b => (row b,col b)) :
    2*k+1 ≤ 6 * Module.finrank (ZMod p) (LinearMap.ker
      (Matrix.mulVecLin (Matrix.of fun b x => if inc x b then (1:ZMod p) else 0))) +
        (if p=3 then 0 else 3) := by
  have hkp : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
  have hn : (Fintype.card I : ZMod p) = 1 := by simp [hi,hkp]
  obtain ⟨x₀⟩ : Nonempty P := Fintype.card_pos_iff.mp (by
    rw [hv]
    exact Nat.mul_pos (by omega) (by omega))
  let N := Matrix.of fun x b => if inc x b then (1:ZMod p) else 0
  let R := Matrix.of fun i b => if row b = i then (1:ZMod p) else 0
  let C := Matrix.of fun i b => if col b = i then (1:ZMod p) else 0
  have hnn (x y) : (N*Nᵀ) x y = 1 := by
    have h := indicator_gram (ZMod p) inc inc x y
    rw [hp] at h
    split at h <;> simpa [N,hkp] using h
  have hnr (x i) : (N*Rᵀ) x i = 1 := by
    have h := indicator_gram (ZMod p) inc (fun i b => row b = i) x i
    rw [hr] at h
    simpa [N,R] using h
  have hnc (x i) : (N*Cᵀ) x i = 1 := by
    have h := indicator_gram (ZMod p) inc (fun i b => col b = i) x i
    rw [hc] at h
    simpa [N,C] using h
  have hres := resolution_ranks x₀ N R C hnn hnr hnc
    (class_gram hk hkp row hrow R (fun _ _ => rfl))
    (class_gram hk hkp col hcol C (fun _ _ => rfl))
  have hcross := cross_rank hn (fun i j => ¬ ∃ b, row b = i ∧ col b = j)
    (row_holes hk row col hi hrow hinj) (col_holes hk row col hi hcol hinj)
    (R*Cᵀ) (occupied_gram row col hinj)
  have hnull : N.rank + finrank (ZMod p) Nᵀ.mulVecLin.ker = Fintype.card P := by
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_pi]
  have hsize : Fintype.card B + 2 = 2*Fintype.card P + Fintype.card I := by
    rw [hb,hv,hi]
    have hsub : 2*k-1 + 1 = 2*k := Nat.sub_add_cancel (by omega)
    nlinarith
  change 2*k+1 ≤ 6 * finrank (ZMod p) Nᵀ.mulVecLin.ker + (if p=3 then 0 else 3)
  omega

/-- A nullity of at least two yields a nonconstant block-zero colouring. -/
theorem nonconstant_color {P B : Type} [Fintype P] [Fintype B] [DecidableEq P]
    [DecidableEq B] (p : ℕ) [Fact p.Prime] (inc : P → B → Prop)
    [∀ x b, Decidable (inc x b)] (h : 2 ≤ Module.finrank (ZMod p)
      (LinearMap.ker (Matrix.mulVecLin (Matrix.of fun b x =>
        if inc x b then (1:ZMod p) else 0)))) :
    ∃ c : P → ZMod p, (∀ b, (∑ x : P, if inc x b then c x else 0) = 0) ∧
      ∃ x y, c x ≠ c y := by
  let M := Matrix.of fun b x => if inc x b then (1:ZMod p) else 0
  change 2 ≤ finrank (ZMod p) M.mulVecLin.ker at h
  have hp : Nonempty P := Fintype.card_pos_iff.mp (by
    have hu := M.mulVecLin.ker.finrank_le
    rw [finrank_pi] at hu
    omega)
  obtain ⟨x₀⟩ := hp
  by_contra hn
  have hsub : M.mulVecLin.ker ≤ Submodule.span (ZMod p) {fun _ : P => (1:ZMod p)} := by
    intro c hc
    have hz (b : B) : (∑ x : P, if inc x b then c x else 0) = 0 := by
      simpa [M, Matrix.mulVec, dotProduct] using congrFun (LinearMap.mem_ker.mp hc) b
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c x₀, ?_⟩
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact Classical.byContradiction fun hx => hn ⟨c,hz,x₀,x,hx⟩
  have hf := Submodule.finrank_mono hsub
  have hne : (fun _ : P => (1:ZMod p)) ≠ 0 := fun h₀ => one_ne_zero (congrFun h₀ x₀)
  rw [finrank_span_singleton hne] at hf
  omega

end

theorem main : H1 → H2 → OMA.R_arxiv_2611_17855_R1_H2_R2.H2 := by
  intro even odd n k hn hnk A hA hU
  by_contra! hbad
  obtain ⟨hk,hv,hb,hi,hp,hr,hc,hrow,hcol,hinj,hs⟩ := array_to_design hn hnk A hA hU hbad
  let B := {z : Fin n × Fin n // ∃ σ ∈ A, σ z.1 = z.2}
  let inc (x : A) (b : B) := x.val b.val.1 = b.val.2
  let row (b : B) := b.val.1
  let col (b : B) := b.val.2
  have ranktest : ∀ (p : ℕ) [Fact p.Prime], p ∣ k →
      2*k+1 ≤ 6 * Module.finrank (ZMod p)
        (LinearMap.ker (Matrix.mulVecLin (Matrix.of fun b x =>
          if inc x b then (1:ZMod p) else 0))) + (if p=3 then 0 else 3) := by
    intro p _ hd
    exact rank_obstruction hk hd inc row col hv hb hi hp hr hc hrow hcol hinj
  have hk4 : 4 ≤ k := by
    by_contra! h
    obtain rfl : k = 3 := by omega
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have ht := ranktest 3 (dvd_refl _)
    rw [if_pos rfl] at ht
    obtain ⟨c,zero,x,y,diff⟩ := nonconstant_color 3 inc (by omega)
    exact diff (triple_color inc hv hs hp c zero x y)
  have he : n=2*k+1 := by omega
  rcases Nat.even_or_odd k with heven|hodd
  · exact even n k he hk4 heven A B inc row col hv hb hp hr hc hrow hcol hinj hs ranktest
  · exact odd n k he hk4 hodd A B inc row col hv hb hp hr hc hrow hcol hinj hs ranktest

theorem design_iff : OMA.R_arxiv_2611_17855_R1_H2_R2.H2 ↔ H1 ∧ H2 :=
  ⟨fun h => ⟨no_even_design h,no_odd_design h⟩,fun h => main h.1 h.2⟩

end OMA.R_arxiv_2611_17855_R1_H2_R2_H2_R1
