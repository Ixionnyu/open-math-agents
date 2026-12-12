import OMAReductions.R_arxiv_2506_00360_R3
import Mathlib

/-!
# Uniform permutation codes and transpositions with the identity

Teng Fang and Binzhou Xia, *Tiling the symmetric group by transpositions*,
https://arxiv.org/pdf/2506.00360#page=3, Theorem 1.4 and Corollary 1.5.
For the tile containing the identity, the content threshold is nonnegative.
Rows here start at zero and the criterion uses twice the content.

We give an elementary proof by sums of squares on permutations. Every
candidate code must have exact counts on all the specified cosets of row
stabilizers. Using the almost rectangular rows in Corollary 3.4 (page 9) excludes
all degrees having an index prime p with n ≤ (p - 1)². We also exclude
the small powers of two explicitly. The remaining two problems ask for
exclusions by forbidden differences in the power-of-two and odd-factor
cases respectively.
-/

namespace OMA.R_arxiv_2506_00360_R3_H2_R1

open OMA.S_arxiv_2506_00360 Finset Equiv Equiv.Perm

variable {n m : ℕ}

/-- A row of interchangeable points plus one external point.
The star sum is invariant under every exchange with that point. -/
private lemma star_bound (f : SymmetricGroup n → ℤ)
    (x : Fin n) (S : Finset (Fin n)) (hx : x ∉ S)
    (hi : ∀ a ∈ S, ∀ b ∈ S, ∀ g, f (g * swap a b) = f g) :
    0 ≤ (∑ g, f g ^ 2) + ∑ y ∈ S, ∑ g, f g * f (g * swap x y) := by
  let L (g : SymmetricGroup n) := f g + ∑ z ∈ S, f (g * swap x z)
  have he (y) (hy : y ∈ S) (g : SymmetricGroup n) :
      L (g * swap x y) = L g := by
    have hxy : x ≠ y := by rintro rfl; exact hx hy
    have hsum : ∑ z ∈ S.erase y, f (g * swap x y * swap x z) =
        ∑ z ∈ S.erase y, f (g * swap x z) := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨hzy, hz⟩ := mem_erase.mp hz
      have hzx : z ≠ x := by rintro rfl; exact hx hz
      rw [mul_assoc, swap_mul_eq_mul_swap, swap_inv, swap_apply_left,
        swap_apply_of_ne_of_ne hxy.symm hzy.symm, ← mul_assoc, hi z hz y hy]
    unfold L
    rw [← add_sum_erase S _ hy, ← add_sum_erase S (fun z => f (g * swap x z)) hy,
      hsum, mul_assoc, swap_mul_self, mul_one]
    abel
  have ha (y) (hy : y ∈ S) :
      ∑ g, f (g * swap x y) * L g = ∑ g, f g * L g := by
    simpa only [Equiv.coe_mulRight, he y hy] using
      Equiv.sum_comp (Equiv.mulRight (swap x y)) (fun g => f g * L g)
  have hsq : ∑ g, L g ^ 2 = (1 + S.card : ℤ) * ∑ g, f g * L g := by
    calc
      _ = ∑ g, (f g * L g + ∑ y ∈ S, f (g * swap x y) * L g) := by
        refine sum_congr rfl fun g _ => ?_
        rw [← sum_mul, ← add_mul, sq]
      _ = _ := by
        rw [sum_add_distrib, sum_comm (t := S), sum_congr rfl ha, sum_const,
          nsmul_eq_mul, add_mul, one_mul]
  have h0 := (mul_nonneg_iff_of_pos_left (show 0 < (1 + S.card : ℤ) by positivity)).mp
    (hsq ▸ (sum_nonneg (s := univ) (fun g _ => sq_nonneg (L g))))
  unfold L at h0
  simp only [mul_add, ← sq, mul_sum, sum_add_distrib] at h0
  rwa [sum_comm (s := S)]

/-- The diagonal gives n copies of the identity. All other fibers
of the ordered swap map have size two. -/
private lemma ordered_swaps (T : Finset (SymmetricGroup n))
    (hT : ∀ t, t ∈ T ↔ t = 1 ∨ t ∈ transpositions n) (A : SymmetricGroup n → ℤ) :
    (∑ x, ∑ y, A (swap x y)) = (n - 2 : ℤ) * A 1 + 2 * ∑ t ∈ T, A t := by
  let s (p : Fin n × Fin n) := swap p.1 p.2
  have hm (p) (_ : p ∈ univ) : s p ∈ T := by
    by_cases h : p.1 = p.2
    · exact (hT _).mpr (.inl (swap_eq_one_iff.mpr h))
    · exact (hT _).mpr (.inr ⟨_, _, h, rfl⟩)
  have hc (t) (ht : t ∈ T) :
      ∑ p ∈ univ.filter (fun p => s p = t), A (s p) =
        2 * A t + if t = 1 then (n - 2 : ℤ) * A 1 else 0 := by
    by_cases ht1 : t = 1
    · subst t
      rw [sum_filter, Fintype.sum_prod_type, if_pos rfl]
      simp only [s, swap_eq_one_iff, sum_ite_eq, mem_univ, if_true,
        swap_self, Equiv.Perm.one_def.symm, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    obtain ⟨x, y, hxy, rfl⟩ := ((hT _).mp ht).resolve_left ht1
    have hu : univ.filter (fun p => s p = swap x y) = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, s, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · intro e
        have hx := (swap_apply_ne_self_iff.mpr ⟨hxy, Or.inl rfl⟩ :
          swap x y x ≠ x)
        have hy := (swap_apply_ne_self_iff.mpr ⟨hxy, Or.inr rfl⟩ :
          swap x y y ≠ y)
        rw [← e, swap_apply_ne_self_iff] at hx hy
        grind
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact swap_comm _ _
    rw [hu, sum_insert (by simp [hxy]), sum_singleton, if_neg ht1]
    simp only [s, swap_comm y x, two_mul, add_zero]
  have hi : (1 : SymmetricGroup n) ∈ T := (hT 1).mpr (Or.inl rfl)
  rw [← Fintype.sum_prod_type (fun p => A (s p)),
    ← sum_fiberwise_of_maps_to hm (fun p => A (s p)), sum_congr rfl hc,
    sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos hi, add_comm]

/-- The nonnegative content condition forces the kernel on row-invariant
functions to vanish. -/
private lemma rigidity (T : Finset (SymmetricGroup n))
    (hT : ∀ t, t ∈ T ↔ t = 1 ∨ t ∈ transpositions n)
    (c : Fin n → Fin m)
    (hc : let d (i : Fin m) : ℤ := (univ.filter (fun x => c x = i)).card
          (n : ℤ) ≤ ∑ i, d i * (d i - 2 * i.val))
    (f : SymmetricGroup n → ℤ)
    (hi : ∀ x y, c x = c y → ∀ g, f (g * swap x y) = f g)
    (hk : ∀ g, ∑ t ∈ T, f (g * t) = 0) : ∀ g, f g = 0 := by
  let S (i) := univ.filter (fun x => c x = i)
  let d (i) := ((S i).card : ℤ)
  let Z := ∑ g, f g ^ 2
  let A (t) := ∑ g, f g * f (g * t)
  let E (x y) := A (swap x y)
  let B (x y) := if c y < c x then E x y else 0
  have h0 : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hone : A 1 = Z := by simp [A, Z, sq]
  have hsum : ∑ t ∈ T, A t = 0 := by
    unfold A
    rw [sum_comm]
    simp only [← mul_sum, hk, mul_zero, sum_const_zero]
  have hs : ∑ x, ∑ y, E x y = (n - 2 : ℤ) * Z := by
    simpa only [hone, hsum, mul_zero, add_zero] using ordered_swaps T hT A
  have he (x y) :
      E x y = (if c y = c x then Z else 0) + B x y + B y x := by
    unfold B
    rcases lt_trichotomy (c y) (c x) with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · have h' : E x y = Z := by simp [E, A, Z, hi x y h.symm, sq]
      simp [h, h']
    · have h' : E y x = E x y := by unfold E; rw [swap_comm]
      simp [h, h.ne', not_lt_of_ge h.le, h']
  have hb (x) : -((c x).val : ℤ) * Z ≤ ∑ y, B x y := by
    have hu : ∑ y, B x y = ∑ j ∈ Iio (c x), ∑ y ∈ S j, E x y := by
      unfold B S
      simp only [sum_filter]
      rw [sum_comm (s := Iio (c x))]
      simp
    rw [hu]
    have hb' (j) (hj : j ∈ Iio (c x)) : -Z ≤ ∑ y ∈ S j, E x y := by
      apply neg_le_iff_add_nonneg'.mpr
      apply star_bound f x (S j)
      · simp [S, (mem_Iio.mp hj).ne']
      · intro a ha b hb
        exact hi a b (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm)
    have h' := sum_le_sum hb'
    simpa [Fin.card_Iio] using h'
  have hu : ∑ x, ∑ y, E x y =
      ∑ x, (d (c x) * Z + 2 * ∑ y, B x y) := by
    have hd (x) : ∑ y, (if c y = c x then Z else 0) = d (c x) * Z := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp only [he, sum_add_distrib, hd, ← mul_sum]
    rw [sum_comm (f := fun x y => B y x)]
    ring
  have hl : (∑ i, d i * (d i - 2 * i.val)) * Z ≤ ∑ x, ∑ y, E x y := by
    rw [hu, ← sum_fiberwise univ c (fun x => d (c x) * Z + 2 * ∑ y, B x y), sum_mul]
    refine sum_le_sum fun i _ => ?_
    have ht : d i * (d i - 2 * i.val) * Z = ∑ _x ∈ S i, (d i - 2 * i.val) * Z := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    rw [ht]
    refine sum_le_sum fun x hx => ?_
    have hx' := (mem_filter.mp hx).2
    have hx'' := hb x
    rw [hx'] at hx'' ⊢
    linarith
  have hle := (mul_le_mul_of_nonneg_right hc h0).trans (hl.trans hs.le)
  have hz : Z = 0 := by linarith
  intro g
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun x _ => sq_nonneg (f x))).mp hz g (mem_univ _))

/-- Restricting to the rows identifies the stabilizer with independent
permutations of the fibers. -/
private lemma row_card (c : Fin n → Fin m) :
    (univ.filter (fun h : SymmetricGroup n => ∀ x, c (h x) = c x)).card =
      ∏ i, (univ.filter (fun x => c x = i)).card.factorial := by
  let H := {h : SymmetricGroup n // ∀ x, c (h x) = c x}
  let r (h : H) (i : Fin m) := h.val.subtypePerm (p := fun x => c x = i)
    (fun x => by rw [h.property x])
  have hr : Function.Bijective r := by
    constructor
    · intro a b hab
      apply Subtype.ext
      refine Perm.ext fun x => ?_
      exact congrArg Subtype.val
        (DFunLike.congr_fun (congrFun hab (c x)) ⟨x, rfl⟩)
    · intro p
      let g := (sigmaFiberEquiv c).permCongr (Perm.sigmaCongrRight p)
      have hg (x) : c (g x) = c x := (p (c x) ⟨x, rfl⟩).property
      refine ⟨⟨g, hg⟩, ?_⟩
      funext i
      ext ⟨x, hx⟩
      subst i
      rfl
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.ofBijective r hr),
    Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_subtype]

private lemma tile_sq (T : Finset (SymmetricGroup n))
    (hT : ∀ t, t ∈ T ↔ t = 1 ∨ t ∈ transpositions n) {t} (ht : t ∈ T) :
    t * t = 1 := by
  rcases (hT _).mp ht with rfl | ⟨x, y, _, rfl⟩ <;> simp

private lemma tile_conj (T : Finset (SymmetricGroup n))
    (hT : ∀ t, t ∈ T ↔ t = 1 ∨ t ∈ transpositions n)
    (g : SymmetricGroup n) {t} (ht : t ∈ T) :
    g * t * g⁻¹ ∈ T := by
  apply (hT _).mpr
  rcases (hT _).mp ht with rfl | ⟨x, y, hxy, rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨_, _, g.injective.ne hxy, swap_apply_apply g x y⟩

private lemma cover (T Y : Finset (SymmetricGroup n))
    (hT : ∀ t, t ∈ T ↔ t = 1 ∨ t ∈ transpositions n)
    (ht : ∀ g, ∃! p : SymmetricGroup n × SymmetricGroup n,
      p.1 ∈ T ∧ p.2 ∈ Y ∧ p.1 * p.2 = g)
    (g h : SymmetricGroup n) :
    ∑ t ∈ T, (if g * t * h ∈ Y then (1 : ℤ) else 0) = 1 := by
  obtain ⟨⟨a, y⟩, ⟨ha, hy, e⟩, hu⟩ := ht (g * h)
  let t := g⁻¹ * a * g
  have ht' : t ∈ T := by simpa [t] using tile_conj T hT g⁻¹ ha
  have he : g * t * h = y := by
    change a * y = g * h at e
    calc
      _ = a * (g * h) := by unfold t; group
      _ = y := by rw [← e, ← mul_assoc, tile_sq T hT (t := a) ha, one_mul]
  rw [sum_eq_single_of_mem t ht', he, if_pos hy]
  intro b hb hne
  apply if_neg
  intro hy'
  have e' : g * b * g⁻¹ * (g * b * h) = g * h := by
    calc
      _ = g * (b * b) * h := by group
      _ = g * h := by rw [tile_sq T hT hb, mul_one]
  have hw : g * b * g⁻¹ = a :=
    congrArg Prod.fst (hu (_, _) ⟨tile_conj T hT g hb, hy', e'⟩)
  apply hne
  unfold t
  rw [← hw]
  group

/-- Exact coset counts, including the factorial obstruction. -/
private lemma uniform (T Y : Finset (SymmetricGroup n))
    (hT : ∀ t, t ∈ T ↔ t = 1 ∨ t ∈ transpositions n)
    (ht : ∀ g, ∃! p : SymmetricGroup n × SymmetricGroup n,
      p.1 ∈ T ∧ p.2 ∈ Y ∧ p.1 * p.2 = g)
    (c : Fin n → Fin m)
    (hc : let d (i : Fin m) : ℤ := (univ.filter (fun x => c x = i)).card
          (n : ℤ) ≤ ∑ i, d i * (d i - 2 * i.val)) (g : SymmetricGroup n) :
    let H := univ.filter (fun h : SymmetricGroup n => ∀ x, c (h x) = c x)
    T.card * (H.filter (fun h => g * h ∈ Y)).card =
      ∏ i, (univ.filter (fun x => c x = i)).card.factorial := by
  intro H
  let f (z : SymmetricGroup n) : ℤ :=
    T.card * (∑ h ∈ H, if z * h ∈ Y then (1 : ℤ) else 0) - H.card
  have hi (x y) (hxy : c x = c y) (z : SymmetricGroup n) :
      f (z * swap x y) = f z := by
    have hm (h) (hh : h ∈ H) : swap x y * h ∈ H := by
      refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
      rw [Perm.mul_apply, swap_apply_def, ← (mem_filter.mp hh).2 a]
      split_ifs <;> grind
    unfold f
    congr 2
    exact sum_bij' (fun h _ => swap x y * h) (fun h _ => swap x y * h) hm hm
      (fun h _ => swap_mul_self_mul _ _ _) (fun h _ => swap_mul_self_mul _ _ _)
      (fun h _ => by rw [mul_assoc])
  have hk (z) : ∑ t ∈ T, f (z * t) = 0 := by
    unfold f
    rw [sum_sub_distrib, ← mul_sum, sum_comm]
    simp only [cover T Y hT ht, sum_const, nsmul_eq_mul, mul_one, sub_self]
  have hw := sub_eq_zero.mp (rigidity T hT c hc f hi hk g)
  rw [← row_card, card_filter]
  exact_mod_cast hw

/-- Full rows of width b followed by one shorter row fit inside the
b by b square. Their content is nonnegative, including at the boundary. -/
private lemma rectangle {D b : ℕ} (hb : 0 < b) (hn : n ≤ b ^ 2)
    (hw : ∀ (m : ℕ) (c : Fin n → Fin m),
      let d (i : Fin m) := (univ.filter (fun x => c x = i)).card
      (n : ℤ) ≤ ∑ i, (d i : ℤ) * (d i - 2 * (i.val : ℤ)) →
        D ∣ ∏ i, (d i).factorial) :
    D ∣ b.factorial ^ (n / b) * (n % b).factorial := by
  let q := n / b
  let r := n % b
  have he : b * q + r = n := Nat.div_add_mod _ _
  let c (x : Fin n) : Fin (q + 1) :=
    ⟨x.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)⟩
  let d (i : Fin (q + 1)) := (univ.filter (fun x => c x = i)).card
  have hd (i : Fin q) : d i.castSucc = b := by
    unfold d
    rw [← card_range b]
    refine card_bij (fun x _ => x.val % b) (fun x _ => mem_range.mpr (Nat.mod_lt _ hb)) ?_ ?_
    · intro x hx y hy hxy
      have hh : x.val / b = y.val / b :=
        congrArg Fin.val (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
      apply Fin.ext
      exact (Nat.mod_add_div x.val b).symm.trans
        ((by rw [hxy, hh] : x.val % b + b * (x.val / b) =
          y.val % b + b * (y.val / b)).trans (Nat.mod_add_div _ _))
    · intro j hj
      have hj' := mem_range.mp hj
      have hlt : j + b * i.val < n := by
        have hm := Nat.mul_le_mul_left b i.isLt
        rw [Nat.mul_succ] at hm
        omega
      refine ⟨⟨j + b * i.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩, ?_⟩
      · change (j + b * i.val) / b = i.val
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hj', zero_add]
      · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt hj')
  have hr : d (Fin.last q) = r := by
    have hh : n = ∑ i, d i := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := c)
          (fun _ _ => mem_univ _))
    rw [Fin.sum_univ_castSucc] at hh
    simp only [hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm q b] at hh
    omega
  have hc : (n : ℤ) ≤ ∑ i, (d i : ℤ) * (d i - 2 * (i.val : ℤ)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [hd, hr, Fin.val_castSucc, Fin.val_last]
    have hs : ∑ i : Fin q, (b : ℤ) * (b - 2 * i.val) = q * (b : ℤ) * (b - q + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (b : ℤ) * (b - 2 * i))]
      generalize q = u
      induction u with
      | zero => simp
      | succ u ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [hs]
    have hn' : (n : ℤ) = b * (q : ℤ) + r := by exact_mod_cast he.symm
    rw [hn']
    by_cases h : q < b
    · have h1 : (0 : ℤ) ≤ q * ((b : ℤ) - q - 1) * (b + 1) :=
        mul_nonneg (mul_nonneg (by positivity) (by omega)) (by positivity)
      have h2 : (0 : ℤ) ≤ (q - (r : ℤ)) * (q + 1 - (r : ℤ)) := by
        by_cases hqr : r ≤ q
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      linarith
    have hm := Nat.mul_le_mul_left b (le_of_not_gt h)
    rw [sq] at hn
    have hq : q = b := (Nat.le_of_mul_le_mul_left (by omega : b * q ≤ b * b) hb).antisymm
      (le_of_not_gt h)
    have hr' : r = 0 := by omega
    rw [hq, hr']
    push_cast
    linarith
  have ht := hw _ c hc
  change D ∣ ∏ i, (d i).factorial at ht
  rw [Fin.prod_univ_castSucc] at ht
  simpa only [hd, hr, prod_const, card_univ, Fintype.card_fin] using ht

private lemma small_power {k : ℕ} (hn : 4 ≤ n) (hu : n < 91)
    (he : 1 + n.choose 2 = 2 ^ k) : n = 6 := by
  have hk : k < 12 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hl := Nat.choose_le_choose 2 (show n ≤ 90 by omega)
    rw [Nat.choose_two_right 90] at hl
    omega
  have ht : ∀ x : Fin 91, ∀ j : Fin 12, 4 ≤ x.val →
      1 + x.val * (x.val - 1) / 2 = 2 ^ j.val → x.val = 6 := by decide +kernel
  rw [Nat.choose_two_right] at he
  exact ht ⟨n, hu⟩ ⟨k, hk⟩ hn he

/-- A forbidden difference in designs of power-of-two index.
Here the degree equation is of Ramanujan–Nagell type. -/
def H1 : Prop :=
  ∀ n k : ℕ, 91 ≤ n → 1 + n.choose 2 = 2 ^ k →
    ∀ Y : Finset (SymmetricGroup n), (1 + n.choose 2) * Y.card = n.factorial →
    (∀ (m : ℕ) (c : Fin n → Fin m),
      let d (i : Fin m) := (univ.filter (fun x => c x = i)).card
      let H := univ.filter (fun h : SymmetricGroup n => ∀ x, c (h x) = c x)
      (n : ℤ) ≤ ∑ i, (d i : ℤ) * (d i - 2 * (i.val : ℤ)) →
        (1 + n.choose 2) ∣ (∏ i, (d i).factorial) ∧
        ∀ g : SymmetricGroup n, (1 + n.choose 2) * (H.filter (fun h => g * h ∈ Y)).card =
          ∏ i, (d i).factorial) →
    ∃ y ∈ Y, ∃ z ∈ Y, y ≠ z ∧ ∃ a ∈ insert 1 (transpositions n),
      ∃ b ∈ insert 1 (transpositions n), y * z⁻¹ = a * b

/-- A forbidden difference when an odd prime divides the index. -/
def H2 : Prop :=
  ∀ n p : ℕ, 4 ≤ n → p.Prime → 2 < p → p ∣ 1 + n.choose 2 →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 1 + n.choose 2 → (ℓ - 1) ^ 2 < n) →
    ∀ Y : Finset (SymmetricGroup n), (1 + n.choose 2) * Y.card = n.factorial →
    (∀ (m : ℕ) (c : Fin n → Fin m),
      let d (i : Fin m) := (univ.filter (fun x => c x = i)).card
      let H := univ.filter (fun h : SymmetricGroup n => ∀ x, c (h x) = c x)
      (n : ℤ) ≤ ∑ i, (d i : ℤ) * (d i - 2 * (i.val : ℤ)) →
        (1 + n.choose 2) ∣ (∏ i, (d i).factorial) ∧
        ∀ g : SymmetricGroup n, (1 + n.choose 2) * (H.filter (fun h => g * h ∈ Y)).card =
          ∏ i, (d i).factorial) →
    ∃ y ∈ Y, ∃ z ∈ Y, y ≠ z ∧ ∃ a ∈ insert 1 (transpositions n),
      ∃ b ∈ insert 1 (transpositions n), y * z⁻¹ = a * b

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R3.H2 := by
  classical
  intro h1 h2 n hn _ htile
  obtain ⟨_, Y', _, ht'⟩ := htile
  let T := (insert 1 (transpositions n)).toFinset
  let Y := Y'.toFinset
  have hT (t) : t ∈ T ↔ t = 1 ∨ t ∈ transpositions n := by simp [T]
  have ht (g) : ∃! p : SymmetricGroup n × SymmetricGroup n,
      p.1 ∈ T ∧ p.2 ∈ Y ∧ p.1 * p.2 = g := by simpa [T, Y] using ht' g
  have hD : 1 + n.choose 2 = T.card := by
    have h := ordered_swaps T hT (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h
    have hh : n * n + 2 = n + 2 * T.card := by exact_mod_cast (show
        (n : ℤ) * n + 2 = n + 2 * T.card by linarith)
    have hnn := Nat.le_mul_of_pos_left n (by omega : 0 < n)
    rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
    omega
  have hw (m) (c : Fin n → Fin m) :
      let d (i : Fin m) := (univ.filter (fun x => c x = i)).card
      let H := univ.filter (fun h : SymmetricGroup n => ∀ x, c (h x) = c x)
      (n : ℤ) ≤ ∑ i, (d i : ℤ) * (d i - 2 * (i.val : ℤ)) →
        (1 + n.choose 2) ∣ (∏ i, (d i).factorial) ∧
        ∀ g : SymmetricGroup n, (1 + n.choose 2) * (H.filter (fun h => g * h ∈ Y)).card =
          ∏ i, (d i).factorial := by
    intro d H hc
    rw [hD]
    have hu := uniform T Y hT ht c hc
    exact ⟨⟨_, (hu 1).symm⟩, hu⟩
  have hsize : (1 + n.choose 2) * Y.card = n.factorial := by
    have hc : (n : ℤ) ≤ n * (n : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < n)
    have h := (hw 1 (fun _ => 0) (by simpa using hc)).2 1
    simpa [SymmetricGroup] using h
  have hr (b : ℕ) (hb : 0 < b) (hs : n ≤ b ^ 2) :
      1 + n.choose 2 ∣ b.factorial ^ (n / b) * (n % b).factorial :=
    rectangle hb hs (fun m c h => (hw m c h).1)
  have hc : ∃ y ∈ Y, ∃ z ∈ Y, y ≠ z ∧ ∃ a ∈ insert 1 (transpositions n),
      ∃ b ∈ insert 1 (transpositions n), y * z⁻¹ = a * b := by
    obtain ⟨k, d, hd, he⟩ :=
      Nat.exists_eq_two_pow_mul_odd (show 1 + n.choose 2 ≠ 0 by omega)
    by_cases h : d = 1
    · have hpow : 1 + n.choose 2 = 2 ^ k := by simpa [h] using he
      have hn' : 91 ≤ n := by
        by_contra! hlt
        have h6 := small_power hn hlt hpow
        have h3 := hr 3 (by decide) (by omega)
        rw [h6] at h3
        exact (by decide : ¬ (1 + Nat.choose 6 2 ∣
          (3 : ℕ).factorial ^ (6 / 3) * (6 % 3 : ℕ).factorial)) h3
      exact h1 n k hn' hpow Y hsize hw
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hp2 : 2 < p := by
      have := hp.two_le
      by_contra! hle
      have heq : p = 2 := by omega
      exact hd.not_two_dvd_nat (heq ▸ hpd)
    refine h2 n p hn hp hp2 (he.symm ▸ dvd_mul_of_dvd_right hpd (2 ^ k)) ?_ Y hsize hw
    intro ℓ hℓ hdℓ
    by_contra! hs
    have hpos : 0 < ℓ - 1 := by have := hℓ.two_le; omega
    rcases hℓ.dvd_mul.mp (hdℓ.trans (hr _ hpos hs)) with ha | hb
    · have := hℓ.dvd_factorial.mp (hℓ.dvd_of_dvd_pow ha)
      omega
    · have := hℓ.dvd_factorial.mp hb
      have := Nat.mod_lt n hpos
      omega
  obtain ⟨y, hy, z, hz, hne, a, ha, b, hb, he⟩ := hc
  have ha' : a ∈ T := Set.mem_toFinset.mpr ha
  have hb' : b ∈ T := Set.mem_toFinset.mpr hb
  have h : a * y = b * z := by
    rw [show y = a * b * z by rw [← he, inv_mul_cancel_right],
      ← mul_assoc, ← mul_assoc, tile_sq T hT ha', one_mul]
  have hpair : (a, y) = (b, z) :=
    (ht (b * z)).unique ⟨ha', hy, h⟩ ⟨hb', hz, rfl⟩
  exact hne (congrArg Prod.snd hpair)

end OMA.R_arxiv_2506_00360_R3_H2_R1
