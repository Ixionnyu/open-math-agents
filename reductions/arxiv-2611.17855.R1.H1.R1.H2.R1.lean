import OMAReductions.R_arxiv_2611_17855_R1_H1_R1
import Mathlib

/-!
# Short parity obstructions to weighing signings

Sam Adriaensen, John Bamberg and Jason Williford, *On configurations
that are nearly generalised polygons*, https://arxiv.org/pdf/2611.17855,
Theorem 2.2, Lemma 2.7 and the linear argument of Theorem 2.8.

We convert the sign equations to a dual search for an odd set of pairs
of lines covering every flag evenly. Row and column sign changes give
a bound on the number of pairs needed, even for an arbitrary biplane.
-/

namespace OMA.R_arxiv_2611_17855_R1_H1_R1_H2_R1

open OMA.S_arxiv_2611_17855 Finset Module

private lemma bit (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x

private lemma twice (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ a : ZMod 2, a + a = 0) x

/-- Keeping independent equations makes a binary inconsistency certificate
short. Each dimension of N lowers the size bound by one. -/
private lemma sparse {V E : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Finite E] (N : Submodule (ZMod 2) V)
    (L : E → V →ₗ[ZMod 2] ZMod 2) (g : V →ₗ[ZMod 2] ZMod 2)
    (hN : ∀ i, ∀ x ∈ N, L i x = 0) (h : ∀ x, (∀ i, L i x = 0) → g x = 0) :
    ∃ C : Finset E, C.card + finrank (ZMod 2) N ≤ finrank (ZMod 2) V ∧
      ∀ x, ∑ i ∈ C, L i x = g x := by
  classical
  have hg : g ∈ Submodule.span (ZMod 2) (Set.range L) := by
    refine mem_span_of_iInf_ker_le_ker fun x hx => h x ?_
    exact fun i => (Submodule.mem_iInf _).mp hx i
  obtain ⟨J, e, he, hs, hi⟩ := exists_linearIndependent' (ZMod 2) L
  let : Finite J := Finite.of_injective _ he
  let : Fintype J := Fintype.ofFinite J
  rw [← hs] at hg
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hg
  let A := univ.filter (fun i => c i = 1)
  refine ⟨A.image e, ?_, ?_⟩
  · have hl : Submodule.span (ZMod 2) (Set.range (L ∘ e)) ≤ N.dualAnnihilator := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mpr (hN _)
    have hle := Submodule.finrank_mono hl
    rw [finrank_span_eq_card hi] at hle
    have hc' := card_le_univ A
    have hc'' := card_image_le (s := A) (f := e)
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq N
    rw [add_comm]
    exact (Nat.add_le_add_left ((hc''.trans hc').trans hle) _).trans hd.le
  · intro x
    rw [sum_image he.injOn, ← hc, LinearMap.sum_apply]
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases bit (c i) with h0 | h1
    · simp [h0]
    · simp [h1]

variable {v s : ℕ}

/-- Row and column potentials have exactly one common redundancy:
their sum vanishes at every flag only for constant equal potentials. -/
private lemma gauge_rank (B : Fin v → Finset (Fin v))
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card = 2)
    (hc : ∀ k, ∃ i, k ∈ B i)
    (G : ((Fin v → ZMod 2) × (Fin v → ZMod 2)) →ₗ[ZMod 2]
      (((Σ i, ↥(B i)) → ZMod 2) × ZMod 2))
    (hg : ∀ u i k, (G u).1 ⟨i, k⟩ = u.1 i + u.2 k.val) :
    2 * v ≤ finrank (ZMod 2) G.range + 1 := by
  have hk : LinearMap.ker G ≤
      LinearMap.range (LinearMap.id (R := ZMod 2) (M := ZMod 2) |>.smulRight
        ((fun _ : Fin v => (1 : ZMod 2)), fun _ : Fin v => (1 : ZMod 2))) := by
    rintro ⟨u, w⟩ hx
    have he (i k) (h : k ∈ B i) : u i = w k := by
      have hh := hg (u, w) i ⟨k, h⟩
      rw [LinearMap.mem_ker.mp hx] at hh
      change 0 = u i + w k at hh
      exact add_right_cancel (hh.symm.trans (twice (w k)).symm)
    have hu (i j) : u i = u j := by
      by_cases h : i = j
      · rw [h]
      obtain ⟨k, hk⟩ := card_pos.mp (by rw [hB i j h]; decide : 0 < (B i ∩ B j).card)
      exact (he _ _ (mem_inter.mp hk).1).trans (he _ _ (mem_inter.mp hk).2).symm
    by_cases h : Nonempty (Fin v)
    · obtain ⟨i⟩ := h
      refine ⟨u i, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
      · simpa using hu i j
      · obtain ⟨a, ha⟩ := hc j
        simpa using (hu i a).trans (he a j ha)
    · have : IsEmpty (Fin v) := not_nonempty_iff.mp h
      exact ⟨0, Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have hl := (Submodule.finrank_mono hk).trans (LinearMap.finrank_range_le _)
  have he := G.finrank_range_add_finrank_ker
  simp only [finrank_prod, finrank_pi, Fintype.card_fin, finrank_self] at he hl
  omega

/-- Compress an inconsistent system on flags. The extra coordinate
homogenizes its equations. The dimension bound uses both sets of signs. -/
private lemma binary_bound (B : Fin v → Finset (Fin v))
    (hr : ∀ i, (B i).card = s + 1)
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card = 2)
    (hc : ∀ k, ∃ i, k ∈ B i)
    (h : ¬ ∃ x : Fin v → Fin v → ZMod 2, ∀ i j, i < j →
      ∑ k ∈ B i ∩ B j, (x i k + x j k) = 1) :
    ∃ C : Finset {p : Fin v × Fin v // p.1 < p.2}, C.card ≤ v * (s - 1) + 2 ∧
      Odd C.card ∧ ∀ x : Fin v → Fin v → ZMod 2,
        ∑ e ∈ C, ∑ k ∈ B e.val.1 ∩ B e.val.2, (x e.val.1 k + x e.val.2 k) = 0 := by
  let P := Σ i, ↥(B i)
  let E := {p : Fin v × Fin v // p.1 < p.2}
  let G : ((Fin v → ZMod 2) × (Fin v → ZMod 2)) →ₗ[ZMod 2] ((P → ZMod 2) × ZMod 2) :=
    { toFun := fun u => (fun p => u.1 p.1 + u.2 p.2.val, 0)
      map_add' := by intros; ext <;> simp; abel
      map_smul' := by intros; ext <;> simp [mul_add] }
  have hg := gauge_rank B hB hc G (fun _ _ _ => rfl)
  let f (z : ((P → ZMod 2) × ZMod 2)) (i k) : ZMod 2 := if h : k ∈ B i then z.1 ⟨i, ⟨k, h⟩⟩ else 0
  let L (e : E) : ((P → ZMod 2) × ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z => z.2 + ∑ k ∈ B e.val.1 ∩ B e.val.2,
        (f z e.val.1 k + f z e.val.2 k)
      map_add' := by
        intro x y
        rw [Prod.snd_add, add_add_add_comm x.2 _ y.2, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨ha, hb⟩ := mem_inter.mp hk
        simp only [f, dif_pos ha, dif_pos hb, Prod.fst_add, Pi.add_apply]
        abel
      map_smul' := by
        intro a x
        rw [RingHom.id_apply, smul_add, smul_sum]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨ha, hb⟩ := mem_inter.mp hk
        simp [f, ha, hb, mul_add] }
  have hN (e) : ∀ z ∈ G.range, L e z = 0 := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (hB _ _ e.property.ne)
    have ha := mem_inter.mp (show a ∈ B e.val.1 ∩ B e.val.2 by simp [he])
    have hb := mem_inter.mp (show b ∈ B e.val.1 ∩ B e.val.2 by simp [he])
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, G, zero_add, he,
      sum_insert (by simpa using hab : a ∉ ({b} : Finset (Fin v))), sum_singleton,
      f, dif_pos ha.1, dif_pos ha.2, dif_pos hb.1, dif_pos hb.2]
    have aux (x y z : ZMod 2) : x + z + (y + z) = x + y := by
      rw [add_add_add_comm, twice, add_zero]
    rw [aux, aux, twice]
  have hk (z : ((P → ZMod 2) × ZMod 2)) (hz : ∀ i, L i z = 0) : z.2 = 0 := by
    rcases bit z.2 with he | he
    · exact he
    exfalso
    refine h ⟨f z, fun i j hij => ?_⟩
    have hh := hz ⟨(i, j), hij⟩
    change z.2 + ∑ k ∈ B i ∩ B j, (f z i k + f z j k) = 0 at hh
    rw [he] at hh
    exact add_left_cancel (hh.trans (twice 1).symm)
  obtain ⟨C, hsize, hC⟩ := sparse G.range L (LinearMap.snd _ _ _) hN hk
  refine ⟨C, ?_, ?_, ?_⟩
  · have hd : finrank (ZMod 2) ((P → ZMod 2) × ZMod 2) = v * (s + 1) + 1 := by
      simp only [P, finrank_prod, finrank_pi, Fintype.card_sigma,
        Fintype.card_coe, hr, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, finrank_self]
    rw [hd, Nat.mul_add, mul_one] at hsize
    have bound : C.card + (2 * v) ≤ v * s + v + 1 + 1 :=
      (Nat.add_le_add_left hg C.card).trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hsize 1)
    rw [Nat.mul_sub, mul_one]
    omega
  · have hh : (C.card : ZMod 2) = 1 := by
      simpa [L, f]
        using hC (0, 1)
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, hh]
    exact one_ne_zero
  · intro x
    let z : ((P → ZMod 2) × ZMod 2) := (fun p => x p.1 p.2.val, 0)
    refine Eq.trans (sum_congr rfl fun e _ => ?_) (show ∑ e ∈ C, L e z = 0 from hC z)
    change _ = 0 + ∑ k ∈ B e.val.1 ∩ B e.val.2, (f z e.val.1 k + f z e.val.2 k)
    rw [zero_add]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨ha, hb⟩ := mem_inter.mp hk
    simp [f, z, ha, hb]

/-- A sum of rows of the binary system vanishes precisely when every
individual flag occurs evenly. -/
private lemma even_flags (B : Fin v → Finset (Fin v))
    (C : Finset {p : Fin v × Fin v // p.1 < p.2}) :
    (∀ x : Fin v → Fin v → ZMod 2,
      ∑ e ∈ C, ∑ k ∈ B e.val.1 ∩ B e.val.2, (x e.val.1 k + x e.val.2 k) = 0) ↔
    ∀ i k, Even (C.filter (fun e => (e.val.1 = i ∨ e.val.2 = i) ∧
      k ∈ B e.val.1 ∩ B e.val.2)).card := by
  let L : (Fin v → Fin v → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ e ∈ C, ∑ k ∈ B e.val.1 ∩ B e.val.2, (x e.val.1 k + x e.val.2 k)
      map_add' := by
        intro x y
        simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by abel
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_add] }
  have hu (i k) : L (Pi.single i (Pi.single k 1)) = 0 ↔
      Even (C.filter (fun e => (e.val.1 = i ∨ e.val.2 = i) ∧
        k ∈ B e.val.1 ∩ B e.val.2)).card := by
    rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, card_filter, Nat.cast_sum]
    apply iff_of_eq
    congr 1
    refine sum_congr rfl ?_
    rintro ⟨⟨a, b⟩, hab⟩ _
    change (∑ j ∈ B a ∩ B b, ((Pi.single i (Pi.single k 1) : Fin v → Fin v → ZMod 2) a j +
      (Pi.single i (Pi.single k 1) : Fin v → Fin v → ZMod 2) b j)) =
        ↑(if (a = i ∨ b = i) ∧ k ∈ B a ∩ B b then 1 else 0 : ℕ)
    have hne : a ≠ b := ne_of_lt hab
    by_cases ha : a = i
    · subst a
      simp [Pi.single_apply, hne.symm, sum_ite_eq']
    by_cases hb : b = i
    · subst b
      simp [Pi.single_apply, ha, sum_ite_eq']
    simp [ha, hb]
  constructor
  · exact fun h i k => (hu i k).mp (h _)
  · intro h x
    have hr (i k) : L (Pi.single i (Pi.single k (x i k))) = 0 := by
      rcases bit (x i k) with hz | ho
      · simp [hz]
      · rw [ho]; exact (hu i k).mpr (h i k)
    have hx : ∑ i, ∑ k, (Pi.single i (Pi.single k (x i k)) : Fin v → Fin v → ZMod 2) = x := by
      funext a b
      simp [Finset.sum_apply, Pi.single_apply, ite_apply]
    change L x = 0
    rw [← hx]
    simp only [map_sum, hr, sum_const_zero]

/-- The two common columns contribute opposite signs precisely for
an odd four-flag sum, as in Lemma 2.7. -/
private lemma signs (B : Fin v → Finset (Fin v))
    (hr : ∀ i, (B i).card = s + 1)
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card = 2)
    (W : Matrix (Fin v) (Fin v) ℤ) (x : Fin v → Fin v → ZMod 2)
    (hW : ∀ i k, W i k = if k ∈ B i then (if x i k = 0 then 1 else -1) else 0) :
    (∀ i j, ∑ k, W i k * W j k = if i = j then (s : ℤ) + 1 else 0) ↔
      ∀ i j, i < j → ∑ k ∈ B i ∩ B j, (x i k + x j k) = 1 := by
  let t (a : ZMod 2) : ℤ := if a = 0 then 1 else -1
  have hp (i j) (hij : i < j) : (∑ k, W i k * W j k) = 0 ↔
      ∑ k ∈ B i ∩ B j, (x i k + x j k) = 1 := by
    have he : (∑ k, W i k * W j k) =
        ∑ k ∈ B i ∩ B j, t (x i k) * t (x j k) := by
      rw [show B i ∩ B j = univ.filter (fun k => k ∈ B i ∧ k ∈ B j) by ext; simp,
        sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rw [hW, hW]
      by_cases hi : k ∈ B i <;> by_cases hj : k ∈ B j <;> simp [hi, hj, t]
    obtain ⟨a, b, hab, hs⟩ := card_eq_two.mp (hB i j hij.ne)
    rw [he, hs, sum_insert (by simpa using hab : a ∉ ({b} : Finset _)), sum_singleton,
      sum_insert (by simpa using hab : a ∉ ({b} : Finset _)), sum_singleton]
    have ht : ∀ a b c d : ZMod 2, t a * t b + t c * t d = 0 ↔ a+b+(c+d) = 1 := by
      unfold t
      decide
    exact ht _ _ _ _
  constructor
  · intro h i j hij
    apply (hp i j hij).mp
    rw [h, if_neg hij.ne]
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne]
      exact (hp _ _ hij).mpr (h _ _ hij)
    · rw [if_pos rfl]
      have he : (∑ k, W i k * W i k) = ∑ _ ∈ B i, (1 : ℤ) := by
        conv_rhs => rw [show B i = univ.filter (fun k => k ∈ B i) by ext; simp, sum_filter]
        refine sum_congr rfl fun k _ => ?_
        rw [hW]
        split_ifs <;> norm_num
      rw [he, sum_const, hr]
      simp
    · rw [if_neg hij.ne']
      simpa only [mul_comm] using (hp _ _ hij).mpr (h _ _ hij)

/-- For each fixed support, infeasibility is equivalent to an odd
certificate of size at most v(s-1)+2 with even incidence at each flag. -/
theorem signing_obstruction_iff (B : Fin v → Finset (Fin v))
    (hr : ∀ i, (B i).card = s + 1)
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card = 2)
    (hc : ∀ k, ∃ i, k ∈ B i) :
    (¬ ∃ x : Fin v → Fin v → ZMod 2, ∀ i j, i < j →
      ∑ k ∈ B i ∩ B j, (x i k + x j k) = 1) ↔
      ∃ C : Finset {p : Fin v × Fin v // p.1 < p.2}, C.card ≤ v * (s - 1) + 2 ∧
        Odd C.card ∧ ∀ i k, Even (C.filter (fun e => (e.val.1 = i ∨ e.val.2 = i) ∧
          k ∈ B e.val.1 ∩ B e.val.2)).card := by
  constructor
  · intro h
    obtain ⟨C, hb, ho, hf⟩ := binary_bound B hr hB hc h
    exact ⟨C, hb, ho, (even_flags B C).mp hf⟩
  · rintro ⟨C, _, ho, hf⟩ ⟨x, hx⟩
    have ht := (even_flags B C).mpr hf x
    have he : (∑ e ∈ C, ∑ k ∈ B e.val.1 ∩ B e.val.2, (x e.val.1 k + x e.val.2 k)) =
        ∑ _ ∈ C, (1 : ZMod 2) := sum_congr rfl fun e _ => hx _ _ e.property
    rw [he, sum_const, nsmul_eq_mul, mul_one] at ht
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp ht))

private lemma supports (B : Fin v → Finset (Fin v))
    (W : Matrix (Fin v) (Fin v) ℤ) (x : Fin v → Fin v → ZMod 2)
    (hW : ∀ i k, W i k = if k ∈ B i then (if x i k = 0 then 1 else -1) else 0)
    (i j) : (∑ k, (W i k) ^ 2 * (W j k) ^ 2) = ((B i ∩ B j).card : ℤ) := by
  rw [show B i ∩ B j = univ.filter (fun k => k ∈ B i ∧ k ∈ B j) by ext; simp,
    card_filter, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hW, hW]
  split_ifs <;> norm_num <;> grind

/-- Pass between the signed square matrix and a signing of the support.
A weighing matrix has no zero column since its Gram matrix is nonsingular. -/
private lemma unsigned_iff (s : ℕ) :
    HasAntipodalPlane s ↔
      let v := antipodalPairCount s
      ∃ B : Fin v → Finset (Fin v), (∀ i, (B i).card = s + 1) ∧
        (∀ i j, i ≠ j → (B i ∩ B j).card = 2) ∧ (∀ k, ∃ i, k ∈ B i) ∧
        ∃ x : Fin v → Fin v → ZMod 2, ∀ i j, i < j →
          ∑ k ∈ B i ∩ B j, (x i k + x j k) = 1 := by
  let v := antipodalPairCount s
  constructor
  · rintro ⟨W, hw, ho, hs⟩
    let B (i : Fin v) := univ.filter (fun k => W i k ≠ 0)
    let x (i k : Fin v) : ZMod 2 := if W i k = -1 then 1 else 0
    have hW (i k) : W i k = if k ∈ B i then (if x i k = 0 then 1 else -1) else 0 := by
      simp only [B, mem_filter, mem_univ, true_and, x]
      rcases hw i k with h | h | h <;> norm_num [h]
    have hr (i) : (B i).card = s + 1 := by
      have hh := hs i i
      rw [supports B W x hW, inter_self, if_pos rfl] at hh
      exact_mod_cast hh
    have hB (i j) (h : i ≠ j) : (B i ∩ B j).card = 2 := by
      have hh := hs i j
      rw [supports B W x hW, if_neg h] at hh
      exact_mod_cast hh
    refine ⟨B, hr, hB, ?_, x, (signs B hr hB W x hW).mp ho⟩
    intro k
    by_contra! h
    have hd : W.det = 0 := Matrix.det_eq_zero_of_column_eq_zero k (by simpa [B] using h)
    have hWW : W * W.transpose = Matrix.diagonal (fun _ => (s : ℤ) + 1) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, ho]
    have he := congrArg Matrix.det hWW
    rw [Matrix.det_mul, hd, zero_mul, Matrix.det_diagonal] at he
    exact (by positivity : 0 < ∏ _ : Fin v, ((s : ℤ) + 1)).ne he
  · rintro ⟨B, hr, hB, _, x, hx⟩
    let W : Matrix (Fin v) (Fin v) ℤ :=
      Matrix.of fun i k => if k ∈ B i then (if x i k = 0 then 1 else -1) else 0
    have hW (i k) : W i k = if k ∈ B i then (if x i k = 0 then 1 else -1) else 0 := rfl
    refine ⟨W, ?_, (signs B hr hB W x hW).mpr hx, ?_⟩
    · intro i j
      rw [hW]
      split_ifs <;> simp
    · intro i j
      rw [supports B W x hW]
      by_cases h : i = j
      · simp [h, hr]
      · simp [h, hB _ _ h]

/-- Exact duality, including the size guarantee in the forward direction. -/
private lemma obstruction_iff (s : ℕ) :
    ¬ HasAntipodalPlane s ↔
      let v := antipodalPairCount s
      ∀ B : Fin v → Finset (Fin v), (∀ i, (B i).card = s + 1) →
        (∀ i j, i ≠ j → (B i ∩ B j).card = 2) → (∀ k, ∃ i, k ∈ B i) →
        ∃ C : Finset {p : Fin v × Fin v // p.1 < p.2}, C.card ≤ v * (s - 1) + 2 ∧
          Odd C.card ∧ ∀ i k, Even (C.filter (fun e => (e.val.1 = i ∨ e.val.2 = i) ∧
            k ∈ B e.val.1 ∩ B e.val.2)).card := by
  rw [unsigned_iff]
  constructor
  · intro h _ B hr hB hc
    exact (signing_obstruction_iff B hr hB hc).mp (fun x => h ⟨B, hr, hB, hc, x⟩)
  · rintro h ⟨B, hr, hB, hc, x⟩
    exact (signing_obstruction_iff B hr hB hc).mpr (h B hr hB hc) x

/-- Short odd obstructions when s+1 is the required square. -/
def H1 : Prop :=
  ∀ s : ℕ, 4 ≤ s → (s % 4 = 0 ∨ s % 4 = 3) → IsSquare (s + 1) →
    let v := antipodalPairCount s
    ∀ B : Fin v → Finset (Fin v), (∀ i, (B i).card = s + 1) →
      (∀ i j, i ≠ j → (B i ∩ B j).card = 2) → (∀ k, ∃ i, k ∈ B i) →
      ∃ C : Finset {p : Fin v × Fin v // p.1 < p.2}, C.card ≤ v * (s - 1) + 2 ∧
        Odd C.card ∧ ∀ i k, Even (C.filter (fun e => (e.val.1 = i ∨ e.val.2 = i) ∧
          k ∈ B e.val.1 ∩ B e.val.2)).card

/-- Short odd obstructions when s-1 is the required square. -/
def H2 : Prop :=
  ∀ s : ℕ, 4 ≤ s → (s % 4 = 1 ∨ s % 4 = 2) → IsSquare (s - 1) →
    let v := antipodalPairCount s
    ∀ B : Fin v → Finset (Fin v), (∀ i, (B i).card = s + 1) →
      (∀ i j, i ≠ j → (B i ∩ B j).card = 2) → (∀ k, ∃ i, k ∈ B i) →
      ∃ C : Finset {p : Fin v × Fin v // p.1 < p.2}, C.card ≤ v * (s - 1) + 2 ∧
        Odd C.card ∧ ∀ i k, Even (C.filter (fun e => (e.val.1 = i ∨ e.val.2 = i) ∧
          k ∈ B e.val.1 ∩ B e.val.2)).card

theorem exact_criterion : OMA.R_arxiv_2611_17855_R1_H1_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro s hs hp hsq
      apply (obstruction_iff s).mp
      exact fun ht => h s hs ht (fun _ => hsq) (by omega)
    · intro s hs hp hsq
      apply (obstruction_iff s).mp
      exact fun ht => h s hs ht (by omega) (fun _ => hsq)
  · rintro ⟨h1, h2⟩ s hs ht he ho
    refine (obstruction_iff s).mpr ?_ ht
    by_cases h : s % 4 = 0 ∨ s % 4 = 3
    · exact h1 s hs h (he h)
    · have hp : s % 4 = 1 ∨ s % 4 = 2 := by omega
      exact h2 s hs hp (ho hp)

theorem main : H1 → H2 → OMA.R_arxiv_2611_17855_R1_H1_R1.H2 := by
  exact fun h1 h2 => exact_criterion.mpr ⟨h1, h2⟩

end OMA.R_arxiv_2611_17855_R1_H1_R1_H2_R1
