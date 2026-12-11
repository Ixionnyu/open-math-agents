import OMAStatements.S_oeis_a363938
import Mathlib

/- A missing pair forces each prime to cover every sufficiently late cell
   within two spiral edges. The local greedy rule bounds the labels in terms
   of the inverse totient ratios of earlier neighbors. An elementary moment
   estimate then shows that a prime large enough cannot cover so many cells.
   Larger supports are reduced to minimal failures with quantitative bounds
   comparing each prime to the complementary support. -/

namespace OMA.A363938

open OMA.S_oeis_a363938

/-- The exact greedy coprime rule has a labeling starting from one. -/
theorem exists_greedy_labeling :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i > 0, IsLeast {v : ℕ | Eligible a i v} (a i) := by
  let b : ℕ → ℕ :=
    Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) fun i earlier =>
      if i = 0 then 1
      else sInf {v : ℕ | 0 < v ∧ (∀ j (hj : j < i), earlier j hj ≠ v) ∧
        ∀ j (hj : j < i), Adjacent (position j) (position i) → Nat.Coprime v (earlier j hj)}
  have hstep (i : ℕ) : b i = if i = 0 then 1 else sInf {v : ℕ | Eligible b i v} := by
    unfold b
    rw [WellFounded.fix_eq]
    rfl
  have hnonempty (i : ℕ) (hpos : ∀ j < i, 0 < b j) :
      ({v : ℕ | Eligible b i v} : Set ℕ).Nonempty := by
    obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes ((Finset.range i).sup b + 1)
    have hbelow {j : ℕ} (hj : j < i) : b j < p := by
      have hb : b j ≤ (Finset.range i).sup b := Finset.le_sup (Finset.mem_range.mpr hj)
      omega
    refine ⟨p, hp.pos, fun j hj => (hbelow hj).ne, ?_⟩
    intro j hj _
    exact hp.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd (hpos j hj) h).not_gt (hbelow hj)
  have hbpos (i : ℕ) : 0 < b i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [hstep i]
      split
      · decide
      · exact (isLeast_csInf (hnonempty i ih)).1.1
  refine ⟨b, by rw [hstep, if_pos rfl], ?_⟩
  intro i hi
  rw [hstep i, if_neg hi.ne']
  exact isLeast_csInf (hnonempty i fun j _ => hbpos j)

theorem label_pos {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) (i : ℕ) :
    0 < a i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · omega
  · exact (hgreedy i hi).1.1

theorem label_injective {a : ℕ → ℕ} (_hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) :
    Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((hgreedy j (by omega)).1.2.1 i hij h).elim
  · exact hij
  · exact ((hgreedy i (by omega)).1.2.1 j hij h.symm).elim

/- Each of the six branches lands in a different sector, and all miss the center. -/
set_option maxHeartbeats 1000000 in
theorem next_injective {u v : ℤ × ℤ}
    (h : nextPosition u.1 u.2 = nextPosition v.1 v.2) : u = v := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨x',y'⟩
  unfold nextPosition at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h ⊢ <;> omega

theorem position_injective : Function.Injective position := by
  have nz (n : ℕ) : position (n+1) ≠ position 0 := by
    change nextPosition (position n).1 (position n).2 ≠ (0,0)
    intro h
    unfold nextPosition at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  intro i j h
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (nz j h.symm).elim
  | succ i ih =>
    cases j with
    | zero => exact (nz i h).elim
    | succ j => exact congrArg Nat.succ (ih (next_injective (u := position i) (v := position j) h))

theorem adj_symm {u v : ℤ × ℤ} (h : Adjacent u v) : Adjacent v u := by
  unfold Adjacent at h ⊢
  omega

theorem adjacent_succ (j : ℕ) : Adjacent (position j) (position (j+1)) := by
  change Adjacent (position j) (nextPosition (position j).1 (position j).2)
  unfold nextPosition
  split_ifs <;> unfold Adjacent <;> dsimp only <;> omega

private theorem offset_inj (j : ℕ) :
    Function.Injective (fun i => ((position i).1 - (position j).1,
      (position i).2 - (position j).2)) := by
  intro i k h
  simp only [Prod.mk.injEq] at h
  apply position_injective
  exact Prod.ext (by omega) (by omega)

private theorem offset_mem (j i : ℕ) (h : Adjacent (position j) (position i)) :
    ((position i).1 - (position j).1, (position i).2 - (position j).2) ∈
      ([(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)] : List (ℤ × ℤ)).toFinset := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  unfold Adjacent at h
  omega

theorem neighbors_le_six (j : ℕ) (T : Finset ℕ)
    (h : ∀ i ∈ T, Adjacent (position j) (position i)) : T.card ≤ 6 := by
  let D : List (ℤ × ℤ) := [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
  have he : D.toFinset.card = 6 := by decide
  rw [← he]
  exact Finset.card_le_card_of_injOn _ (fun i hi => offset_mem j i (h i hi)) (offset_inj j).injOn

private theorem late_neighbors (L : ℕ) :
    ∃ K : ℕ, ∀ i, K ≤ i → ∀ j, Adjacent (position j) (position i) → L ≤ j := by
  let D : List (ℤ × ℤ) := [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
  have fin (j : Fin L) : {i | Adjacent (position j.val) (position i)}.Finite := by
    apply Set.Finite.subset (D.toFinset.finite_toSet.preimage (offset_inj j.val).injOn)
    exact fun i hi => offset_mem j.val i hi
  obtain ⟨k, hk⟩ := (Set.finite_iUnion fin).bddAbove
  refine ⟨k+1, ?_⟩
  intro i hi j h
  by_contra! hlow
  have : i ≤ k := hk (Set.mem_iUnion.mpr ⟨⟨j, hlow⟩, h⟩)
  omega

-- Keep the direction test, the ring ordering and the turn classification
-- local to the geometric argument. The four conclusions below depend only
-- on the original positions, adjacency, labels and index order.
set_option maxHeartbeats 3500000 in
private theorem spiral_bounds :
    (∀ i (T : Finset ℕ), (∀ j ∈ T, j < i ∧ Adjacent (position j) (position i)) → T.card ≤ 3) ∧
    (∀ j, 2 ≤ j → ∀ T : Finset ℕ,
      (∀ i ∈ T, j < i ∧ Adjacent (position j) (position i)) → T.card ≤ 4) ∧
    (∀ a : ℕ → ℕ, (∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) →
      ∀ q : ℕ, q.Prime → ∀ j, 8 ≤ j → ∀ T : Finset ℕ,
        (∀ i ∈ T, j < i ∧ (Adjacent (position j) (position i) ∨
          ∃ l, j < l ∧ l < i ∧ q ∣ a l ∧ Adjacent (position j) (position l) ∧
            Adjacent (position l) (position i))) → T.card ≤ 9) ∧
    (∀ a : ℕ → ℕ, (∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) →
      ∀ q : ℕ, q.Prime → ∀ j, 2 ≤ j → ∀ T : Finset ℕ,
        (∀ i ∈ T, j < i ∧ Adjacent (position j) (position i) ∧ q ∣ a i) → T.card ≤ 2) := by
  /- Order a cell by its ring radius and then its distance along the ring. -/
  let spiralKey (p : ℤ × ℤ) : ℤ × ℤ :=
    let (x,y) := p
    if 0 < x ∧ -x < y ∧ y < 0 then (x, x+y)
    else if 0 < x ∧ 0 ≤ y then (x+y, x+2*y)
    else if x ≤ 0 ∧ 0 < x+y then (y, 2*y-x)
    else if x < 0 ∧ 0 < y then (-x, -4*x-y)
    else if x < 0 then (-x-y, -4*x-5*y)
    else (-y, x-5*y)

  let before (p q : ℤ × ℤ) : Prop :=
    (spiralKey p).1 < (spiralKey q).1 ∨
      (spiralKey p).1 = (spiralKey q).1 ∧ (spiralKey p).2 < (spiralKey q).2

  have next_before (p : ℤ × ℤ) : before p (nextPosition p.1 p.2) := by
    obtain ⟨x,y⟩ := p
    unfold before nextPosition
    dsimp only
    split_ifs <;> unfold spiralKey <;> dsimp only <;> split_ifs <;> dsimp only <;> omega

  have earlier {j i : ℕ} (h : j < i) : before (position j) (position i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have step : before (position i) (position (i+1)) := next_before (position i)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
      · exact step
      specialize ih lt
      unfold before at step ih ⊢
      omega

  let ray (p : ℤ × ℤ) : ℤ × ℤ := nextPosition p.1 p.2 - p

  let rot (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + v.2, -v.1)

  -- Enumerate lattice directions, independently of the size of the ring.
  let dirs : Finset (ℤ × ℤ) :=
    [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)].toFinset

  have dir_mem {p q : ℤ × ℤ} : Adjacent p q ↔ q-p ∈ dirs := by
    simp only [dirs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    unfold Adjacent
    omega

  have direction_cases :
      ∀ d ∈ dirs, ∀ v ∈ dirs, v = d ∨ v = rot d ∨ v = rot (rot d) ∨
        v = -d ∨ v = -rot d ∨ v = -rot (rot d) := by unfold dirs rot; decide +kernel

  -- Both intermediate clockwise directions from the outgoing spiral step
  -- lead to larger keys, so neither cell can be an earlier neighbor.
  have ahead (p : ℤ × ℤ) :
      let d := ray p
      ¬ before (p+rot d) p ∧ ¬ before (p+rot (rot d)) p := by
    obtain ⟨x,y⟩ := p
    unfold before ray rot nextPosition
    dsimp only
    constructor <;> split_ifs <;> unfold spiralKey <;>
      dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;>
      split_ifs <;> dsimp only <;> omega

  have earlier_three (i : ℕ) (T : Finset ℕ)
      (h : ∀ j ∈ T, j < i ∧ Adjacent (position j) (position i)) : T.card ≤ 3 := by
    let d := ray (position i)
    let A := [-d, -rot d, -rot (rot d)]
    have hd : d ∈ dirs := dir_mem.mp (adjacent_succ i)
    have fwd := ahead (position i)
    have sub : T.image (fun j => position j - position i) ⊆ A.toFinset := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨lt,e⟩ := h j hj
      have fst : position j - position i ≠ d := by
        intro he
        change position j - position i = position (i+1) - position i at he
        have := position_injective (sub_left_inj.mp he)
        omega
      have ex (v : ℤ × ℤ) (hv : ¬ before (position i + v) (position i)) :
          position j - position i ≠ v := by
        intro he
        apply hv
        rw [add_comm, ← sub_eq_iff_eq_add.mp he]
        exact earlier lt
      have hh := direction_cases _ hd _ (dir_mem.mp (adj_symm e))
      simpa [A] using ((hh.resolve_left fst).resolve_left (ex _ fwd.1)).resolve_left (ex _ fwd.2)
    rw [← Finset.card_image_of_injective T (show Function.Injective
      (fun j => position j - position i) from offset_inj i)]
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

  -- The two counterclockwise directions always have smaller spiral keys.
  have blocked (p : ℤ × ℤ) (hp : before (1,0) p) :
      let d := ray p
      ¬ before p (p-rot d) ∧ ¬ before p (p-rot (rot d)) := by
    obtain ⟨x,y⟩ := p
    unfold before at hp ⊢
    rw [show spiralKey (1,0) = (1,1) by unfold spiralKey; decide] at hp
    unfold spiralKey at hp
    dsimp only at hp
    unfold ray rot nextPosition
    dsimp only
    split_ifs at hp <;> dsimp only at hp <;> constructor <;>
      split_ifs <;> unfold spiralKey <;>
      dsimp only [Prod.fst_sub, Prod.snd_sub] <;> split_ifs <;> dsimp only <;> omega

  have later_block {j i : ℕ} (hj : 2 ≤ j) (hi : j < i)
      (e : Adjacent (position j) (position i)) :
      let d := ray (position j)
      position i - position j = d ∨ position i - position j = rot d ∨
        position i - position j = rot (rot d) ∨ position i - position j = -d := by
    have hd : ray (position j) ∈ dirs := dir_mem.mp (adjacent_succ j)
    have ex (v : ℤ × ℤ) (h : ¬ before (position j) (position j - v)) :
        position i - position j ≠ -v := by
      intro he
      apply h
      rw [show position j - v = position i by rw [sub_eq_iff_eq_add.mp he]; abel]
      exact earlier hi
    have ban := blocked (position j) (earlier (j := 1) hj)
    exact (direction_cases _ hd _ (dir_mem.mp e)).imp_right fun h => h.imp_right fun h =>
      h.imp_right fun h => h.resolve_right (not_or.mpr ⟨ex _ ban.1, ex _ ban.2⟩)

  have later_four (j : ℕ) (hj : 2 ≤ j) (T : Finset ℕ)
      (h : ∀ i ∈ T, j < i ∧ Adjacent (position j) (position i)) : T.card ≤ 4 := by
    let d := ray (position j)
    let A := [d, rot d, rot (rot d), -d]
    have sub : T.image (fun i => position i - position j) ⊆ A.toFinset := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      simpa [A,d] using later_block hj (h i hi).1 (h i hi).2
    rw [← Finset.card_image_of_injective T (show Function.Injective
      (fun i => position i - position j) from offset_inj j)]
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

  -- At a corner, the next cell starts a straight run, while the cell opposite
  -- the spiral direction is itself approached along the preceding side.
  let corner (p : ℤ × ℤ) : Prop :=
    let (x,y) := p
    if 0 < x ∧ -x < y ∧ y < 0 then x+y = 1
    else if 0 < x ∧ 0 ≤ y then y = 0
    else if x ≤ 0 ∧ 0 < x+y then x = 0
    else if x < 0 ∧ 0 < y then x+y = 0
    else if x < 0 then y = 0
    else x = 0

  let stepPos (p : ℤ × ℤ) := nextPosition p.1 p.2

  have corner_props (p : ℤ × ℤ) (hp : before (2,-1) p) :
      let d := ray p
      (¬ corner p → stepPos (p-d) = p) ∧
      (corner p → ray (p+d) = d ∧ stepPos (p-d-rot d) = p-d) := by
    obtain ⟨x,y⟩ := p
    unfold before at hp
    rw [show spiralKey (2,-1) = (2,1) by unfold spiralKey; decide] at hp
    unfold spiralKey at hp
    unfold corner ray stepPos rot nextPosition
    dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hp ⊢
    split_ifs at hp <;> dsimp only at hp <;>
      refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩ <;>
      split_ifs at h ⊢ <;>
      simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hp h ⊢ <;>
      omega

  have rot_three (d : ℤ × ℤ) : rot (rot (rot d)) = -d := by
    ext <;> simp [rot]

  have rot_neg (d : ℤ × ℤ) : rot (-d) = -rot d := by
    ext <;> simp [rot]
    ring

  -- Outside the first layer, just three second steps remain.
  have outer_steps {p q r : ℤ × ℤ} (h : Adjacent p q) (e : Adjacent q r)
      (ne : r ≠ p) (far : ¬Adjacent p r) :
      let v := q-p
      r-p = v+v ∨ r-p = v+rot v ∨ r-p = v-rot (rot v) := by
    have all : ∀ v ∈ dirs, ∀ w ∈ dirs, v+w ≠ 0 → v+w ∉ dirs →
        v+w = v+v ∨ v+w = v+rot v ∨ v+w = v-rot (rot v) := by unfold dirs rot; decide +kernel
    have hs := all _ (dir_mem.mp h) _ (dir_mem.mp e)
    rw [show q-p+(r-q) = r-p by abel] at hs
    exact hs (sub_ne_zero.mpr ne) (fun d => far (dir_mem.mpr d))

  have cross_adj {x y z : ℤ × ℤ} (h : Adjacent x y)
      (e : z - x = rot (y - x)) : Adjacent y z := by
    unfold Adjacent at h ⊢
    unfold rot at e
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e ⊢
    omega

  have forward_ban {d : ℤ × ℤ} (hd : d ≠ 0) :
      ¬ (-rot (rot d) = d ∨ -rot (rot d) = rot d ∨
        -rot (rot d) = rot (rot d) ∨ -rot (rot d) = -d) := by
    unfold rot
    simp only [ne_eq, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at hd ⊢
    omega

  -- No two consecutive directions around p can carry a multiple of q.
  have ban_consecutive {a : ℕ → ℕ} (hgreedy : ∀ i, 0 < i →
      IsLeast {v : ℕ | Eligible a i v} (a i)) {q : ℕ} (hq : q.Prime) (p : ℤ × ℤ) :
      let mid := fun z => ∃ k, Adjacent p (position k) ∧ q ∣ a k ∧ position k - p = z
      ∀ z, mid z → ¬ mid (rot z) := by
    intro mid z hz
    obtain ⟨k,hk,hqk,rfl⟩ := hz
    rintro ⟨l,_,hql,he⟩
    have e := cross_adj hk he
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hql,hqk⟩)
        ((hgreedy l (by omega)).1.2.2 k hkl e)
    · unfold Adjacent at e
      omega
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqk,hql⟩)
        ((hgreedy k (by omega)).1.2.2 l hlk (adj_symm e))

  have not_back {j i : ℕ} (h : j < i) (e : stepPos (position i) = position j) : False := by
    have he : position (i+1) = position j := e
    have := position_injective he
    omega

  /- Intermediate cells all carry q, so no two consecutive directions can
  both be used as first steps of two-edge paths. Away from a corner there
  are three direct neighbors and at most two triples of outer cells. At a
  corner the direct count rises to four but one of the triples loses a cell. -/
  have later_nine {a : ℕ → ℕ} (hgreedy : ∀ i, 0 < i →
      IsLeast {v : ℕ | Eligible a i v} (a i)) {q : ℕ} (hq : q.Prime)
      (j : ℕ) (hj : 8 ≤ j) (T : Finset ℕ)
      (h : ∀ i ∈ T, j < i ∧ (Adjacent (position j) (position i) ∨
        ∃ l, j < l ∧ l < i ∧ q ∣ a l ∧ Adjacent (position j) (position l) ∧
          Adjacent (position l) (position i))) : T.card ≤ 9 := by
    classical
    let p := position j
    let d := ray p
    let u := rot d
    let v := rot u
    have turns := corner_props p (earlier (j := 7) hj)
    have rev {i : ℕ} (hi : j < i) (he : position i - p = -d) : corner p := by
      by_contra hn
      apply not_back hi
      rw [show position i = p-d by rw [sub_eq_iff_eq_add.mp he]; abel]
      exact turns.1 hn
    let mid := fun z => ∃ k, Adjacent p (position k) ∧ q ∣ a k ∧ position k - p = z
    have ban := ban_consecutive hgreedy hq p
    dsimp only at ban
    let A := if corner p then [d,u,v,-d] else [d,u,v]
    let B := if mid u then [u+u,u+v,u+d] else
      if corner p then [d+d,d+u] else [d+d,d+u,d-v]
    let C := if mid v then [v+v,v-d,v+u] else [-d-d,v-d]
    have size : (A ++ B ++ C).length ≤ 9 := by
      by_cases h₁ : mid u
      · have h₂ : ¬ mid v := ban u h₁
        by_cases hc : corner p <;> simp [A,B,C,hc,h₁,h₂]
      · by_cases hc : corner p <;> by_cases h₂ : mid v <;> simp [A,B,C,hc,h₁,h₂]
    rw [← Finset.card_image_of_injective T (show Function.Injective
      (fun i => position i - p) from offset_inj j)]
    apply le_trans _ (le_trans (List.toFinset_card_le (A ++ B ++ C)) size)
    apply Finset.card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    simp only [List.mem_toFinset, List.mem_append]
    obtain ⟨hji,he⟩ := h i hi
    by_cases e : Adjacent p (position i)
    · left; left
      have he : position i - p = d ∨ position i - p = u ∨ position i - p = v ∨
          position i - p = -d := later_block (by omega) hji e
      by_cases hc : corner p
      · simpa [A,hc] using he
      · simp [A,hc]
        exact he.imp_right fun h => h.imp_right fun h => h.resolve_right fun h => hc (rev hji h)
    obtain ⟨l,hjl,hli,hql,h₁,h₂⟩ := he.resolve_left e
    change Adjacent p (position l) at h₁
    have ne : position i ≠ p := fun h => hji.ne' (position_injective h)
    have out := outer_steps h₁ h₂ ne e
    dsimp only at out
    have hm : mid (position l - p) := ⟨l,h₁,hql,rfl⟩
    have hl : position l - p = d ∨ position l - p = u ∨ position l - p = v ∨
        position l - p = -d := later_block (by omega) hjl h₁
    rcases hl with h | h | h | h <;> rw [h] at hm out
    · left; right
      have hu : ¬ mid u := ban d hm
      by_cases hc : corner p
      · have hind : position i - p ≠ d-v := by
          intro he
          have hd : d ≠ 0 := by
            change position (j+1) - position j ≠ 0
            exact sub_ne_zero.mpr fun h => by have := position_injective h; omega
          have eq : position l = p+d := by rw [sub_eq_iff_eq_add.mp h, add_comm]
          have hn : ray (position l) = d := by rw [eq]; exact (turns.2 hc).1
          have step := later_block (by omega) hli h₂
          dsimp only at step
          have hdir : position i - position l = -v := by
            rw [eq, sub_eq_iff_eq_add.mp he]
            abel
          rw [hn,hdir] at step
          exact forward_ban hd step
        simpa [B,hu,hc,u] using out.imp_right (fun k => k.resolve_right hind)
      · simpa [B,hu,hc,v,u] using out
    · left; right
      simpa [B,hm,v,u,rot_three,sub_neg_eq_add] using out
    · right
      simpa [C,hm,v,u,rot_three,rot_neg,sub_eq_add_neg] using out
    · right
      have hc := rev hjl h
      have hv : ¬ mid v := by
        intro hv
        apply ban v hv
        simpa [v,u,rot_three] using hm
      have hind : position i - p ≠ -d + rot (-d) := by
        intro he
        apply not_back hli
        have ei : position i = p-d-rot d := by
          rw [sub_eq_iff_eq_add.mp he,rot_neg]
          abel
        have el : position l = p-d := by rw [sub_eq_iff_eq_add.mp h]; abel
        rw [ei,el]
        exact (turns.2 hc).2
      simpa [C,hv,v,u,rot_neg,sub_eq_add_neg,add_comm] using
        out.imp_right (fun k => k.resolve_left hind)

  -- Adjacent cells have coprime labels. Among four consecutive later directions,
  -- the multiples of one prime therefore occupy at most two of them.
  have later_two {a : ℕ → ℕ} (hgreedy : ∀ i, 0 < i →
      IsLeast {v : ℕ | Eligible a i v} (a i)) {q : ℕ} (hq : q.Prime)
      (j : ℕ) (hj : 2 ≤ j) (T : Finset ℕ)
      (h : ∀ i ∈ T, j < i ∧ Adjacent (position j) (position i) ∧ q ∣ a i) : T.card ≤ 2 := by
    classical
    let p := position j
    let d := ray p
    let u := rot d
    let v := rot u
    let mid := fun z => ∃ k, Adjacent p (position k) ∧ q ∣ a k ∧ position k - p = z
    have ban := ban_consecutive hgreedy hq p
    dsimp only at ban
    let A := [if mid d then d else u, if mid v then v else -d]
    have sub : T.image (fun i => position i - p) ⊆ A.toFinset := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hji,he,hd⟩ := h i hi
      have hm : mid (position i - p) := ⟨i,he,hd,rfl⟩
      have hl : position i - p = d ∨ position i - p = u ∨ position i - p = v ∨
          position i - p = -d := later_block hj hji he
      simp only [A, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      rcases hl with h | h | h | h <;> rw [h] at hm ⊢
      · exact Or.inl (if_pos hm).symm
      · exact Or.inl (if_neg (fun hd => ban d hd hm)).symm
      · exact Or.inr (if_pos hm).symm
      · exact Or.inr (if_neg (fun hv => ban v hv (by simpa [v,u,rot_three] using hm))).symm
    rw [← Finset.card_image_of_injective T (show Function.Injective
      (fun i => position i - p) from offset_inj j)]
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  exact ⟨earlier_three, later_four, fun _ hg _ hq => later_nine hg hq,
    fun _ hg _ hq => later_two hg hq⟩

theorem earlier_three (i : ℕ) (T : Finset ℕ)
    (h : ∀ j ∈ T, j < i ∧ Adjacent (position j) (position i)) : T.card ≤ 3 :=
  spiral_bounds.1 i T h

private theorem later_four (j : ℕ) (hj : 2 ≤ j) (T : Finset ℕ)
    (h : ∀ i ∈ T, j < i ∧ Adjacent (position j) (position i)) : T.card ≤ 4 :=
  spiral_bounds.2.1 j hj T h

theorem later_nine {a : ℕ → ℕ} (hgreedy : ∀ i, 0 < i →
    IsLeast {v : ℕ | Eligible a i v} (a i)) {q : ℕ} (hq : q.Prime)
    (j : ℕ) (hj : 8 ≤ j) (T : Finset ℕ)
    (h : ∀ i ∈ T, j < i ∧ (Adjacent (position j) (position i) ∨
      ∃ l, j < l ∧ l < i ∧ q ∣ a l ∧ Adjacent (position j) (position l) ∧
        Adjacent (position l) (position i))) : T.card ≤ 9 :=
  spiral_bounds.2.2.1 a hgreedy q hq j hj T h

private theorem later_two {a : ℕ → ℕ} (hgreedy : ∀ i, 0 < i →
    IsLeast {v : ℕ | Eligible a i v} (a i)) {q : ℕ} (hq : q.Prime)
    (j : ℕ) (hj : 2 ≤ j) (T : Finset ℕ)
    (h : ∀ i ∈ T, j < i ∧ Adjacent (position j) (position i) ∧ q ∣ a i) : T.card ≤ 2 :=
  spiral_bounds.2.2.2 a hgreedy q hq j hj T h

open Finset

/-- Count sites reached from a family of earlier labels, ignoring an initial
segment and bounding the number reached from each individual label. -/
private theorem count_covered (J : ℕ) {tag : ℕ → Prop} [DecidablePred tag] {d : ℕ}
    (test : ℕ → Prop) [DecidablePred test]
    (R : ℕ → ℕ → Prop)
    (degree : ∀ j, J ≤ j → ∀ T : Finset ℕ, (∀ i ∈ T, j < i ∧ R j i) → T.card ≤ d)
    (cover : ∃ K : ℕ, ∀ i, K ≤ i → test i → ∃ j, J ≤ j ∧ j < i ∧ tag j ∧ R j i) :
    ∃ C : ℕ, ∀ N : ℕ, ((range N).filter test).card ≤
      C + d * ((range N).filter tag).card := by
  classical
  obtain ⟨C, hC⟩ := cover
  refine ⟨C, fun N => ?_⟩
  let V := (range N).filter tag
  let F := fun j => (range N).filter (fun i => J ≤ j ∧ j < i ∧ R j i)
  have size (j : ℕ) : (F j).card ≤ d := by
    by_cases hj : J ≤ j
    · exact degree j hj _ (fun i h => (mem_filter.mp h).2.2)
    · simp [F, hj]
  have sub : (range N).filter test ⊆ range C ∪ V.biUnion F := by
    intro i hi
    obtain ⟨hi, ht⟩ := mem_filter.mp hi
    rcases lt_or_ge i C with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨j, hj, hji, hd, he⟩ := hC i h ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,
      mem_filter.mpr ⟨mem_range.mpr (hji.trans (mem_range.mp hi)), hd⟩,
      mem_filter.mpr ⟨hi, hj, hji, he⟩⟩)
  calc
    _ ≤ (range C ∪ V.biUnion F).card := card_le_card sub
    _ ≤ (range C).card + (V.biUnion F).card := card_union_le _ _
    _ ≤ (range C).card + ∑ j ∈ V, (F j).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ (range C).card + ∑ _j ∈ V, d := Nat.add_le_add_left (sum_le_sum (fun j _ => size j)) _
    _ = _ := by simp [V, mul_comm]

/-- If the multiples of a prime support are bounded, a large power of its
product never occurs. All sufficiently late cells must have an earlier neighbor
whose label has a prime factor in that support. -/
private theorem blockers {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (hne : s.Nonempty)
    (bad : ¬ ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ p ∈ s, p ∣ a i) :
    ∃ L : ℕ, ∀ i, L ≤ i → ∃ j < i, Adjacent (position j) (position i) ∧
      ∃ p ∈ s, p ∣ a j := by
  push Not at bad
  obtain ⟨B,hB⟩ := bad
  let P := ∏ p ∈ s, p
  let m := P ^ (B+1)
  have hdiv (p : ℕ) (hp : p ∈ s) : p ∣ P := dvd_prod_of_mem (fun p => p) hp
  have Ppos : 0 < P := prod_pos (fun p hp => (hs p hp).pos)
  obtain ⟨r, hr⟩ := hne
  have big : B+1 < m := Nat.lt_pow_self ((hs r hr).one_lt.trans_le (Nat.le_of_dvd Ppos (hdiv r hr)))
  have absent (i : ℕ) : a i ≠ m := by
    intro hi
    obtain ⟨p,hp,hn⟩ := hB i (by omega)
    rw [hi] at hn
    exact hn ((hdiv p hp).trans (dvd_pow_self _ (by omega : B+1 ≠ 0)))
  have bounded : {i | a i ≤ m}.Finite :=
    (Set.finite_Iic m).preimage (label_injective hzero hgreedy).injOn
  obtain ⟨L, hL⟩ := bounded.bddAbove
  refine ⟨L+1, ?_⟩
  intro i hi
  by_contra! h
  have eligible : Eligible a i m := by
    refine ⟨by omega, fun j _ => absent j, ?_⟩
    intro j hj he
    by_contra hnc
    obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpp : p ∣ P := hp.dvd_of_dvd_pow hpm
    obtain ⟨q,hq,hpq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun q => q)).mp hpp
    have eq := (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hpq
    exact h j hj he p (eq.symm ▸ hq) hpj
  have hl : i ≤ L := hL ((hgreedy i (by omega)).2 eligible)
  omega

/-- Discard any one obstructing prime q. All sufficiently late cells remain
covered in two steps by the other primes together. If the first blocker
carries q, then q cannot also divide a label blocking that blocker. -/
theorem cover_except {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    {s : Finset ℕ} {q : ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (hq : Nat.Prime q)
    (bad : ¬ ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ p ∈ insert q s, p ∣ a i) :
    (∃ K : ℕ, ∀ i, K ≤ i → ∃ j, 8 ≤ j ∧ j < i ∧ (∃ p ∈ s, p ∣ a j) ∧
      (Adjacent (position j) (position i) ∨ ∃ l, j < l ∧ l < i ∧ q ∣ a l ∧ Adjacent (position j) (position l) ∧
        Adjacent (position l) (position i))) ∧
    ∃ C : ℕ, ∀ N : ℕ, N ≤ C + 9 * ((range N).filter (fun i => ∃ p ∈ s, p ∣ a i)).card := by
  have primes : ∀ r ∈ insert q s, Nat.Prime r := by simpa [hq] using hs
  obtain ⟨L, hL⟩ := blockers hzero hgreedy primes (by simp) bad
  have step (i : ℕ) (hi : L ≤ i) :
      ∃ j < i, Adjacent (position j) (position i) ∧ ((∃ p ∈ s, p ∣ a j) ∨ q ∣ a j) := by
    obtain ⟨j,hj,e,r,hr,hd⟩ := hL i hi
    refine ⟨j,hj,e,?_⟩
    rcases mem_insert.mp hr with rfl | hr
    · exact Or.inr hd
    · exact Or.inl ⟨r, hr, hd⟩
  obtain ⟨L',hL'⟩ := late_neighbors 8
  obtain ⟨M,hM⟩ := late_neighbors (max 8 (max L L'))
  have cover (i : ℕ) (hi : max M L ≤ i) :
      ∃ j, 8 ≤ j ∧ j < i ∧ (∃ p ∈ s, p ∣ a j) ∧ (Adjacent (position j) (position i) ∨
        ∃ l, j < l ∧ l < i ∧ q ∣ a l ∧ Adjacent (position j) (position l) ∧ Adjacent (position l) (position i)) := by
    obtain ⟨l,hl,e,h⟩ := step i (by omega)
    have hlarge := hM i (by omega) l e
    rcases h with h | h
    · exact ⟨l,by omega,hl,h,Or.inl e⟩
    obtain ⟨j,hj,f,hd⟩ := step l (by omega)
    refine ⟨j,hL' l (by omega) j f,hj.trans hl,?_,Or.inr ⟨l,hj,hl,h,f,e⟩⟩
    exact hd.resolve_right fun hdq => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,h,hdq⟩)
      ((hgreedy l (by omega)).1.2.2 j hj f)
  refine ⟨⟨_,cover⟩, ?_⟩
  have count := count_covered 8 (tag := fun j => ∃ p ∈ s, p ∣ a j) (fun _ => True) _ (later_nine hgreedy hq)
    ⟨_,fun i hi _ => cover i hi⟩
  simpa using count

/-- Failure for p and q forces p into the previous two neighbor layers of
every sufficiently late vertex. This also gives a uniform lower frequency
of multiples of p. Swap p and q for the second bound. -/
theorem pair_failure {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (bad : ¬ ∀ B : ℕ, ∃ i, B ≤ a i ∧ p ∣ a i ∧ q ∣ a i) :
    (∃ K : ℕ, ∀ i, K ≤ i → ∃ j, 8 ≤ j ∧ j < i ∧ p ∣ a j ∧
      (Adjacent (position j) (position i) ∨ ∃ l, j < l ∧ l < i ∧ q ∣ a l ∧ Adjacent (position j) (position l) ∧
        Adjacent (position l) (position i))) ∧
    ∃ C : ℕ, ∀ N : ℕ, N ≤ C + 9 * ((range N).filter (fun i => p ∣ a i)).card := by
  have fail : ¬ ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ r ∈ insert q ({p} : Finset ℕ), r ∣ a i := by
    intro alt
    apply bad
    intro B
    obtain ⟨i,hi,h⟩ := alt B
    exact ⟨i,hi,h p (by simp),h q (by simp)⟩
  simpa using cover_except hzero hgreedy (s := {p}) (by simp [hp]) hq fail

/-- If a support fails, every sufficiently late label containing all but
one of its primes must have that missing prime on an earlier neighbor. -/
theorem extension_failure {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (hsize : 2 ≤ s.card)
    (bad : ¬ ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ p ∈ s, p ∣ a i) :
    ∀ p ∈ s, ∃ C : ℕ, ∀ N : ℕ,
      ((range N).filter (fun i => ∀ q ∈ s.erase p, q ∣ a i)).card ≤
      C + 2 * ((range N).filter (fun i => p ∣ a i)).card := by
  intro p hp
  obtain ⟨L,hL⟩ := blockers hzero hgreedy hs ⟨p,hp⟩ bad
  obtain ⟨M,hM⟩ := late_neighbors 2
  obtain ⟨r, hr⟩ : (s.erase p).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have := Finset.card_erase_of_mem hp
    rw [he,Finset.card_empty] at this
    omega
  apply count_covered 2 (tag := fun i => p ∣ a i) _ _
    (later_two hgreedy (hs r (mem_of_mem_erase hr)))
  refine ⟨max M L, ?_⟩
  intro i hi ht
  obtain ⟨j,hj,e,q,hq,hd⟩ := hL i (by omega)
  refine ⟨j,hM i (by omega) j e,hj,?_,e,ht r hr⟩
  by_cases eq : q = p
  · exact eq ▸ hd
  exact ((Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨q,hs q hq,ht q (mem_erase.mpr ⟨eq,hq⟩),hd⟩)
    ((hgreedy i (by omega)).1.2.2 j hj e)).elim

open Finset

/-- Adding a new prime removes precisely the multiples counted by the
old sieve on the shorter interval. -/
private theorem sieve_step (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (p : ℕ) (hp : p.Prime) (hpS : p ∉ S) (x : ℕ) :
    let good (T : Finset ℕ) (y : ℕ) := (Icc 1 y).filter (fun a => ∀ q ∈ T, ¬q ∣ a)
    (good (insert p S) x).card + (good S (x / p)).card = (good S x).card := by
  intro good
  have hdiv : (good S (x / p)).card = ((good S x).filter (fun a => p ∣ a)).card := by
    refine card_bij (fun a _ => a * p) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha', ha''⟩ := mem_filter.mp ha
      obtain ⟨ha₀, ha₁⟩ := mem_Icc.mp ha'
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos ha₀ hp.pos, (Nat.le_div_iff_mul_le hp.pos).1 ha₁⟩, ?_⟩, dvd_mul_left _ _⟩
      intro q hq
      have hn : ¬q ∣ p := fun d => hpS ((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp d ▸ hq)
      exact (hS q hq).not_dvd_mul (ha'' q hq) hn
    · intro a ha b hb he
      exact Nat.eq_of_mul_eq_mul_right hp.pos he
    · intro b hb
      obtain ⟨hb', hd⟩ := mem_filter.mp hb
      obtain ⟨a, ha⟩ := hd
      rw [mul_comm] at ha
      subst b
      obtain ⟨hb₀, hb₁⟩ := mem_filter.mp hb'
      obtain ⟨hb₂, hb₃⟩ := mem_Icc.mp hb₀
      have hapos : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at hb₂)
      exact ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨hapos, (Nat.le_div_iff_mul_le hp.pos).2 hb₃⟩,
        fun q hq h => hb₁ q hq (h.trans (dvd_mul_right a p))⟩, rfl⟩
  have hkeep : good (insert p S) x = (good S x).filter (fun a => ¬p ∣ a) := by
    ext a
    simp [good, and_left_comm, and_comm, and_assoc]
  rw [hdiv, hkeep, add_comm, card_filter_add_card_filter_not]

/-- Each new prime doubles the previous error and introduces less than
one extra unit of rounding error. -/
private theorem sieve_error (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (x : ℕ) :
    let good := (Icc 1 x).filter (fun a => ∀ p ∈ S, ¬p ∣ a)
    let w := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    |(good.card : ℝ) - x * w| ≤ (2 : ℝ) ^ S.card - 1 := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := hS p (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    let w := ∏ q ∈ S, (1 - (q : ℝ)⁻¹)
    have h₀ (q : ℕ) (hq : q ∈ S) : 0 ≤ 1 - (q : ℝ)⁻¹ := by
      have h : (1 : ℝ) ≤ q := by exact_mod_cast (hS' q hq).one_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
    have hw : 0 ≤ w := prod_nonneg h₀
    have hw' : w ≤ 1 := prod_le_one h₀ (fun q _ => sub_le_self _ (by positivity))
    have hr : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hfloor : ((x / p : ℕ) : ℝ) ≤ x * (p : ℝ)⁻¹ ∧
        x * (p : ℝ)⁻¹ ≤ ((x / p : ℕ) : ℝ) + 1 := by
      rw [← div_eq_mul_inv, le_div_iff₀ hr, div_le_iff₀ hr]
      constructor
      · exact_mod_cast Nat.div_mul_le_self x p
      · have hx : x ≤ (x / p + 1) * p := by
          rw [add_mul, one_mul, mul_comm]
          have := Nat.mod_lt x hp.pos
          have := Nat.div_add_mod x p
          omega
        exact_mod_cast hx
    have ha := mul_le_mul_of_nonneg_right hfloor.1 hw
    have hb := mul_le_mul_of_nonneg_right hfloor.2 hw
    have hu := abs_le.mp (ih hS' x)
    have hv := abs_le.mp (ih hS' (x / p))
    have hcount := congrArg (fun n : ℕ => (n : ℝ)) (sieve_step S hS' p hp hpS x)
    dsimp only at hcount ⊢
    rw [Nat.cast_add] at hcount
    rw [prod_insert hpS, card_insert_of_notMem hpS, pow_succ, abs_le]
    dsimp only [w] at ha hb hw'
    constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2, hcount, ha, hb, hw']

private theorem totient_product_real (D : ℕ) :
    (D.totient : ℝ) = D * ∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹) := by
  simpa using congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors D)

/-- An explicit cutoff supplies at least n positive integers coprime to D. -/
theorem coprime_supply (D n : ℕ) (hD : 0 < D) :
    ∃ x : ℕ, (x : ℝ) ≤ ((n : ℝ) + 2 ^ D.primeFactors.card) * ((D : ℝ) / D.totient) ∧
      n ≤ ((Icc 1 x).filter (Nat.Coprime D)).card := by
  let e := (2 : ℝ) ^ D.primeFactors.card
  let z := ((n : ℝ) + e) * ((D : ℝ) / D.totient)
  let x := ⌊z⌋₊
  have hφ : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hz : 0 ≤ z := by dsimp only [z, e]; positivity
  refine ⟨x, Nat.floor_le hz, ?_⟩
  have hf : z < (x : ℝ) + 1 := Nat.lt_floor_add_one _
  have g : (Icc 1 x).filter (fun a => ∀ p ∈ D.primeFactors, ¬p ∣ a) =
      (Icc 1 x).filter (Nat.Coprime D) := by
    apply filter_congr
    intro a _
    rw [← not_not (a := D.Coprime a), Nat.Prime.not_coprime_iff_dvd]
    simp only [Nat.mem_primeFactors]
    grind
  have h := sieve_error D.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) x
  dsimp only at h
  rw [g] at h
  let w := ∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹)
  have heq : w = (D.totient : ℝ) / D := by
    rw [eq_div_iff hd.ne', mul_comm, totient_product_real]
  have hw : 0 ≤ w := by rw [heq]; positivity
  have hw' : w ≤ 1 := by
    rw [heq, div_le_one hd]
    exact_mod_cast D.totient_le
  have hc : z * w = (n : ℝ) + e := by
    rw [heq]
    dsimp only [z]
    field_simp
  have ht := mul_le_mul_of_nonneg_right hf.le hw
  have hl := (abs_le.mp h).1
  change -(e - 1) ≤ _ - (x : ℝ) * w at hl
  have hcard : (n : ℝ) ≤ ((Icc 1 x).filter (Nat.Coprime D)).card := by
    linarith only [hl, ht, hc, hw']
  exact_mod_cast hcard

/-- Charge one factor r to each prime divisor at least r. All smaller
prime divisors together cost at most r^r. -/
private theorem prime_factor_cost (r : ℕ) (hr : 1 ≤ r) (D : ℕ) (hD : 0 < D) :
    r ^ D.primeFactors.card ≤ r ^ r * D := by
  let T := D.primeFactors.filter (fun p => p < r)
  have hc : T.card ≤ r := by
    have hs : T ⊆ range r := fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact (card_le_card hs).trans (card_range r).le
  have hb : r ^ T.card ≤ r ^ r := Nat.pow_le_pow_right hr hc
  have hf : (∏ p ∈ D.primeFactors, p) ≤ D := Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
  refine le_trans ?_ (Nat.mul_le_mul hb hf)
  dsimp only [T]
  rw [← prod_const, ← prod_const, prod_filter, ← prod_mul_distrib]
  apply prod_le_prod'
  intro p hp
  have h := Nat.pos_of_mem_primeFactors hp
  split_ifs with hlt
  · exact Nat.le_mul_of_pos_right _ h
  · simpa using Nat.le_of_not_gt hlt

theorem omega_bound :
    ∃ B : ℕ, ∀ D : ℕ, 0 < D → (2 ^ D.primeFactors.card) ^ 24 ≤ B * D := by
  refine ⟨(2 ^ 24) ^ (2 ^ 24), fun D hD => ?_⟩
  rw [← pow_mul, Nat.mul_comm D.primeFactors.card 24, pow_mul]
  exact prime_factor_cost (2 ^ 24) (by decide) D hD

/-- Each reciprocal prime factor in the totient ratio costs at most two. -/
private theorem ratio_le_pow (D : ℕ) (hD : 0 < D) :
    (D : ℝ) / D.totient ≤ (2 : ℝ) ^ D.primeFactors.card := by
  have hφ : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  rw [div_le_iff₀ hφ, totient_product_real, mul_left_comm]
  apply le_mul_of_one_le_right (by positivity)
  rw [← prod_const, ← prod_mul_distrib]
  apply one_le_prod
  intro p hp
  have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h
  rw [one_div] at hi
  linarith


open OMA.S_oeis_a363938

/-- Boundedly many quadratic-size neighbors have a sublinear sieve error.
At most n of the first N available values can already be occupied. -/
theorem greedy_bound (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ → ℕ, ∀ n : ℕ, n < N →
      IsLeast {v | Eligible a n v} (a n) →
      ∀ S : Finset ℕ, S.card ≤ 6 →
      (∀ j < n, Adjacent (position j) (position n) → j ∈ S) →
      (∀ j ∈ S, 0 < a j ∧ a j ≤ C * N ^ 2) →
      let D := ∏ j ∈ S, a j
      (a n : ℝ) ≤ (101/100) * (N : ℝ) * ((D : ℝ) / D.totient) ∧
        (D : ℝ) / D.totient ≤ N := by
  obtain ⟨B, hB⟩ := omega_bound
  refine ⟨100^24 * B * (C + 1) ^ 6 + 1, ?_⟩
  intro N hN a n hn hleast S hs hadj ha D
  have hn₁ : 1 ≤ N := by omega
  have hD : 0 < D := prod_pos (fun j hj => (ha j hj).1)
  have hbig : 1 ≤ (C + 1) * N ^ 2 := by
    have hpos : 0 < N := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hD' : D ≤ (C + 1) ^ 6 * N ^ 12 := by
    calc
      D ≤ ∏ _j ∈ S, (C + 1) * N ^ 2 := by
        exact prod_le_prod' (fun j hj => (ha j hj).2.trans
          (Nat.mul_le_mul_right _ (Nat.le_succ C)))
      _ = ((C + 1) * N ^ 2) ^ S.card := prod_const _
      _ ≤ ((C + 1) * N ^ 2) ^ 6 := Nat.pow_le_pow_right hbig hs
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hω : 100 * 2 ^ D.primeFactors.card ≤ N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 24 ≠ 0)).mp
    calc
      _ = 100^24 * (2 ^ D.primeFactors.card)^24 := mul_pow _ _ _
      _ ≤ 100^24 * (B * D) := Nat.mul_le_mul_left _ (hB _ hD)
      _ ≤ 100^24 * (B * ((C + 1) ^ 6 * N ^ 12)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD')
      _ = 100^24 * B * (C + 1) ^ 6 * N ^ 12 := by simp only [mul_assoc]
      _ ≤ N * N ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ 13 := by rw [pow_succ' N 12]
      _ ≤ N ^ 24 := Nat.pow_le_pow_right hn₁ (by decide)
  have he : 100 * (2 : ℝ) ^ D.primeFactors.card ≤ N := by exact_mod_cast hω
  refine ⟨?_, (ratio_le_pow D hD).trans (by linarith)⟩
  obtain ⟨x, hx, hc⟩ := coprime_supply D N hD
  have hu : ((range n).image a).card < ((Icc 1 x).filter (Nat.Coprime D)).card :=
    (card_image_le.trans (card_range n).le).trans_lt (hn.trans_le hc)
  obtain ⟨u, hu, fresh⟩ := exists_mem_notMem_of_card_lt_card hu
  obtain ⟨hu₀, hu₁⟩ := mem_filter.mp hu
  obtain ⟨upos, ux⟩ := mem_Icc.mp hu₀
  have hel : Eligible a n u := by
    refine ⟨upos, fun j hj e => fresh (mem_image.mpr ⟨j, mem_range.mpr hj, e⟩), ?_⟩
    intro j hj hed
    exact (Nat.coprime_prod_right_iff.mp hu₁.symm) j (hadj j hj hed)
  have hu' : (a n : ℝ) ≤ x := by exact_mod_cast (hleast.2 hel).trans ux
  exact (hu'.trans hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))


private noncomputable def charge (p : ℕ) := (p:ℝ) / ((p-1:ℕ):ℝ)
private noncomputable def cost (n : ℕ) := ∏ p ∈ n.primeFactors with 240 < p, charge p

private theorem charge_one (p : ℕ) (hp : p.Prime) : 1 ≤ charge p := by
  have pm : 0 < p - 1 := by have := hp.one_lt; omega
  apply (le_div_iff₀ (by exact_mod_cast pm : (0:ℝ) < ((p-1:ℕ):ℝ))).mpr
  rw [one_mul]
  exact_mod_cast Nat.sub_le p 1

private theorem cost_nonneg (n : ℕ) : 0 ≤ cost n :=
  prod_nonneg fun _ hp => le_trans zero_le_one
    (charge_one _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))

set_option maxHeartbeats 1300000 in
private theorem small_prime_charge : (∏ p ∈ range 241 with p.Prime, charge p) ≤ 1000/101 := by
  rw [show (range 241).filter Nat.Prime = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239} by decide +kernel]
  norm_num [charge, prod_insert]

/-- Every small prime is charged at most once in the entire neighborhood.
Only primes above 240 contribute to the variable part of the bound. -/
private theorem local_charge (a : ℕ → ℕ) (ha : ∀ j, 0 < a j) (S : Finset ℕ) :
    ((∏ j ∈ S, a j : ℕ) : ℝ) / (∏ j ∈ S, a j).totient ≤
      (1000/101) * ∏ j ∈ S, cost (a j) := by
  let D := ∏ j ∈ S, a j
  have hD : 0 < D := prod_pos (fun i _ => ha i)
  have he : (D : ℝ) / D.totient = ∏ p ∈ D.primeFactors, charge p := by
    unfold charge
    rw [prod_div_distrib]
    have tt := Nat.totient_pos.mpr hD
    have pos : 0 < ∏ p ∈ D.primeFactors, ((p-1:ℕ):ℝ) := by
      apply prod_pos
      intro p hp
      exact_mod_cast (show 0 < p - 1 by have := (Nat.mem_primeFactors.mp hp).1.one_lt; omega)
    rw [div_eq_div_iff (by positivity : (D.totient : ℝ) ≠ 0) pos.ne', mul_comm _ (D.totient:ℝ)]
    simpa only [Nat.cast_mul, Nat.cast_prod] using
      congrArg (fun z : ℕ => (z:ℝ)) (Nat.totient_mul_prod_primeFactors D).symm
  have small : (∏ p ∈ D.primeFactors with ¬240 < p, charge p) ≤ 1000/101 := by
    refine le_trans (prod_le_prod_of_subset_of_one_le ?_ ?_ ?_) small_prime_charge
    · intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩
    · intros; unfold charge; positivity
    · exact fun p hp _ => charge_one p (mem_filter.mp hp).2
  have large : cost D ≤ ∏ j ∈ S, cost (a j) := by
    suffices ∀ T : Finset ℕ, cost (∏ j ∈ T, a j) ≤ ∏ j ∈ T, cost (a j) from this S
    intro T
    induction T using Finset.induction_on with
    | empty => simp [cost]
    | @insert j T hj ih =>
      rw [prod_insert hj, prod_insert hj]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (cost_nonneg _))
      let b := ∏ i ∈ T, a i
      have hb : 0 < b := prod_pos (fun i _ => ha i)
      let P := (a j).primeFactors.filter (fun p => 240 < p)
      let Q := b.primeFactors.filter (fun p => 240 < p)
      have union : cost (a j*b) = ∏ p ∈ P ∪ Q, charge p := by
        unfold cost
        rw [Nat.primeFactors_mul (ha j).ne' hb.ne', filter_union]
      have hi : 1 ≤ ∏ p ∈ P ∩ Q, charge p := by
        apply one_le_prod
        exact fun p hp => charge_one p
          (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_inter.mp hp).1).1)
      change cost (a j*b) ≤ (∏ p ∈ P, charge p) * ∏ p ∈ Q, charge p
      rw [← prod_union_inter]
      exact union.le.trans (le_mul_of_one_le_right
        (union ▸ cost_nonneg (a j*b)) hi)
  change (D:ℝ) / D.totient ≤ _
  rw [he, ← prod_filter_mul_prod_filter_not D.primeFactors (fun p => 240 < p), mul_comm]
  exact mul_le_mul small large (cost_nonneg _) (by norm_num)

open scoped Classical in
/-- Simultaneous strong induction gives both a quadratic bound on every
previous label and a sharper bound with only the local totient ratios. -/
theorem eventual_greedy_ratio (a : ℕ → ℕ) (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v | Eligible a i v} (a i))
    (neighbors_le_six : ∀ (j : ℕ) (T : Finset ℕ),
      (∀ i ∈ T, Adjacent (position j) (position i)) → T.card ≤ 6)
    (adj_symm : ∀ {u v}, Adjacent u v → Adjacent v u) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i < N, (a i : ℝ) ≤ 10 * (N : ℝ) *
      ∏ j ∈ (range i).filter (fun j => Adjacent (position j) (position i)),
        cost (a j) := by
  have ha (j : ℕ) : 0 < a j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h, hzero]
    exact (hgreedy j h).1.1
  obtain ⟨M, hM⟩ := greedy_bound 2
  refine ⟨max 1 M, ?_⟩
  intro N hN
  have hN₁ : 1 ≤ N := by omega
  have hn : 0 < N := by omega
  have hr : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  let T (i : ℕ) := (range i).filter (fun j => Adjacent (position j) (position i))
  have bound (i : ℕ) (hi : i < N) : (a i : ℝ) ≤ 10 * (N : ℝ) *
      (∏ j ∈ T i, cost (a j)) ∧ a i ≤ 2 * N ^ 2 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases Nat.eq_zero_or_pos i with h | h
      · subst i
        simp only [T, range_zero, filter_empty, prod_empty, mul_one, hzero, Nat.cast_one]
        constructor
        · linarith
        · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hs : (T i).card ≤ 6 :=
        neighbors_le_six i _ (fun j hj => adj_symm (mem_filter.mp hj).2)
      have hood (j : ℕ) (hj : j < i) (hadj : Adjacent (position j) (position i)) : j ∈ T i :=
        mem_filter.mpr ⟨mem_range.mpr hj, hadj⟩
      have small (j : ℕ) (hj : j ∈ T i) : 0 < a j ∧ a j ≤ 2 * N ^ 2 := by
        have hji := mem_range.mp (mem_filter.mp hj).1
        exact ⟨ha j, (ih j hji (hji.trans hi)).2⟩
      obtain ⟨hx, hy⟩ := hM N (by omega) a i hi (hgreedy i h) (T i) hs hood small
      constructor
      · have hb := hx.trans (mul_le_mul_of_nonneg_left (local_charge a ha (T i)) (by positivity))
        exact hb.trans_eq (by ring)
      have hz : (a i:ℝ) ≤ 2 * (N:ℝ)^2 := by
        have he := hx.trans (mul_le_mul_of_nonneg_left hy (by positivity))
        nlinarith only [he, sq_nonneg (N:ℝ)]
      exact_mod_cast hz
  intro i hi
  simpa only [Nat.cast_ofNat] using (bound i hi).1

/-- Average a product of local factors over an initial interval by removing
one prime at a time. On multiples of that prime the other factors are unchanged. -/
theorem local_factor_sum (f : ℕ → ℝ) (hf : ∀ p : ℕ, p.Prime → 1 ≤ f p)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (x : ℕ) :
    ∑ n ∈ Ioc 0 x, (∏ p ∈ s, if p ∣ n then f p else 1) ≤
      (x : ℝ) * ∏ p ∈ s, ((f p - 1) / p + 1) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert p s hp ih =>
    have pp := hs p (mem_insert_self _ _)
    have hpos := pp.pos
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    let w (n : ℕ) := ∏ q ∈ s, if q ∣ n then f q else 1
    let B := ∏ q ∈ s, ((f q - 1) / q + 1)
    have B0 : 0 ≤ B := by
      apply prod_nonneg
      intro q hq
      have := sub_nonneg.mpr (hf q (hs' q hq))
      positivity
    have wp (m : ℕ) : w (m*p) = w m := by
      apply prod_congr rfl
      intro q hq
      have hn : ¬q ∣ p := by
        intro h
        have hqp : q = p := (Nat.prime_dvd_prime_iff_eq (hs' q hq) pp).mp h
        exact hp (hqp ▸ hq)
      simp only [(hs' q hq).dvd_mul, hn, or_false]
    have multiples : (∑ n ∈ Ioc 0 x with p ∣ n, w n) = ∑ m ∈ Ioc 0 (x/p), w m := by
      symm
      refine sum_bij (fun m _ => m*p) ?_ ?_ ?_ (fun m _ => (wp m).symm)
      · intro m hm
        obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hl hpos, (Nat.le_div_iff_mul_le hpos).mp hu⟩,
          dvd_mul_left _ _⟩
      · intro m _ n _ he
        exact Nat.eq_of_mul_eq_mul_right hpos he
      · intro n hn
        obtain ⟨hn,hd⟩ := mem_filter.mp hn
        obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
        have he := Nat.div_mul_cancel hd
        refine ⟨n/p, mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hpos).mpr (he.trans_le hu)⟩, he⟩
        exact Nat.div_pos (Nat.le_of_dvd hl hd) hpos
    have d0 := sub_nonneg.mpr (hf p pp)
    have hpR : 0 < (p:ℝ) := by exact_mod_cast hpos
    have hd : ((x / p : ℕ) : ℝ) ≤ (x:ℝ)/p := by
      apply (le_div_iff₀ hpR).mpr
      exact_mod_cast Nat.div_mul_le_self x p
    have hdv : (∑ n ∈ Ioc 0 x with p ∣ n, w n) ≤ (x:ℝ)/p * B := by
      rw [multiples]
      exact (ih hs' _).trans (mul_le_mul_of_nonneg_right hd B0)
    calc
      _ = ∑ n ∈ Ioc 0 x, (w n + (f p - 1) * (if p ∣ n then w n else 0)) := by
        refine sum_congr rfl fun n _ => ?_
        rw [prod_insert hp]
        change (if p ∣ n then f p else 1) * w n = _
        by_cases h : p ∣ n <;> simp only [h, if_true, if_false] <;> ring
      _ = (∑ n ∈ Ioc 0 x, w n) + (f p - 1) * ∑ n ∈ Ioc 0 x with p ∣ n, w n := by
        rw [sum_add_distrib, ← mul_sum, sum_filter]
      _ ≤ (x:ℝ) * B + (f p - 1) * ((x:ℝ)/p * B) :=
        add_le_add (ih hs' x) (mul_le_mul_of_nonneg_left hdv d0)
      _ = _ := by
        rw [prod_insert hp]
        change _ = (x:ℝ) * (((f p - 1) / p + 1) * B)
        ring


set_option maxHeartbeats 1200000 in
/-- Removing the small primes allows us to take a much higher moment.
At each prime p the mean excess is bounded by 1912/(p*(p-1)). -/
theorem cost_moment (x : ℕ) :
    ∑ n ∈ Ioc 0 x, (cost n)^522 ≤ (81:ℝ) * x := by
  let f (p : ℕ) := (charge p)^522
  let w (p : ℕ) := (f p - 1) / p + 1
  have hf (p : ℕ) (hp : p.Prime) : 1 ≤ f p := one_le_pow₀ (charge_one p hp)
  let g (p : ℕ) := 1 / ((p:ℝ)-1) - 1 / (p:ℝ)
  have large (p : ℕ) (hp : 241 ≤ p) : w p ≤ Real.exp (1912 * g p) := by
    have hp' : (241:ℝ) ≤ p := by exact_mod_cast hp
    have p0 : 0 < (p:ℝ) := by linarith
    have pm : 0 < (p:ℝ)-1 := by linarith
    let b := (p:ℝ) / (p - 1 : ℝ)
    have hb : 1 ≤ b := (le_div_iff₀ pm).mpr (by linarith)
    have hu : b ≤ 241/240 := (div_le_iff₀ pm).mpr (by linarith)
    have he : f p = b^522 := by
      simp only [f, charge, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, b]
    have hs : ∑ i ∈ range 522, b ^ i ≤ 1912 := by
      calc
        _ ≤ ∑ i ∈ range 522, (241/240 : ℝ)^i := by
          exact sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) hu i
        _ ≤ _ := by
          rw [geom_sum_eq (by norm_num : (241/240:ℝ) ≠ 1)]
          have p87 : (241/240:ℝ)^87 ≤ 36/25 := by norm_num
          have p522 := pow_le_pow_left₀ (by positivity) p87 6
          rw [← pow_mul] at p522
          norm_num only [Nat.reduceMul] at p522
          apply (div_le_iff₀ (by norm_num : (0:ℝ) < 241/240-1)).mpr
          exact sub_le_iff_le_add.mpr (p522.trans (by norm_num))
    have hh : (b - 1) / p = g p := by
      dsimp [b,g]
      field_simp
    unfold w
    apply le_trans _ (Real.add_one_le_exp _)
    rw [he, ← geom_sum_mul, mul_div_assoc, ← hh]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hs
      (div_nonneg (sub_nonneg.mpr hb) p0.le)) _
  let M := max x 240 + 1
  let s := (range M).filter (fun p => p.Prime ∧ 240 < p)
  have hM : 240 ≤ M := by dsimp [M]; omega
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp hp).2.1
  have inc : s ⊆ Ico 241 M := fun _ h =>
    mem_Ico.mpr ⟨(mem_filter.mp h).2.2, mem_range.mp (mem_filter.mp h).1⟩
  have bound : ∑ p ∈ Ico 240 M, g p ≤ 1 / 239 := by
    have telesc : ∑ p ∈ Ico 240 M, g p =
          -(1 / ((M:ℝ)-1)) - -(1 / (((240:ℕ):ℝ) - 1)) := by
        convert sum_Ico_sub (fun n => -(1 / ((n:ℝ)-1))) hM using 1
        refine sum_congr rfl fun p _ => ?_
        simp [g, sub_eq_add_neg, add_comm]
    rw [telesc]
    have h : 0 < (M:ℝ)-1 := by
      have : (240:ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have h' := one_div_pos.mpr h
    norm_num
    linarith
  have total : ∑ p ∈ s, g p ≤ 1 / 478 := by
    let T := s.image (fun p => p-1)
    have dis : Disjoint s T := by
      refine disjoint_left.mpr ?_
      intro p hp ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      have ohp := (hs _ hp).eq_two_or_odd
      have ohq := (hs _ hq).eq_two_or_odd
      have hh := (mem_Ico.mp (inc hq)).1
      omega
    have low : ∑ p ∈ s, g p ≤ ∑ p ∈ T, g p := by
      unfold T
      rw [sum_image]
      · refine sum_le_sum ?_
        intro p hp
        have big : (241:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp (inc hp)).1
        have po : 0 < (p:ℝ) := by linarith
        have p1 : 0 < (p:ℝ)-1 := by linarith
        have p2 : 0 < (p:ℝ)-1-1 := by linarith
        unfold g
        rw [Nat.cast_sub (by have := (mem_Ico.mp (inc hp)).1; omega : 1 ≤ p),Nat.cast_one]
        field_simp
        linarith
      · intro p hp q hq h
        have := (mem_Ico.mp (inc hp)).1
        have := (mem_Ico.mp (inc hq)).1
        dsimp only at h
        omega
    have sub : s ∪ T ⊆ Ico 240 M := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · obtain ⟨h₁,h₂⟩ := mem_Ico.mp (inc h)
        exact mem_Ico.mpr ⟨by omega,h₂⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (inc hq)
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have sum : ∑ p ∈ s ∪ T, g p ≤ ∑ p ∈ Ico 240 M, g p := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      have : (240:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    rw [sum_union dis] at sum
    linarith only [low, sum, bound]
  have hprod : (∏ p ∈ s, w p) ≤ 81 := by
    calc
      _ ≤ ∏ p ∈ s, Real.exp (1912 * g p) := by
        apply prod_le_prod
        · intro p hp
          have := sub_nonneg.mpr (hf p (hs p hp))
          dsimp [w]
          positivity
        · exact fun p hp => large p (mem_Ico.mp (inc hp)).1
      _ ≤ Real.exp 4 := by
        rw [← Real.exp_sum, ← mul_sum]
        exact Real.exp_monotone (by linarith only [total])
      _ ≤ _ := by
        have e := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
        rw [← Real.exp_nat_mul] at e
        norm_num at e
        exact e
  have hn (n : ℕ) (hn : n ∈ Ioc 0 x) :
      (cost n)^522 = ∏ p ∈ s, if p ∣ n then f p else 1 := by
    obtain ⟨n0,nx⟩ := mem_Ioc.mp hn
    have seteq : s.filter (fun p => p ∣ n) = n.primeFactors.filter (fun p => 240 < p) := by
      ext p
      simp only [s, mem_filter, mem_range, Nat.mem_primeFactors]
      constructor
      · exact fun ⟨⟨_,h,hp⟩,hd⟩ => ⟨⟨h,hd,n0.ne'⟩,hp⟩
      · rintro ⟨⟨h,hd,_⟩,hp⟩
        have := Nat.le_of_dvd n0 hd
        exact ⟨⟨by dsimp [M]; omega,h,hp⟩,hd⟩
    rw [← prod_filter, seteq, cost, ← prod_pow]
  rw [sum_congr rfl hn, mul_comm (81:ℝ)]
  exact (local_factor_sum f hf s hs x).trans
    (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg x))

open Finset
open scoped Classical

/-- A very large label needs an earlier neighbor with a large contribution
from primes above 240. There are at most three earlier neighbors. -/
theorem large_neighbor (a : ℕ → ℕ) (s : Finset ℕ) (hs : s.card ≤ 3)
    (K : ℕ) (hk : 10 ≤ K)
    (h : (K:ℝ) < 10 * ∏ j ∈ s, (cost (a j))) :
    ∃ j ∈ s, (K:ℝ)^174 < 10^174 * (cost (a j))^522 := by
  by_contra! hno
  have K2 : (10:ℝ) ≤ K := by exact_mod_cast hk
  let L : ℝ := (K:ℝ)^174 / 10^174
  have hL : 1 ≤ L := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) K2 174
    dsimp [L]
    linarith
  have hprod : (∏ j ∈ s, (cost (a j)))^522 ≤ L^3 := by
    rw [← prod_pow]
    calc
      _ ≤ ∏ _j ∈ s, L := by
        apply prod_le_prod
        · intro i _
          exact pow_nonneg (cost_nonneg _) _
        · intro i hi
          apply (le_div_iff₀ (by positivity : 0 < (10:ℝ)^174)).mpr
          rw [mul_comm]
          exact hno i hi
      _ ≤ _ := by
        rw [prod_const]
        exact pow_le_pow_right₀ hL hs
  have hh := pow_lt_pow_left₀ h (Nat.cast_nonneg K) (by decide : (522:ℕ) ≠ 0)
  rw [mul_pow] at hh
  have hhh := hh.trans_le (mul_le_mul_of_nonneg_left hprod (by norm_num))
  apply hhh.ne
  dsimp [L]
  rw [div_pow, ← pow_mul, ← pow_mul, show 174*3 = 522 by decide,
    mul_div_cancel₀ _ (by positivity)]

/-- Every label with a large local cost contributes to a bounded moment.
Truncate at 3KN so the count can be combined with a bound on the longer tail. -/
theorem exceptional_count {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    {C : ℕ} (hm : ∀ x : ℕ, ∑ n ∈ Ioc 0 x, (cost n)^522 ≤ (C:ℝ) * x)
    (N K : ℕ) (hK : 10 ≤ K) :
    (((range N).filter (fun j => a j ≤ 3*K*N ∧
        (K:ℝ)^174 < 10^174 * (cost (a j))^522)).card : ℝ)
      ≤ 3 * 10^174 * (C:ℝ) * N / (K:ℝ)^173 := by
  let T := (range N).filter (fun j => a j ≤ 3*K*N ∧
      (K:ℝ)^174 < 10^174 * (cost (a j))^522)
  let g (n : ℕ) := (cost n)^522
  have inc : T.image a ⊆ Ioc 0 (3*K*N) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨ha j,(mem_filter.mp hj).2.1⟩
  have total : ∑ j ∈ T, g (a j) ≤ (C:ℝ) * ((3*K*N:ℕ):ℝ) := by
    rw [← sum_image (f := g) hinj.injOn]
    exact (sum_le_sum_of_subset_of_nonneg inc (by intros; dsimp [g]; positivity)).trans (hm _)
  have hc : (T.card:ℝ) * (K:ℝ)^174 ≤ 10^174 * ((C:ℝ) * ((3*K*N:ℕ):ℝ)) := by
    calc
      _ = ∑ _j ∈ T, (K:ℝ)^174 := by simp
      _ ≤ ∑ j ∈ T, 10^174 * g (a j) := sum_le_sum fun j hj => (mem_filter.mp hj).2.2.le
      _ ≤ _ := by rw [← mul_sum]; gcongr
  push_cast at hc
  have kp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  apply (le_div_iff₀ (pow_pos kp 173)).mpr
  apply le_of_mul_le_mul_right _ kp
  change (T.card:ℝ) * (K:ℝ)^173 * (K:ℝ) ≤ _
  linarith only [hc]

theorem greedy_tail_step {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    {C : ℕ} (hm : ∀ x : ℕ, ∑ n ∈ Ioc 0 x, (cost n)^522 ≤ (C:ℝ) * x)
    (R : ℕ → ℕ → Prop) (degree : ∀ j (T : Finset ℕ), (∀ i ∈ T, R j i) → T.card ≤ 6)
    (reverse : ∀ i (T : Finset ℕ), (∀ j ∈ T, j < i ∧ R j i) → T.card ≤ 3)
    (N : ℕ) (hg : ∀ i < N, (a i : ℝ) ≤ 10 * (N : ℝ) *
      ∏ j ∈ (range i).filter (fun j => R j i), (cost (a j)))
    (K : ℕ) (hK : 10 ≤ K) :
    (((range N).filter (fun i => K*N < a i)).card:ℝ) ≤
      6 * (((range N).filter (fun i => 3*K*N < a i)).card:ℝ) +
        ((18*10^174*C:ℕ):ℝ) * N / (K:ℝ)^173 := by
  let S := (range N).filter (fun i => K*N < a i)
  let U := (range N).filter (fun j => 3*K*N < a j)
  let T := (range N).filter (fun j => a j ≤ 3*K*N ∧
      (K:ℝ)^174 < 10^174 * (cost (a j))^522)
  let neigh (j : ℕ) := (range N).filter (R j)
  have cover : S ⊆ (U ∪ T).biUnion neigh := by
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    have hlt := mem_range.mp hi
    let s := (range i).filter (fun j => R j i)
    have hsmall : s.card ≤ 3 := reverse i s (fun j hj =>
      ⟨mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
    have hb : (K:ℝ) < 10 * ∏ j ∈ s, (cost (a j)) := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) N)
      have hi' : (K:ℝ) * N < a i := by exact_mod_cast hl
      exact hi'.trans_le ((hg i hlt).trans_eq (by dsimp only [s]; ring))
    obtain ⟨j,hj,hj'⟩ := large_neighbor a s hsmall K hK hb
    obtain ⟨hj,hr⟩ := mem_filter.mp hj
    have hjN := mem_range.mpr ((mem_range.mp hj).trans hlt)
    refine mem_biUnion.mpr ⟨j,mem_union.mpr ?_,mem_filter.mpr ⟨hi,hr⟩⟩
    rcases lt_or_ge (3*K*N) (a j) with h | h
    · exact Or.inl (mem_filter.mpr ⟨hjN,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hjN,h,hj'⟩)
  have hc : S.card ≤ 6 * (U.card + T.card) := by
    calc
      _ ≤ ((U ∪ T).biUnion neigh).card := card_le_card cover
      _ ≤ ∑ j ∈ U ∪ T, (neigh j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ U ∪ T, 6 := sum_le_sum fun j _ =>
        degree j (neigh j) (fun i hi => (mem_filter.mp hi).2)
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left 6 (card_union_le _ _)
  have hcr : (S.card:ℝ) ≤ 6 * ((U.card:ℝ) + T.card) := by exact_mod_cast hc
  have ht : (T.card:ℝ) ≤ 3 * 10^174 * (C:ℝ) * N / (K:ℝ)^173 := exceptional_count ha hinj hm N K hK
  apply hcr.trans
  change _ ≤ 6 * (U.card:ℝ) + _
  push_cast
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

open Filter

/-- Iterate toward the cutoff. The rescaled tail contracts by 6/3^173 at each step. -/
theorem tail_bound_sharp {N : ℕ} {F : ℕ → ℕ}
    (hz : ∀ᶠ K in atTop, F K = 0)
    (hrec : ∀ K : ℕ, 10 ≤ K →
      (F K : ℝ) ≤ 6 * (F (3 * K) : ℝ) + 1458 * (N : ℝ) * 10^174 / (K : ℝ)^173)
    {K : ℕ} (hK : 10 ≤ K) :
    (F K : ℝ) ≤ 1500 * (N : ℝ) * 10^174 / (K : ℝ)^173 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hz
  have aux (j k : ℕ) (hk : 10 ≤ k) (hj : M ≤ k + j) :
      (F k : ℝ) ≤ 1500 * (N : ℝ) * 10^174 / (k : ℝ)^173 := by
    induction j generalizing k with
    | zero =>
      rw [hM k (by omega), Nat.cast_zero]
      positivity
    | succ j ih =>
      have hi := ih (3 * k) (by omega) (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hi
      have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      refine le_trans (hrec k hk) ?_
      calc
        _ ≤ 6 * (1500 * (N : ℝ) * 10^174 / (3 * (k : ℝ))^173) +
            1458 * (N : ℝ) * 10^174 / (k : ℝ)^173 := by gcongr
        _ ≤ 1500 * (N : ℝ) * 10^174 / (k : ℝ)^173 := by
          field_simp
          linarith [Nat.cast_nonneg (α := ℝ) N]
  exact aux M K hK (by omega)

/-- The slightly sharper 1/950 instead of 1/936 leaves room for the additive density error. -/
theorem tail_at_eleven {N : ℕ} {F : ℕ → ℕ}
    (hz : ∀ᶠ K in atTop, F K = 0)
    (hrec : ∀ K : ℕ, 10 ≤ K →
      (F K : ℝ) ≤ 6 * (F (3 * K) : ℝ) + 1458 * (N : ℝ) * 10^174 / (K : ℝ)^173) :
    (F 11 : ℝ) ≤ (N : ℝ) / 950 := by
  have h := tail_bound_sharp hz hrec (K := 11) (by decide)
  norm_num at h
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-- In a sufficiently long prefix, at most one label in 936 exceeds
eleven times the prefix length. -/
theorem greedy_cutoff {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((range N).filter (fun i => 11*N < a i)).card:ℝ) ≤ (N:ℝ)/936 := by
  obtain ⟨N₀,hg⟩ := eventual_greedy_ratio a hzero hgreedy neighbors_le_six adj_symm
  have ha := label_pos hzero hgreedy
  have hinj := label_injective hzero hgreedy
  refine ⟨N₀, fun N hN => ?_⟩
  by_cases hn : N = 0
  · simp [hn]
  let F := fun k : ℕ => ((range N).filter (fun i => k*N < a i)).card
  have hz : ∀ᶠ k in atTop, F k = 0 := by
    filter_upwards [eventually_ge_atTop ((range N).sup a)] with k hk
    unfold F
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi
    exact not_lt.mpr ((le_sup (f := a) hi).trans (hk.trans
      (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn))))
  have recu (K : ℕ) (hk : 10 ≤ K) :
      (F K:ℝ) ≤ 6 * (F (3*K):ℝ) + 1458 * (N:ℝ) * 10^174 / (K:ℝ)^173 := by
    have hh := greedy_tail_step ha hinj cost_moment (fun j i => Adjacent (position j) (position i))
      neighbors_le_six earlier_three
      N (hg N hN) K hk
    have he : (((18*10^174*81:ℕ):ℝ) * N) = 1458 * (N:ℝ) * 10^174 := by
      push_cast
      ring
    rw [he] at hh
    exact hh
  exact (tail_at_eleven (N := N) hz recu).trans
    (by linarith [Nat.cast_nonneg (α := ℝ) N])

/-- For a collection of primes, count the small multiples in a union.
The expensive tail of labels above K*N is paid only once. -/
theorem union_bound {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    {N K T : ℕ} (ht : (((range N).filter (fun i => K*N < a i)).card:ℝ) ≤ (N:ℝ)/T)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (((range N).filter (fun i => ∃ p ∈ S, p ∣ a i)).card : ℝ) ≤
      (K : ℝ) * N * (∑ p ∈ S, 1 / (p : ℝ)) + (N : ℝ) / T := by
  let s := Finset.range N
  let small := fun p : ℕ => s.filter (fun i => p ∣ a i ∧ a i ≤ K * N)
  have size (p : ℕ) (hp : p.Prime) : ((small p).card : ℝ) ≤ (K : ℝ) * N / p := by
    have hs : (small p).card ≤ K * N / p := by
      have hc : (small p).card ≤ (Finset.Icc 1 (K * N / p)).card := by
        apply Finset.card_le_card_of_injOn (fun i => a i / p)
        · intro i hi
          obtain ⟨hd, hl⟩ := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd (ha i) hd) hp.pos, Nat.div_le_div_right hl⟩
        · intro i hi j hj he
          change a i / p = a j / p at he
          apply hinj
          rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hi).2.1, he,
            Nat.div_mul_cancel (Finset.mem_filter.mp hj).2.1]
      simpa using hc
    apply (le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p : ℝ))).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hp.pos).mp hs
  have hs' : ((S.biUnion small).card : ℝ) ≤ (K : ℝ) * N * (∑ p ∈ S, 1 / (p : ℝ)) := by
    calc
      _ ≤ ∑ p ∈ S, ((small p).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := S) (t := small))
      _ ≤ ∑ p ∈ S, (K : ℝ) * N / p := Finset.sum_le_sum (fun p hp => size p (hS p hp))
      _ = _ := by simp [Finset.mul_sum, div_eq_mul_inv]
  have sub : s.filter (fun i => ∃ p ∈ S, p ∣ a i) ⊆
      S.biUnion small ∪ s.filter (fun i => K * N < a i) := by
    intro i hi
    obtain ⟨hi, p, hp, hd⟩ := Finset.mem_filter.mp hi
    rcases le_or_gt (a i) (K * N) with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
        ⟨p,hp,Finset.mem_filter.mpr ⟨hi,hd,h⟩⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hi, h⟩))
  refine le_trans ?_ (add_le_add hs' ht)
  exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

/-- After erasing any prime, the reciprocal sum of the others has a
uniform positive lower bound in every failed support. The remaining
primes collectively cover at least one label in sixteen asymptotically. -/
theorem reciprocal_sum_of_failure {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    {K T N₀ : ℕ} (ht : ∀ N ≥ N₀,
      (((range N).filter (fun i => K*N < a i)).card:ℝ) ≤ (N:ℝ)/T)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (bad : ¬ ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ p ∈ s, p ∣ a i) :
    ∀ q ∈ s, (1:ℝ)/9 ≤ K * (∑ p ∈ s.erase q, 1 / (p:ℝ)) + 1 / (T:ℝ) := by
  intro q hq
  have rest : ∀ p ∈ s.erase q, Nat.Prime p := fun p hp => hs p (mem_of_mem_erase hp)
  obtain ⟨B,hB⟩ := (cover_except hzero hgreedy rest (hs q hq)
    (by simpa only [insert_erase hq] using bad)).2
  have ha := label_pos hzero hgreedy
  have hinj := label_injective hzero hgreedy
  let R := ∑ p ∈ s.erase q, 1 / (p:ℝ)
  let D := 1 - 9 * ((K:ℝ) * R + 1 / (T:ℝ))
  by_contra! h
  have hD : 0 < D := by dsimp only [D, R]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((B:ℝ) / D)
  let N := max N₀ (n+1)
  have high : (B:ℝ) < (N:ℝ) * D := by
    refine (div_lt_iff₀ hD).mp (hn.trans_le ?_)
    exact_mod_cast (show n ≤ N by dsimp [N]; omega)
  have count := union_bound ha hinj (ht N (le_max_left _ _)) rest
  have low : (N:ℝ) ≤ B + 9 * (((range N).filter
      (fun i => ∃ p ∈ s.erase q, p ∣ a i)).card:ℝ) := by exact_mod_cast hB N
  dsimp only [D, R] at high
  simp only [div_eq_mul_inv] at high count
  linarith only [high, count, low]

theorem reciprocal_sum_explicit {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    {N₀ : ℕ} (ht : ∀ N ≥ N₀,
      (((range N).filter (fun i => 11*N < a i)).card:ℝ) ≤ (N:ℝ)/936)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (bad : ¬ ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ p ∈ s, p ∣ a i) :
    ∀ q ∈ s, (1:ℝ)/100 ≤ ∑ p ∈ s.erase q, 1 / (p:ℝ) := by
  intro q hq
  have h := reciprocal_sum_of_failure hzero hgreedy (K := 11) (T := 936)
    (N₀ := N₀) (by intro N hN; simpa using ht N hN) hs bad q hq
  norm_num at h ⊢
  linarith only [h]

end OMA.A363938

-- Reduction of the coverage conjecture for OEIS A363938.
-- Credit: @Ixionnyu
namespace OMA.R_oeis_a363938_R1

open OMA.S_oeis_a363938 OMA.A363938

/-- Only pairs for which each prime covers all late cells within two steps
and has lower frequency at least 1/9 remain. Both primes now lie in an
explicit finite interval, independent of the labeling. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 1 →
    (∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      (∀ r ∈ ({p,q} : Finset ℕ), r ≤ 100 ∧
        (∃ K : ℕ, ∀ i, K ≤ i → ∃ j, 8 ≤ j ∧ j < i ∧ r ∣ a j ∧
          (Adjacent (position j) (position i) ∨ ∃ l, j < l ∧ l < i ∧
            (if r = p then q else p) ∣ a l ∧ Adjacent (position j) (position l) ∧
            Adjacent (position l) (position i))) ∧
        ∃ C : ℕ, ∀ N : ℕ, N ≤ C + 9 * ((Finset.range N).filter (fun i => r ∣ a i)).card) →
      ∀ B : ℕ, ∃ i, B ≤ a i ∧ p ∣ a i ∧ q ∣ a i

/-- For larger supports it suffices to treat the case where every proper
subset has cofinal multiples and each complementary count passes the
necessary two-neighbor bound. Even after removing any one prime,
the rest must have a sufficiently large reciprocal sum. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 1 →
    (∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) →
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → 3 ≤ s.card →
      (∀ t : Finset ℕ, t ⊂ s → ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ q ∈ t, q ∣ a i) →
      (∀ p ∈ s, ∃ C : ℕ, ∀ N : ℕ,
        ((Finset.range N).filter (fun i => ∀ q ∈ s.erase p, q ∣ a i)).card ≤
        C + 2 * ((Finset.range N).filter (fun i => p ∣ a i)).card) →
      (∀ q ∈ s, (1:ℝ)/100 ≤ ∑ p ∈ s.erase q, 1 / (p:ℝ)) →
      ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ q ∈ s, q ∣ a i

/-- A smaller label with prime support contained in a placed label's support
has appeared by that index. -/
theorem occurred_of_support {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    {i m : ℕ} (hm : 0 < m) (hmi : m ≤ a i)
    (hs : ∀ p, p.Prime → p ∣ m → p ∣ a i) :
    ∃ j ≤ i, a j = m := by
  by_cases hfirst : m = 1
  · exact ⟨0, Nat.zero_le _, hzero.trans hfirst.symm⟩
  have hi : 0 < i := by
    by_contra! h
    have he : i = 0 := by omega
    rw [he, hzero] at hmi
    omega
  by_cases seen : ∃ j < i, a j = m
  · obtain ⟨j, hji, rfl⟩ := seen
    exact ⟨j, hji.le, rfl⟩
  have heligible : m ∈ {v : ℕ | Eligible a i v} := by
    refine ⟨hm, fun j hj hjm => seen ⟨j, hj, hjm⟩, ?_⟩
    intro j hji hadj
    by_contra hc
    obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hvalid : Eligible a i (a i) := (hgreedy i hi).1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hs p hp hpm, hpj⟩)
      (hvalid.2.2 j hji hadj)
  exact ⟨i, le_rfl, le_antisymm ((hgreedy i hi).2 heligible) hmi⟩

private theorem cofinal_prime_support (hpair : H1) (hextend : H2)
    {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p) (B : ℕ) :
    ∃ i, B ≤ a i ∧ ∀ p ∈ s, p ∣ a i := by
  obtain ⟨N₀,ht⟩ := greedy_cutoff hzero hgreedy
  have two (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
      ∀ b : ℕ, ∃ i, b ≤ a i ∧ p ∣ a i ∧ q ∣ a i := by
    by_contra bad
    apply bad
    have inv := reciprocal_sum_explicit hzero hgreedy ht
      (s := {p,q}) (by simp [hp,hq]) (by simpa using bad)
    have bp : p ≤ 100 := by
      have h := inv q (by simp)
      rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton, show insert p (∅ : Finset ℕ) = {p} from rfl,
        Finset.sum_singleton] at h
      have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
      exact_mod_cast (one_div_le_one_div (by norm_num) pp).mp h
    have bq : q ≤ 100 := by
      have h := inv p (by simp)
      rw [Finset.erase_insert (by simpa using hne), Finset.sum_singleton] at h
      have qq : (0:ℝ) < q := by exact_mod_cast hq.pos
      exact_mod_cast (one_div_le_one_div (by norm_num) qq).mp h
    apply hpair a hzero hgreedy p q hp hq hne
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h <;> rw [h]
    · have h := pair_failure hzero hgreedy hp hq bad
      exact ⟨bp, by simpa using h⟩
    · have h := pair_failure hzero hgreedy hq hp (by
        intro alt
        apply bad
        intro b
        obtain ⟨i,hi,hq',hp'⟩ := alt b
        exact ⟨i,hi,hp',hq'⟩)
      exact ⟨bq, by simpa only [if_neg hne.symm] using h⟩
  revert hprime B
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hprime
    by_cases large : 3 ≤ s.card
    · by_contra bad
      apply bad
      exact hextend a hzero hgreedy s hprime large
        (fun t ht => ih t ht (fun p hp => hprime p (ht.1 hp)))
        (extension_failure hzero hgreedy hprime (by omega) bad)
        (reciprocal_sum_explicit hzero hgreedy ht hprime bad)
    intro B
    by_cases ht : s.card = 2
    · obtain ⟨p,q,hne,rfl⟩ := Finset.card_eq_two.mp ht
      simpa using two p q (hprime p (by simp)) (hprime q (by simp)) hne B
    by_cases he : s.card = 0
    · obtain rfl := Finset.card_eq_zero.mp he
      obtain ⟨i,hi,_⟩ := two 2 3 Nat.prime_two Nat.prime_three (by decide) B
      exact ⟨i,hi,by simp⟩
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    obtain ⟨q,hq,hn⟩ : ∃ q, Nat.Prime q ∧ p ≠ q := by
      by_cases h : p = 2
      · exact ⟨3,Nat.prime_three,by omega⟩
      · exact ⟨2,Nat.prime_two,h⟩
    obtain ⟨i,hi,hp,_⟩ := two p q (hprime p (by simp)) hq hn B
    exact ⟨i,hi,by simpa using hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363938.main := by
  intro hpair hextend
  obtain ⟨a, hzero, hgreedy⟩ := OMA.A363938.exists_greedy_labeling
  refine ⟨a, hzero, hgreedy, ?_⟩
  intro m hm
  obtain ⟨i, hi, hs⟩ := cofinal_prime_support hpair hextend hzero hgreedy m.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) m
  obtain ⟨j, _, hj⟩ := occurred_of_support hzero hgreedy hm hi
    (fun p hp hpm => hs p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩))
  exact ⟨j, hj⟩

end OMA.R_oeis_a363938_R1
