import OMAStatements.S_arxiv_2412_03863
import Mathlib

/-!
Nagel's kth-frequency conjecture via Frankl's conjecture on a projection.

Credit: @Ixionnyu. Statement by @faddat, arXiv:2412.03863, Conjecture 1.
Earlier reductions #188331 and #267921 split by k. Here the open questions
involve only the first frequency, independently of k. See also the
projection argument in §2.3 of https://tdr.lib.ntu.edu.tw/retrieve/72508e8f-2687-4d36-85a9-6ee898136eb2/ntu-113-2.pdf.

Delete all elements meeting the target frequency. If fewer than k were
deleted, the projection is nontrivial. For an abundant element in the
projection, each set avoiding it lifts to at most 2^(k-1) sets, and
each set containing it lifts to at least one.
-/
namespace OMA.R_arxiv_2412_03863_R3

open Finset

private theorem lift_frequency (F : Finset (Finset ℕ)) (T : Finset ℕ)
    (x : ℕ)
    (h : (F.image (fun A => A \ T)).card ≤
      2 * ((F.image (fun A => A \ T)).filter (fun A => x ∈ A)).card) :
    F.card ≤ (2 ^ T.card + 1) * (F.filter (fun A => x ∈ A)).card := by
  let G := F.image (fun A => A \ T)
  have lose : (F.filter (fun A => x ∉ A)).card ≤
      (G.filter (fun A => x ∉ A)).card * 2 ^ T.card := by
    rw [← card_powerset, ← card_product]
    refine card_le_card_of_injOn (fun A => (A \ T, A ∩ T)) ?_ ?_
    · intro A hA
      obtain ⟨a,b⟩ := mem_filter.mp hA
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ a,
        fun h' => b (mem_sdiff.mp h').1⟩, mem_powerset.mpr inter_subset_right⟩
    · intro A _ B _ he
      simp only [Prod.mk.injEq] at he
      have back (C : Finset ℕ) : C \ T ∪ (C ∩ T) = C := by
        ext u
        simp only [mem_union,mem_sdiff,mem_inter]
        tauto
      calc A = A \ T ∪ (A ∩ T) := (back A).symm
           _ = B \ T ∪ (B ∩ T) := by rw [he.1,he.2]
           _ = B := back B
  have keep : (G.filter (fun A => x ∈ A)).card ≤ (F.filter (fun A => x ∈ A)).card := by
    refine le_trans (b := ((F.filter (fun A => x ∈ A)).image (fun A => A \ T)).card)
      (card_le_card ?_) card_image_le
    intro A hA
    obtain ⟨a,b⟩ := mem_filter.mp hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp a
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hB,(mem_sdiff.mp b).1⟩)
  have gf := card_filter_add_card_filter_not (s:=G) (fun A => x ∈ A)
  change G.card ≤ 2 * (G.filter (fun A => x ∈ A)).card at h
  have comp : (G.filter (fun A => x ∉ A)).card ≤ (F.filter (fun A => x ∈ A)).card := by
    omega
  have bound := lose.trans (Nat.mul_le_mul_right _ comp)
  have ff := card_filter_add_card_filter_not (s:=F) (fun A => x ∈ A)
  rw [add_mul,one_mul,mul_comm (2^T.card)]
  omega

private theorem project_nagel
    (fr : ∀ F : Finset (Finset ℕ), ∅ ∈ F →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → 1 ≤ (F.biUnion id).card →
      ∃ x ∈ F.biUnion id, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card)
    (k : ℕ) (F : Finset (Finset ℕ)) (hk : 0 < k)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hn : k ≤ (F.biUnion id).card) :
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F.card ≤ (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card := by
  let T := (F.biUnion id).filter fun x => F.card ≤
    (2^(k-1)+1) * (F.filter (fun A => x ∈ A)).card
  by_cases enough : k ≤ T.card
  · obtain ⟨S,sub,sz⟩ := exists_subset_card_eq enough
    exact ⟨S,fun x h => (mem_filter.mp (sub h)).1,sz,fun x h => (mem_filter.mp (sub h)).2⟩
  let G := F.image (fun A => A \ T)
  have outside : ¬ (F.biUnion id) ⊆ T := fun h => enough (hn.trans (card_le_card h))
  obtain ⟨z,hz,zt⟩ := not_subset.mp outside
  obtain ⟨C,hC,hzC⟩ := mem_biUnion.mp hz
  have ne : 1 ≤ ((insert ∅ G).biUnion id).card := card_pos.mpr
    ⟨z,mem_biUnion.mpr ⟨C \ T, mem_insert_of_mem (mem_image_of_mem _ hC),mem_sdiff.mpr ⟨hzC,zt⟩⟩⟩
  have gu : ∀ A ∈ insert ∅ G, ∀ B ∈ insert ∅ G, A ∪ B ∈ insert ∅ G := by
    intro A a B b
    rcases mem_insert.mp a with rfl|a
    · simpa using b
    rcases mem_insert.mp b with rfl|b
    · rw [union_empty]; exact mem_insert_of_mem a
    obtain ⟨U,hU,rfl⟩ := mem_image.mp a
    obtain ⟨V,hV,rfl⟩ := mem_image.mp b
    exact mem_insert_of_mem (mem_image.mpr ⟨U ∪ V,hu U hU V hV,by
      ext w
      simp only [mem_union,mem_sdiff]
      tauto⟩)
  obtain ⟨x,hx,freq⟩ := fr _ (mem_insert_self _ _) gu ne
  obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
  rcases mem_insert.mp hA with rfl|hA
  · exact False.elim (notMem_empty _ hxA)
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  obtain ⟨inB,out⟩ := mem_sdiff.mp hxA
  have he : (insert ∅ G).filter (fun A => x ∈ A) = G.filter (fun A => x ∈ A) := by
    ext E
    simp only [mem_filter,mem_insert]
    aesop
  rw [he] at freq
  have h := lift_frequency F T x ((card_le_card (subset_insert ∅ G)).trans freq)
  exact (out (mem_filter.mpr ⟨mem_biUnion.mpr ⟨B,hB,inB⟩,
    h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : T.card ≤ k-1)) 1))⟩)).elim

/-- If {x,y} is in the family, map each member avoiding x into one
containing y. Leave members containing y alone. Adjoin the pair to all
others. The image records which choice was made by the presence of x. -/
private theorem short_member (F : Finset (Finset ℕ))
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (x y : ℕ) (hxy : ({x,y} : Finset ℕ) ∈ F) :
    ∃ z ∈ F.biUnion id, F.card ≤ 2 * (F.filter (fun A => z ∈ A)).card := by
  let f (A : Finset ℕ) := if y ∈ A then A else A ∪ {x,y}
  have bound : (F.filter (fun A => x ∉ A)).card ≤ (F.filter (fun A => y ∈ A)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro A h
      obtain ⟨a,_⟩ := mem_filter.mp h
      apply mem_filter.mpr
      unfold f
      split
      · exact ⟨a,by assumption⟩
      · exact ⟨hu _ a _ hxy,by simp⟩
    · intro A a B b eq
      have ax := (mem_filter.mp a).2
      have bx := (mem_filter.mp b).2
      unfold f at eq
      split at eq <;> split at eq
      · exact eq
      · exact (ax (by rw [eq]; simp)).elim
      · exact (bx (by rw [← eq]; simp)).elim
      · rename_i ay by'
        ext j
        have h := Finset.ext_iff.mp eq j
        simp only [mem_union,mem_insert,mem_singleton] at h
        by_cases jx : j=x
        · subst j; simp [ax,bx]
        by_cases jy : j=y
        · subst j; simp [ay,by']
        simpa [jx,jy] using h
  have count := card_filter_add_card_filter_not (s:=F) (fun A => x ∈ A)
  by_cases h : F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card
  · exact ⟨x,mem_biUnion.mpr ⟨_,hxy,by simp⟩,h⟩
  · exact ⟨y,mem_biUnion.mpr ⟨_,hxy,by simp⟩,by omega⟩

private lemma sep_unions {F : Finset (Finset ℕ)} (he : ∅ ∈ F)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (s : Finset (Finset ℕ)) (hs : s ⊆ F) : s.biUnion id ∈ F := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert A t _ ih =>
    rw [biUnion_insert]
    exact hu _ (hs (mem_insert_self _ _)) _ (ih (fun _ hx => hs (mem_insert_of_mem hx)))

/-- The separating-family argument of V. Falgas-Ravry, *Minimal weight in union-closed
families*, Lemma 2 (https://arxiv.org/abs/1101.2589). A most frequent point x belongs
to the union M y of all sets avoiding y for every other point y. These unions are
distinct and all differ from the ground set, which also contains x. -/
private lemma sep_popular (F : Finset (Finset ℕ)) (he : ∅ ∈ F)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hn : 1 ≤ (F.biUnion id).card)
    (sep : ∀ x ∈ F.biUnion id, ∀ y ∈ F.biUnion id,
      (∀ A ∈ F, x ∈ A ↔ y ∈ A) → x = y) :
    ∃ x ∈ F.biUnion id, (F.biUnion id).card ≤ (F.filter (fun A => x ∈ A)).card := by
  let U := F.biUnion id
  let support (x : ℕ) := F.filter fun A => x ∈ A
  let M (y : ℕ) := (F.filter fun A => y ∉ A).biUnion id
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image U (fun x => (support x).card) (card_pos.mp hn)
  have avoid (y : ℕ) : y ∉ M y := by
    intro h
    obtain ⟨A, hA, hmem⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hA).2 hmem
  have exposes (A : Finset ℕ) (hA : A ∈ F) (y : ℕ) : y ∉ A ↔ A ⊆ M y := by
    constructor
    · intro h z hz
      exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, h⟩, hz⟩
    · intro h hy
      exact avoid y (h hy)
  have inj (y z : ℕ) (hy : y ∈ U) (hz : z ∈ U) (e : M y = M z) : y = z := by
    apply sep y hy z hz
    intro A hA
    apply not_iff_not.mp
    rw [exposes A hA, exposes A hA, e]
  have hh (y : ℕ) (hy : y ∈ U) (hne : y ≠ x) : x ∈ M y := by
    by_contra miss
    have sub : support x ⊆ support y := by
      intro A ha
      obtain ⟨hA, hxA⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨hA, ?_⟩
      by_contra h
      exact miss (((exposes A hA y).mp h) hxA)
    have eq := Finset.eq_of_subset_of_card_le sub (hmax y hy)
    apply hne
    apply sep y hy x hx
    intro A hA
    have r : A ∈ support y ↔ A ∈ support x := by rw [eq]
    simpa [support, hA] using r
  have topmem : U ∈ support x := mem_filter.mpr ⟨sep_unions he hu F (Subset.refl _), hx⟩
  have cnt : (U.erase x).card ≤ ((support x).erase U).card := by
    apply card_le_card_of_injOn M
    · intro y hy
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨sep_unions he hu _ (filter_subset _ _),
        hh y hy hne⟩⟩
      intro eq
      exact avoid y (eq.symm ▸ hy)
    · intro y hy z hz eq
      exact inj y z (mem_erase.mp hy).2 (mem_erase.mp hz).2 eq
  rw [card_erase_of_mem hx, card_erase_of_mem topmem] at cnt
  refine ⟨x, hx, ?_⟩
  change U.card ≤ (support x).card
  have pos := card_pos.mpr (show (support x).Nonempty from ⟨U, topmem⟩)
  omega

/-- Delete one of two points with identical incidences. This preserves the number of sets
and ensures that a frequent point of the smaller family is frequent in the original one.
See H. Bruhn and O. Schaudt, *The journey of the union-closed sets conjecture*, p. 4
(https://arxiv.org/abs/1309.3297). -/
private theorem frankl_from_separated (core : ∀ F : Finset (Finset ℕ), ∅ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → 1 ≤ (F.biUnion id).card →
    (∀ x ∈ F.biUnion id, ∀ y ∈ F.biUnion id, (∀ A ∈ F, x ∈ A ↔ y ∈ A) → x = y) →
    2 * (F.biUnion id).card < F.card →
    (∀ x ∈ F.biUnion id, 3 ≤ (F.filter (fun A => x ∈ A)).card) →
    ∃ x ∈ F.biUnion id, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card)
    (F : Finset (Finset ℕ)) (he : ∅ ∈ F) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn : 1 ≤ (F.biUnion id).card) :
    ∃ x ∈ F.biUnion id, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  induction hsize : (F.biUnion id).card using Nat.strong_induction_on generalizing F with
  | h m ih =>
  by_cases sep : ∀ x ∈ F.biUnion id, ∀ y ∈ F.biUnion id,
      (∀ A ∈ F, x ∈ A ↔ y ∈ A) → x = y
  · by_cases h : 2 * (F.biUnion id).card < F.card
    · by_cases dense : ∀ x ∈ F.biUnion id, 3 ≤ (F.filter (fun A => x ∈ A)).card
      · exact core F he hu hn sep h dense
      push Not at dense
      obtain ⟨x,hx,rare⟩ := dense
      let U := F.biUnion id
      have topmem : U ∈ F := sep_unions he hu F (Subset.refl _)
      by_cases single : U.card = 1
      · obtain ⟨z,hz⟩ := card_eq_one.mp single
        exact short_member F hu z z (by simpa [hz] using topmem)
      -- Pass to the smaller family omitting a rare point. On returning,
      -- its abundant point gains at least the grand union among at most two new sets.
      let K := F.filter fun A => x ∉ A
      have emptyK : ∅ ∈ K := mem_filter.mpr ⟨he,notMem_empty _⟩
      have closedK : ∀ A ∈ K, ∀ B ∈ K, A ∪ B ∈ K := by
        intro A ha B hb
        obtain ⟨a,ax⟩ := mem_filter.mp ha
        obtain ⟨b,bx⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨hu _ a _ b,by simp [ax,bx]⟩
      have cnt : (F.filter (fun A => x ∈ A)).card + K.card = F.card :=
        card_filter_add_card_filter_not (s:=F) (fun A => x ∈ A)
      have union_sub : K.biUnion id ⊆ U := by
        intro z hz
        obtain ⟨A,a,zA⟩ := mem_biUnion.mp hz
        exact mem_biUnion.mpr ⟨A,(mem_filter.mp a).1,zA⟩
      have shorter : (K.biUnion id).card < m := by
        rw [← hsize]
        refine card_lt_card ⟨union_sub,fun rev => ?_⟩
        obtain ⟨A,a,xA⟩ := mem_biUnion.mp (rev hx)
        exact (mem_filter.mp a).2 xA
      have pos : 1 ≤ (K.biUnion id).card := by
        by_contra! hK
        have sub : K ⊆ ({∅} : Finset (Finset ℕ)) := by
          intro A a
          apply mem_singleton.mpr
          by_contra an
          obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr an
          exact (Nat.not_lt_of_ge (card_pos.mpr
            ⟨y,mem_biUnion.mpr ⟨A,a,hy⟩⟩)) hK
        have b := card_le_card sub
        rw [card_singleton] at b
        unfold U at single
        omega
      obtain ⟨z,hz,bound⟩ := ih _ shorter K emptyK closedK pos rfl
      have hzU := union_sub hz
      have inc : insert U (K.filter (fun A => z ∈ A)) ⊆ F.filter (fun A => z ∈ A) := by
        intro A a
        rcases mem_insert.mp a with rfl|a
        · exact mem_filter.mpr ⟨topmem,hzU⟩
        obtain ⟨inK,zA⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨(mem_filter.mp inK).1,zA⟩
      have growth := card_le_card inc
      rw [card_insert_of_notMem (by
        intro v
        exact (mem_filter.mp (mem_filter.mp v).1).2 hx)] at growth
      exact ⟨z,hzU,by omega⟩
    · obtain ⟨x, hx, pop⟩ := sep_popular F he hu hn sep
      exact ⟨x, hx, by omega⟩
  push Not at sep
  obtain ⟨x, hx, y, hy, twin, hne⟩ := sep
  let G := F.image (fun A => A.erase y)
  have ground : G.biUnion id = (F.biUnion id).erase y := by
    rw [erase_biUnion]
    exact image_biUnion
  have inj : Set.InjOn (fun A : Finset ℕ => A.erase y) (↑F) := by
    intro A hA B hB eq
    have same {z : ℕ} (h : z ≠ y) : z ∈ A ↔ z ∈ B := by
      have e : z ∈ A.erase y ↔ z ∈ B.erase y := by rw [show A.erase y = B.erase y from eq]
      simpa [h] using e
    ext z
    by_cases h : z = y
    · subst z
      exact (twin A hA).symm.trans ((same hne).trans (twin B hB))
    · exact same h
  have size : G.card = F.card := Finset.card_image_of_injOn inj
  have h0 : ∅ ∈ G := mem_image.mpr ⟨∅, he, by simp⟩
  have hU : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G := by
    intro A ha B hb
    obtain ⟨a, haF, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hbF, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨a ∪ b, hu _ haF _ hbF, erase_union_distrib _ _ _⟩
  have hpos : 1 ≤ (G.biUnion id).card := by
    rw [ground]
    exact card_pos.mpr ⟨x, mem_erase.mpr ⟨hne, hx⟩⟩
  have hlt : (G.biUnion id).card < m := by
    rw [ground, card_erase_of_mem hy]
    omega
  obtain ⟨z, hz, hpop⟩ := ih _ hlt G h0 hU hpos rfl
  rw [ground] at hz
  refine ⟨z, (mem_erase.mp hz).2, ?_⟩
  have sub : G.filter (fun A => z ∈ A) ⊆
      (F.filter (fun A => z ∈ A)).image (fun A => A.erase y) := by
    intro A h
    obtain ⟨hA, hzA⟩ := mem_filter.mp h
    obtain ⟨A, hAF, rfl⟩ := mem_image.mp hA
    exact mem_image.mpr ⟨A, mem_filter.mpr ⟨hAF, (mem_erase.mp hzA).2⟩, rfl⟩
  rw [size] at hpop
  exact hpop.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le))

/-- Separated families with smallest nonempty member of size three. -/
def H1 : Prop := ∀ F : Finset (Finset ℕ), ∅ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → 1 ≤ (F.biUnion id).card →
    (∀ x ∈ F.biUnion id, ∀ y ∈ F.biUnion id, (∀ A ∈ F, x ∈ A ↔ y ∈ A) → x = y) →
    2 * (F.biUnion id).card < F.card →
    (∀ x ∈ F.biUnion id, 3 ≤ (F.filter (fun A => x ∈ A)).card) →
    (∀ A ∈ F, A ≠ ∅ → 3 ≤ A.card) → (∃ A ∈ F, A.card = 3) →
    ∃ x ∈ F.biUnion id, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

/-- Separated families with every nonempty member of size at least four. -/
def H2 : Prop := ∀ F : Finset (Finset ℕ), ∅ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → 1 ≤ (F.biUnion id).card →
    (∀ x ∈ F.biUnion id, ∀ y ∈ F.biUnion id, (∀ A ∈ F, x ∈ A ↔ y ∈ A) → x = y) →
    2 * (F.biUnion id).card < F.card →
    (∀ x ∈ F.biUnion id, 3 ≤ (F.filter (fun A => x ∈ A)).card) →
    (∀ A ∈ F, A ≠ ∅ → 4 ≤ A.card) →
    ∃ x ∈ F.biUnion id, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_03863.main := by
  intro three four
  apply project_nagel
  apply frankl_from_separated
  intro F he hu hn sep big dense
  by_cases small : ∀ A ∈ F, A ≠ ∅ → 3 ≤ A.card
  · by_cases eq : ∃ A ∈ F, A.card = 3
    · exact three F he hu hn sep big dense small eq
    · apply four F he hu hn sep big dense
      intro A a ne
      have := small A a ne
      have : A.card ≠ 3 := fun e => eq ⟨A,a,e⟩
      omega
  · push Not at small
    obtain ⟨A,a,ne,lt⟩ := small
    have pos := card_pos.mpr ne
    rcases (by omega : A.card = 1 ∨ A.card = 2) with one|two
    · obtain ⟨x,rfl⟩ := card_eq_one.mp one
      exact short_member F hu x x (by simpa using a)
    · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp two
      exact short_member F hu x y a

end OMA.R_arxiv_2412_03863_R3
