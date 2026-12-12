import OMAReductions.R_oeis_a401895_R1_H3_R3
import Mathlib

/-!
Digit reversal and the repdigit of sixes, second departure family.

Credit: @Ixionnyu. This uses the block representation of PR #151069
and @para1lel's observation on the sibling step about truncated additive
systems. The new estimate is logarithmic: uniqueness below r bounds
every coefficient by k+1 for r ≤ 2^k. The proof allows incomplete final
blocks and does not assume extension to a tiling of the natural numbers.

The prefix inequalities then rule out six of the eight exceptional
prefixes for r ≤ 2^900, and give a narrow test for the remaining two.
-/
namespace OMA.R_oeis_a401895_R1_H3_R3_H2_R1

open OMA.R_oeis_a401895_R1_H3_R3 Finset

-- An additive system on an initial segment, with no restriction on
-- representations at or past the endpoint.

private theorem coarse {A B : ℕ → Prop} {r g : ℕ} (ht :
      (A 0 ∧ B 0 ∧ (∀ n < r, ∃ x y, A x ∧ B y ∧ x+y=n) ∧
      ∀ x y u v, A x → B y → A u → B v → x+y=u+v → x+y<r → x=u))
    (hr : 0 < r) (hg : 2 ≤ g) (bg : B g) (init : ∀ i < g, A i) :
    (∀ i < r, A i → A (g*(i/g))) ∧
    (∀ i < r, B i → g ∣ i ∨ r ≤ g*(i/g)+g) ∧
    (A 0 ∧ B 0 ∧ (∀ n < ((r-1)/g+1), ∃ x y, A (g*x) ∧ B (g*y) ∧ x+y=n) ∧
      ∀ x y u v, A (g*x) → B (g*y) → A (g*u) → B (g*v) → x+y=u+v → x+y<((r-1)/g+1) → x=u) := by
  obtain ⟨a0,b0,cover,uniq⟩ := ht
  have gp : 0 < g := by omega
  have block (m : ℕ) (hm : g*m < r) :
      (∃ i j, A (g*i) ∧ B (g*j) ∧ i+j=m) ∧
      ∀ t < g, g*m+t < r →
        (A (g*m+t) → A (g*m)) ∧
        (g*m+g < r → (B (g*m+t) → t=0) ∧ (A (g*m) → A (g*m+t))) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have bd (y : ℕ) (hy : B y) (le : y ≤ g*m) : g ∣ y := by
        by_cases ey : y = g*m
        · rw [ey]; exact dvd_mul_right _ _
        have hy' : y/g < m := (Nat.div_lt_iff_lt_mul gp).mpr (by rw [mul_comm]; omega)
        have hle : g*(y/g)+g ≤ g*m := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ hy'
        have e := Nat.div_add_mod y g
        have h := (ih (y/g) hy' (by omega)).2 (y%g) (Nat.mod_lt _ gp) (by omega)
        exact Nat.dvd_of_mod_eq_zero ((h.2 (by omega)).1 (by rwa [e]))
      obtain ⟨x,y,hx,hy,he⟩ := cover (g*m) hm
      obtain ⟨j,rfl⟩ := bd y hy (by omega)
      have dx : g ∣ x := by
        rw [show x = g*m - g*j by omega]
        exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      obtain ⟨i,rfl⟩ := dx
      have ij : i+j=m := Nat.eq_of_mul_eq_mul_left gp (by rw [Nat.mul_add]; exact he)
      refine ⟨⟨i,j,hx,hy,ij⟩,?_⟩
      intro t ht' hmt
      by_cases hj : j=0
      · subst j
        simp only [add_zero] at ij
        have am : A (g*m) := by rwa [← ij]
        refine ⟨fun _ => am,?_⟩
        intro hmg
        have notB (u : ℕ) (hu : 0<u) (hug : u<g) (b : B (g*m+u)) : False := by
          have e := uniq (g*m) g (g-u) (g*m+u) am bg (init _ (by omega)) b (by omega) hmg
          by_cases h0 : m=0
          · simp [h0] at e; omega
          have := Nat.le_mul_of_pos_right g (by omega : 0 < m)
          omega
        refine ⟨fun hb => by by_contra ht0; exact notB t (by omega) ht' hb, fun _ => ?_⟩
        obtain ⟨u,v,au,bv,e⟩ := cover (g*m+t) hmt
        have vl : v ≤ g*m := by
          by_contra! h
          exact notB (v-g*m) (by omega) (by omega) (by rwa [Nat.add_sub_of_le h.le])
        obtain ⟨q,rfl⟩ := bd v bv vl
        have qm := (Nat.mul_le_mul_left_iff gp).mp vl
        by_cases q0 : q=0
        · simp [q0] at e
          exact e ▸ au
        have pos : g*q > 0 := Nat.mul_pos gp (by omega)
        have ge := Nat.mul_sub g m q
        have eu : u = g*(m-q)+t := by omega
        rw [eu] at au
        have au' := ((ih (m-q) (by omega) (by omega)).2 t ht' (by omega)).1 au
        have := uniq (g*(m-q)) (g*q) (g*m) 0 au' bv am b0 (by omega) (by omega)
        omega
      · have hi : i < m := by omega
        have le : g*i+g ≤ g*m := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ hi
        have pos := Nat.mul_pos gp (by omega : 0 < j)
        have au := (((ih i hi (by omega)).2 t ht' (by omega)).2 (by omega)).2 hx
        have na : ¬A (g*m+t) := fun h =>
          (by have := uniq (g*i+t) (g*j) (g*m+t) 0 au hy h b0 (by omega) (by omega); omega)
        refine ⟨fun h => (na h).elim, fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩
        · by_contra nt
          have := uniq (g*i+t) (g*j) 0 (g*m+t) au hy a0 h (by omega) (by omega)
          omega
        · have := uniq (g*i) (g*j) (g*m) 0 hx hy h b0 (by omega) (by omega)
          omega
  refine ⟨?_,?_,?_⟩
  · intro i hi a
    have e := Nat.div_add_mod i g
    exact ((block (i/g) (by omega)).2 (i%g) (Nat.mod_lt i gp) (by omega)).1 (by rwa [e])
  · intro i hi b
    have e := Nat.div_add_mod i g
    by_cases h : r ≤ g*(i/g)+g
    · exact Or.inr h
    exact Or.inl (Nat.dvd_of_mod_eq_zero
      ((((block (i/g) (by omega)).2 (i%g) (Nat.mod_lt i gp) (by omega)).2 (by omega)).1 (by rwa [e])))
  · have cut (k : ℕ) (hk : k < (r-1)/g+1) : g*k < r := by
      have le := (Nat.le_div_iff_mul_le gp).mp (by omega : k ≤ (r-1)/g)
      rw [mul_comm] at le
      omega
    refine ⟨by simpa using a0,by simpa using b0,fun k h => (block k (cut k h)).1,?_⟩
    intro i j k l ai bj ak bl e h
    have := cut (i+j) h
    rw [Nat.mul_add] at this
    apply Nat.eq_of_mul_eq_mul_left gp
    exact uniq _ _ _ _ ai bj ak bl (by rw [← Nat.mul_add,← Nat.mul_add,e]) this

private theorem tile_count (k : ℕ) {r : ℕ} (hr : 0 < r) (bd : r ≤ 2^k)
    {A B : ℕ → Prop} (ht :
      (A 0 ∧ B 0 ∧ (∀ n < r, ∃ x y, A x ∧ B y ∧ x+y=n) ∧
      ∀ x y u v, A x → B y → A u → B v → x+y=u+v → x+y<r → x=u)) (N : ℕ) (s : Finset (ℕ × ℕ))
    (ok : ∀ p ∈ s, p.1 < r ∧ p.2 < r ∧ A p.1 ∧ B p.2 ∧ p.1+p.2 = N) :
    s.card ≤ k+1 := by
  induction k generalizing r A B N s with
  | zero =>
    rw [pow_zero] at bd
    exact Finset.card_le_one.mpr fun x hx y hy => by
      have := ok x hx
      have := ok y hy
      exact Prod.ext (by omega) (by omega)
  | succ k ih =>
    have oriented (A B : ℕ → Prop) (s : Finset (ℕ × ℕ))
        (ht :
      (A 0 ∧ B 0 ∧ (∀ n < r, ∃ x y, A x ∧ B y ∧ x+y=n) ∧
      ∀ x y u v, A x → B y → A u → B v → x+y=u+v → x+y<r → x=u))
        (ok : ∀ p ∈ s, p.1 < r ∧ p.2 < r ∧ A p.1 ∧ B p.2 ∧ p.1+p.2 = N)
        (ha : 1 < r → A 1) : s.card ≤ k+1+1 := by
      classical
      by_cases existsB : ∃ y, 0<y ∧ y<r ∧ B y
      · let g := Nat.find existsB
        have ⟨gp,gr,bg⟩ : 0<g ∧ g<r ∧ B g := Nat.find_spec existsB
        have ge : 2 ≤ g := by
          by_contra! h
          have a : A g := by rw [show g=1 by omega]; exact ha (by omega)
          have := ht.2.2.2 g 0 0 g a ht.2.1 ht.1 bg (by omega) (by omega)
          omega
        have init (i : ℕ) (hi : i<g) : A i := by
          obtain ⟨a,b,u,v,h⟩ := ht.2.2.1 i (by omega)
          have bz : b=0 := by
            by_contra ne
            exact Nat.find_min existsB (show b<g by omega) ⟨by omega,by omega,v⟩
          rwa [← h,bz,add_zero]
        obtain ⟨proj,exception,ct⟩ := coarse ht hr ge bg init
        have half : (r-1)/g+1 ≤ 2^k := by
          have e := Nat.div_add_mod (r-1) g
          have := Nat.mul_le_mul_right ((r-1)/g) ge
          rw [pow_succ] at bd
          omega
        let R := s.filter (fun p => g ∣ p.2)
        let f := fun p : ℕ × ℕ => (p.1/g,p.2/g)
        have inj : Set.InjOn f R := by
          intro x hx y hy eq
          obtain ⟨hx',dx⟩ := mem_filter.mp hx
          obtain ⟨hy',dy⟩ := mem_filter.mp hy
          have h : x.2/g = y.2/g := congrArg Prod.snd eq
          have h2 : x.2 = y.2 := by
            rw [← Nat.mul_div_cancel' dx,h,Nat.mul_div_cancel' dy]
          exact Prod.ext (by have := ok _ hx'; have := ok _ hy'; omega) h2
        have main : R.card ≤ k+1 := by
          rw [← card_image_of_injOn inj]
          apply ih (Nat.succ_pos _) half (A:=fun i => A (g*i)) (B:=fun i => B (g*i)) ct (N/g)
          intro p hp
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
          obtain ⟨hx,dx⟩ := mem_filter.mp hx
          obtain ⟨lx,ly,ax,by',eq⟩ := ok x hx
          have dy := Nat.mul_div_cancel' dx
          refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x.1 ≤ r-1)),
            Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x.2 ≤ r-1)),
            proj _ lx ax,show B (g*(x.2/g)) from by rwa [dy],?_⟩
          change x.1/g+x.2/g = N/g
          rw [← eq]
          conv_rhs => rw [← dy,Nat.add_mul_div_left _ _ gp]
        have tail : (s.filter (fun p => ¬g ∣ p.2)).card ≤ 1 := by
          apply card_le_one.mpr
          intro x hx y hy
          obtain ⟨hx,dx⟩ := mem_filter.mp hx
          obtain ⟨hy,dy⟩ := mem_filter.mp hy
          obtain ⟨_,lx,_,bx,ex⟩ := ok x hx
          obtain ⟨_,ly,_,by',ey⟩ := ok y hy
          have ux := (exception x.2 lx bx).resolve_left dx
          have uy := (exception y.2 ly by').resolve_left dy
          have := Nat.div_add_mod x.2 g
          have := Nat.div_add_mod y.2 g
          have u : x.2 = y.2 := by
            rcases le_total x.2 y.2 with h|h
            · have := ht.2.2.2 (y.2-x.2) x.2 0 y.2 (init _ (by omega)) bx ht.1 by' (by omega) (by omega)
              omega
            · have := ht.2.2.2 (x.2-y.2) y.2 0 x.2 (init _ (by omega)) by' ht.1 bx (by omega) (by omega)
              omega
          exact Prod.ext (by omega) u
        have sum := card_filter_add_card_filter_not (s:=s) (fun p => g ∣ p.2)
        change R.card + _ = s.card at sum
        omega
      · have single : s.card ≤ 1 := by
          apply card_le_one.mpr
          intro x hx y hy
          have a := ok x hx
          have b := ok y hy
          have zx : x.2=0 := by
            by_contra ne
            exact existsB ⟨_, Nat.pos_of_ne_zero ne,a.2.1,a.2.2.2.1⟩
          have zy : y.2=0 := by
            by_contra ne
            exact existsB ⟨_, Nat.pos_of_ne_zero ne,b.2.1,b.2.2.2.1⟩
          exact Prod.ext (by omega) (by omega)
        omega
    by_cases h : 1 < r → A 1
    · exact oriented A B s ht ok h
    have h := Classical.not_imp.mp h
    obtain ⟨a,b,u,v,e⟩ := ht.2.2.1 1 h.1
    have b1 : B 1 := by
      have na : a≠1 := fun e => h.2 (e ▸ u)
      rwa [show 1=b by omega]
    have flip :
      (B 0 ∧ A 0 ∧ (∀ n < r, ∃ x y, B x ∧ A y ∧ x+y=n) ∧
      ∀ x y u v, B x → A y → B u → A v → x+y=u+v → x+y<r → x=u) := by
      refine ⟨ht.2.1,ht.1,?_,?_⟩
      · intro t h
        obtain ⟨i,j,a,b,e⟩ := ht.2.2.1 t h
        exact ⟨j,i,b,a,by omega⟩
      · intro i j m n bi aj bm an e h
        have := ht.2.2.2 _ _ _ _ aj bi an bm (by omega) (by omega)
        omega
    rw [← card_image_of_injective s (Equiv.prodComm ℕ ℕ).injective]
    refine oriented B A _ flip ?_ (fun _ => b1)
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨i,j,a,b,e⟩ := ok _ hx
    exact ⟨j,i,b,a,(Nat.add_comm _ _).trans e⟩

-- The coefficients below the first exceptional block are one.
-- Therefore *all* coefficients are bounded logarithmically in r.
private theorem bound_coeff {r k : ℕ} (a b : ℕ → ℤ) (hr : 0 < r) (bd : r ≤ 2^k)
    (a0 : a 0=1) (b0 : b 0=1)
    (fa : ∀ i<r, a i=0 ∨ a i=1) (fb : ∀ i<r, b i=0 ∨ b i=1)
    (one : ∀ n<r, (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=n), a p.1*b p.2) = 1) (n : ℕ) : (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=n), a p.1*b p.2) ≤ (k:ℤ)+1 := by
  let S (m : ℕ) := (range r ×ˢ range r).filter
    (fun p : ℕ×ℕ => p.1+p.2=m ∧ a p.1=1 ∧ b p.2=1)
  have size (m : ℕ) : (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=m), a p.1*b p.2) = ((S m).card:ℤ) := by
    let T := (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=m)
    have et : S m = T.filter (fun p => a p.1 = 1 ∧ b p.2 = 1) := by
      simp only [S,T,filter_filter]
    have boole : ((S m).card : ℤ) = ∑ p ∈ T, if a p.1=1 ∧ b p.2=1 then (1:ℤ) else 0 := by
      rw [← sum_filter,← et]
      simp
    rw [boole]
    apply sum_congr rfl
    intro p hp
    obtain ⟨lx,ly⟩ := mem_product.mp (mem_filter.mp hp).1
    rcases fa _ (mem_range.mp lx) with h|h <;>
      rcases fb _ (mem_range.mp ly) with g|g <;> simp [h,g]
  have sole (m : ℕ) (hm : m < r) : ∃ p, S m = {p} := by
    apply card_eq_one.mp
    have := (size m).symm.trans (one m hm)
    exact_mod_cast this
  have ht :
      (a 0=1 ∧ b 0=1 ∧ (∀ n < r, ∃ x y, a x=1 ∧ b y=1 ∧ x+y=n) ∧
      ∀ x y u v, a x=1 → b y=1 → a u=1 → b v=1 → x+y=u+v → x+y<r → x=u) := by
    refine ⟨a0,b0,?_,?_⟩
    · intro m hm
      obtain ⟨p,hp⟩ := sole m hm
      have mem : p ∈ S m := hp.symm ▸ mem_singleton_self _
      obtain ⟨e,ha,hb⟩ := (mem_filter.mp mem).2
      exact ⟨_,_,ha,hb,e⟩
    · intro i j u v ai bj au bv e h
      obtain ⟨p,hp⟩ := sole _ h
      have m1 : (i,j) ∈ S (i+j) := by simp [S,ai,bj]; omega
      have m2 : (u,v) ∈ S (i+j) := by simp [S,au,bv,e]; omega
      rw [hp,mem_singleton] at m1 m2
      exact congrArg Prod.fst (m1.trans m2.symm)
  rw [size]
  have hh : (S n).card ≤ k+1 := by
    apply tile_count k hr bd (A:=fun i => a i=1) (B:=fun j => b j=1) ht n
    intro p hp
    obtain ⟨mem,e,x,y⟩ := mem_filter.mp hp
    obtain ⟨i,j⟩ := mem_product.mp mem
    exact ⟨mem_range.mp i,mem_range.mp j,x,y,e⟩
  exact_mod_cast hh

private theorem geomFront (r : ℕ) :
    999999 * (∑ i ∈ range r, (1000000:ℤ)^(r-i)) =
      1000000*((1000000:ℤ)^r-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_succ]
    linarith

private theorem frontSize (r : ℕ) (a : ℕ → ℤ) (fa : ∀ i<r, a i=0 ∨ a i=1) :
    1000000 * (∑ t ∈ range r, a t*(1000000:ℤ)^(r-t)) ≤ 1000002 * (1000000:ℤ)^r := by
  have cmp : (∑ t ∈ range r, a t*(1000000:ℤ)^(r-t)) ≤ ∑ i ∈ range r, (1000000:ℤ)^(r-i) := by
    apply sum_le_sum
    intro i hi
    rcases fa _ (mem_range.mp hi) with h|h
    · rw [h,zero_mul]; positivity
    · rw [h,one_mul]
  linarith [geomFront r,show 0 ≤ (1000000:ℤ)^r by positivity]

private theorem frontProduct {r : ℕ} (a b : ℕ → ℤ)
    (one : ∀ i<r, (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=i), a p.1*b p.2) = 1) (zero : (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=r), a p.1*b p.2) = 0)
    (bd : ∀ n, (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=n), a p.1*b p.2) ≤ 901) :
    999999 * ((∑ t ∈ range r, a t*(1000000:ℤ)^(r-t)) * (∑ t ∈ range r, b t*(1000000:ℤ)^(r-t))) ≤
      1000000 * ((1000000:ℤ)^r)^2 - (1000000-901)*(1000000:ℤ)^r := by
  let B : ℤ := 1000000
  let q := fun n => (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=n), a p.1*b p.2) * B^(2*r-n)
  have fold : (∑ t ∈ range r, a t*(1000000:ℤ)^(r-t)) * (∑ t ∈ range r, b t*(1000000:ℤ)^(r-t)) = ∑ n ∈ range (r+1+r), q n := by
    have fiber := sum_fiberwise_of_maps_to
      (s := range r ×ˢ range r) (t := range (r+1+r))
      (g := fun p : ℕ×ℕ => p.1+p.2)
      (by intro p hp; simp only [mem_product,mem_range] at hp ⊢; omega)
      (fun p => a p.1*b p.2*B^(2*r-(p.1+p.2)))
    calc
      _ = ∑ p ∈ range r ×ˢ range r, a p.1*b p.2*B^(2*r-(p.1+p.2)) := by
        rw [sum_product, sum_mul]
        apply sum_congr rfl
        intro i hi
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hi
        have := mem_range.mp hj
        change a i * B^(r-i) * (b j * B^(r-j)) = a i * b j * B^(2*r-(i+j))
        rw [show 2*r-(i+j)=r-i+(r-j) by omega,pow_add]
        ring
      _ = _ := by
        rw [← fiber]
        apply sum_congr rfl
        intro n hn
        unfold q
        rw [sum_mul]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
  have first : (∑ i ∈ range r, q i) = B^r * ∑ i ∈ range r, B^(r-i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    dsimp only [q]
    rw [one i h,one_mul,← pow_add,show 2*r-i=r+(r-i) by omega]
  have last : (∑ i ∈ range r, q (r+1+i)) ≤ 901 * ∑ i ∈ range r, B^(r-1-i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    dsimp only [q]
    rw [show 2*r-(r+1+i)=r-1-i by omega]
    exact mul_le_mul_of_nonneg_right (bd _) (by unfold B; positivity)
  have tail : 999999*(∑ i ∈ range r, B^(r-1-i)) = B^r-1 := by
    rw [show (∑ i ∈ range r, B^(r-1-i)) = ∑ i ∈ range r, B^i by
      exact sum_range_reflect (fun i => B^i) r]
    clear one zero bd fold first last
    clear q
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ,pow_succ]
      dsimp [B] at *
      linarith
  rw [fold, sum_range_add, sum_range_succ, first, show q r = 0 by simp [q,zero]]
  have front : 999999 * (∑ i ∈ range r, B^(r-i)) = 1000000*(B^r-1) := geomFront r
  change _ ≤ 1000000*(B^r)^2 - (1000000-901)*B^r
  linarith only [last,tail,congrArg (fun z : ℤ => B^r*z) front]

private theorem cross_bound (U V P X Y : ℤ)
    (hp : 1000000 ≤ P) (hu : 1000000*U ≤ 1000002*P) (hv : 1000000*V ≤ 1000002*P)
    (huv : 999999*(U*V) ≤ 1000000*P^2 - (1000000-901)*P)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (mx : X < 1000000) (my : Y < 1000000)
    (h : 2*(1000000*P)^2 ≤ 3*(777000*U+X+1)*(858000*V+Y+1)) :
    1998150000 ≤ 2574*X+2331*Y := by
  by_contra! hsmall
  have x := mul_le_mul_of_nonneg_right hv (by omega : 0 ≤ X+1)
  have y := mul_le_mul_of_nonneg_right hu (by omega : 0 ≤ Y+1)
  have z := mul_lt_mul_of_pos_left hsmall (by omega : 0 < P)
  have w := mul_le_mul (show X+1 ≤ 1000000 by omega)
    (show Y+1 ≤ 1000000 by omega) (by omega : 0 ≤ Y+1) (by decide)
  linarith only [x,y,z,w,hp,huv,h]

private theorem fold_high (i : ℕ) (X a : ℕ → ℤ) (c : ℤ)
    (hx : ∀ j < i, X j = c*a j) :
    (∑ j ∈ range (i+1), X j * (1000000:ℤ)^(i+1-1-j)) =
      c * (∑ t ∈ range i, a t*(1000000:ℤ)^(i-t)) + X i := by
  rw [sum_range_succ]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [hx _ (mem_range.mp hj),mul_assoc]

private theorem fold_low (i : ℕ) (X a : ℕ → ℤ) (c : ℤ)
    (hx : ∀ j < i, X j = c*a j) :
    (∑ j ∈ range (i+1), X j * (1000000:ℤ)^j) =
      c * (∑ j ∈ range i, a j * (1000000:ℤ)^j) + (1000000:ℤ)^i * X i := by
  rw [sum_range_succ,mul_comm (X i),mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [hx _ (mem_range.mp hj),mul_assoc]

private theorem rescale (r : ℕ) (a : ℕ → ℤ) :
    (∑ t ∈ range r, a t*(1000000:ℤ)^(r-t)) = 1000000 * (∑ j ∈ range r, a j*(1000000:ℤ)^(r-1-j)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show r-j=r-1-j+1 by omega, pow_succ]
  ring

private theorem leading (i : ℕ) (hi : 0 < i) (a : ℕ → ℤ) (a0 : a 0=1)
    (fa : ∀ j < i, a j = 0 ∨ a j = 1) :
    (1000000:ℤ)^i ≤ (∑ t ∈ range i, a t*(1000000:ℤ)^(i-t)) := by
  have lead := single_le_sum (s:=range i) (f:=fun j => a j*(1000000:ℤ)^(i-j))
    (fun j hj => mul_nonneg (by rcases fa j (mem_range.mp hj) with h|h <;> omega)
      (by positivity)) (mem_range.mpr hi)
  simp only [a0,one_mul,Nat.sub_zero] at lead
  exact lead

private theorem invariants (r : ℕ) (hr : 0<r) (a b X Y RX RY : ℕ → ℤ)
    (a0 : a 0=1) (b0 : b 0=1)
    (fa : ∀ i<r, a i=0 ∨ a i=1) (fb : ∀ i<r, b i=0 ∨ b i=1)
    (regular : ∀ i<r, X i=777000*a i ∧ Y i=858000*b i ∧ RX i=777*a i ∧ RY i=858*b i)
    (nn : ∀ i≤r, 0 ≤ X i ∧ 0 ≤ Y i)
    (both : ∀ i≤r,
      3*(777000*(∑ t ∈ range i, a t*(1000000:ℤ)^(i-t))+X i)*(858000*(∑ t ∈ range i, b t*(1000000:ℤ)^(i-t))+Y i) < 2*(1000000*(1000000:ℤ)^i)^2 ∧
      (1000000:ℤ)^(i+1) ∣
        3*(777*(∑ j ∈ range i, a j*(1000000:ℤ)^j)+(1000000:ℤ)^i*RX i)*
          (858*(∑ j ∈ range i, b j*(1000000:ℤ)^j)+(1000000:ℤ)^i*RY i)+2)
    (exc : 2000 < 2574*X r+2331*Y r) :
    (∀ i<r, (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=i), a p.1*b p.2) = 1) ∧ (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=r), a p.1*b p.2) = 0 ∧
      (1000000:ℤ) ∣ 2574*RX r+2331*RY r+2 := by
  have step (i : ℕ) (hi : 0 < i) (le : i≤r) (hh : ∀ j < i, (∑ p ∈ (range i ×ˢ range i).filter (fun p : ℕ×ℕ => p.1+p.2=j), a p.1*b p.2)=1) :
      let H := (∑ p ∈ (range i ×ˢ range i).filter (fun p : ℕ×ℕ => p.1+p.2=i), a p.1*b p.2)
      (H=0 ∨ H=1) ∧ ((1000000:ℤ) ∣ 2574*RX i+2331*RY i+2*(1-H)) ∧
      2574*X i+2331*Y i ≤ (if H=0 then 2000000000 else 2000) ∧
      (H+a i+b i=1 → ∀ j < i+1, (∑ p ∈ (range (i+1) ×ˢ range (i+1)).filter (fun p : ℕ×ℕ => p.1+p.2=j), a p.1*b p.2) = 1) := by
    have la := leading i hi a a0 (fun j hj => fa _ (by omega))
    have lb := leading i hi b b0 (fun j hj => fb _ (by omega))
    have top := (both i le).1
    rw [rescale i a] at la top
    rw [rescale i b] at lb top
    apply arithmetic_port i a b (RX i) (RY i) (X i) (Y i)
      (777000*(∑ j ∈ range i, a j*(1000000:ℤ)^(i-1-j)))
      (858000*(∑ j ∈ range i, b j*(1000000:ℤ)^(i-1-j))) hi a0 b0
      (fun j hj => by rcases fa j (by omega) with h|h <;> omega)
      (fun j hj => by rcases fb j (by omega) with h|h <;> omega)
      hh (both i le).2 rfl rfl (nn i le).1 (nn i le).2
    · linarith only [la]
    · linarith only [lb]
    · rw [mul_left_comm 1000000 777000, mul_left_comm 1000000 858000]
      exact top
  have inv (i : ℕ) (hi : 0 < i) (le : i≤r) : ∀ j < i, (∑ p ∈ (range i ×ˢ range i).filter (fun p : ℕ×ℕ => p.1+p.2=j), a p.1*b p.2)=1 := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i=0
      · subst i
        intro j hj
        have h0 : j=0 := by omega
        have eq : ((range 1 ×ˢ range 1).filter (fun p : ℕ×ℕ => p.1+p.2=0)) = {(0,0)} := by decide
        rw [h0,eq,sum_singleton]
        simp [a0,b0]
      have ip : 0 < i := by omega
      obtain ⟨e,modu,sz,ext⟩ := step i ip (by omega) (ih ip (by omega))
      apply ext
      obtain ⟨x,y,u,v⟩ := regular i le
      rw [x,y] at sz
      rw [u,v] at modu
      obtain ⟨z,hz⟩ := modu
      have aa := fa i le
      have bb := fb i le
      split at sz <;> omega
  have all := inv r hr le_rfl
  obtain ⟨e,modu,sz,_⟩ := step r hr le_rfl all
  have h0 : (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=r), a p.1*b p.2) = 0 := by split at sz <;> omega
  exact ⟨all,h0,by simpa only [h0,sub_zero,mul_one] using modu⟩

/-- The first three digits describe the low part in one orientation and the
high part in the other. The unknown three-digit tail contributes at most 999. -/
private theorem prefix_three (u : List ℕ) (hu : u.length = 6) (su : ∀ i ∈ u, i < 10) :
    ∃ a b c r s : ℕ, a < 10 ∧ b < 10 ∧ c < 10 ∧ r < 1000 ∧
      Nat.ofDigits (10 : ℕ) (u.take 1).reverse = a ∧
      Nat.ofDigits (10 : ℕ) (u.take 2).reverse = b + 10 * a ∧
      Nat.ofDigits (10 : ℕ) (u.take 3).reverse = c + 10 * (b + 10 * a) ∧
      Nat.ofDigits (10 : ℕ) u.reverse = r + 1000 * (c + 10 * (b + 10 * a)) ∧
      Nat.ofDigits (10 : ℕ) u = a + 10 * (b + 10 * (c + 10 * s)) := by
  match u with
  | a :: b :: c :: l =>
    simp only [List.length_cons] at hu
    have hl : l.length = 3 := by omega
    simp only [List.forall_mem_cons] at su
    obtain ⟨ha, hb, hc, hs⟩ := su
    have hr := Nat.ofDigits_lt_base_pow_length (b := 10) (l := l.reverse) (by decide)
      (by simpa using hs)
    rw [List.length_reverse, hl] at hr
    refine ⟨a, b, c, Nat.ofDigits 10 l.reverse, Nat.ofDigits 10 l, ha, hb, hc, hr,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [Nat.ofDigits_cons]
    · simp [Nat.ofDigits_cons]
    · simp [Nat.ofDigits_cons]
    · simp [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_cons, hl]
    · simp [Nat.ofDigits_cons]
  | [] | [_] | [_, _] => simp at hu

private theorem not_empty (u v : List ℕ) (k : ℕ)
    (hu : u.length = 6) (hv : v.length = 6) (su : ∀ i ∈ u, i < 10) (sv : ∀ i ∈ v, i < 10)
    (pref : (k, Nat.ofDigits 10 (u.take k).reverse, Nat.ofDigits 10 (v.take k).reverse) ∈
      ([(1,2,0), (1,4,2), (2,72,0), (2,74,2), (3,2,850), (3,4,852), (3,772,0), (3,774,2)]
        : List (ℕ × ℕ × ℕ))) :
    2000 < 2574 * ((Nat.ofDigits (10 : ℕ) u.reverse : ℕ) : ℤ) + 2331 * ((Nat.ofDigits (10 : ℕ) v.reverse : ℕ) : ℤ) := by
  obtain ⟨a, b, c, r, _, ha, hb, hc, _, h1, h2, h3, hr, _⟩ := prefix_three u hu su
  obtain ⟨d, e, f, t, _, hd, he, hf, _, g1, g2, g3, ht, _⟩ := prefix_three v hv sv
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at pref
  rcases pref with ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ |
    ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ <;> omega

private theorem prefix_bound (u v : List ℕ) (k : ℕ)
    (hu : u.length = 6) (hv : v.length = 6) (su : ∀ i ∈ u, i < 10) (sv : ∀ i ∈ v, i < 10)
    (pref : (k, Nat.ofDigits 10 (u.take k).reverse, Nat.ofDigits 10 (v.take k).reverse) ∈
      ([(1,2,0), (1,4,2), (2,72,0), (2,74,2), (3,2,850), (3,4,852), (3,772,0), (3,774,2)]
        : List (ℕ × ℕ × ℕ)))
    (modu : (1000000 : ℤ) ∣ 2574 * ((Nat.ofDigits (10 : ℕ) u : ℕ) : ℤ) + 2331 * ((Nat.ofDigits (10 : ℕ) v : ℕ) : ℤ) + 2)
    (near : 1998150000 ≤ 2574 * ((Nat.ofDigits (10 : ℕ) u.reverse : ℕ) : ℤ) +
      2331 * ((Nat.ofDigits (10 : ℕ) v.reverse : ℕ) : ℤ)) :
    k = 3 ∧ ((Nat.ofDigits 10 (u.take k).reverse = 4 ∧ Nat.ofDigits 10 (v.take k).reverse = 852) ∨
      (Nat.ofDigits 10 (u.take k).reverse = 774 ∧ Nat.ofDigits 10 (v.take k).reverse = 2)) := by
  obtain ⟨a, b, c, r, s, ha, hb, hc, hr, h1, h2, h3, hu', hs⟩ := prefix_three u hu su
  obtain ⟨d, e, f, t, w, hd, he, hf, ht, g1, g2, g3, hv', hw⟩ := prefix_three v hv sv
  -- With prefixes 74 and 02 the lower bound forces 749 and 029. Reversing
  -- those triples in the divisibility test gives 100 modulo 1000.
  have bad : ¬ (b + 10 * a = 74 ∧ e + 10 * d = 2) := by
    rintro ⟨p, q⟩
    have h : a = 7 ∧ b = 4 ∧ c = 9 ∧ d = 0 ∧ e = 2 ∧ f = 9 := by omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [hs, hw] at modu
    obtain ⟨m, hm⟩ := modu
    omega
  clear modu
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at pref
  rcases pref with ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ |
    ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ <;> omega

/-- Retain both product bounds from the parent reduction (PR #151069), using the
same decimal prefix test as `prefix_constraints` and the same base-million folds. -/
private theorem raw_word (s : List ℕ) (small : ∀ d ∈ s, d < 10)
    (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10^(2*s.length))
    (m : ℕ) (hm : 6*m ≤ s.length) :
    let x := fun i => ((s.drop (6*i)).take 6).reverse
    let y := fun i => ((s.reverse.drop (6*i)).take 6).reverse
    let v := fun w : List ℕ => ((Nat.ofDigits (10 : ℕ) w : ℕ) : ℤ)
    let X := ∑ i ∈ range m, v (x i) * (1000000 : ℤ)^(m-1-i)
    let Y := ∑ i ∈ range m, v (y i) * (1000000 : ℤ)^(m-1-i)
    3*X*Y < 2*((1000000 : ℤ)^m)^2 ∧ 2*((1000000 : ℤ)^m)^2 ≤ 3*(X+1)*(Y+1) ∧
      (1000000 : ℤ)^m ∣ 3*(∑ i ∈ range m, v (x i).reverse * (1000000 : ℤ)^i)*
        (∑ i ∈ range m, v (y i).reverse * (1000000 : ℤ)^i) + 2 := by
  have hr : 6*m ≤ s.reverse.length := by simpa using hm
  have base : (1000000 : ℤ)^m = (10 : ℤ)^(6*m) := by rw [pow_mul]; norm_num
  dsimp only
  simp only [List.reverse_reverse]
  rw [high_fold s m hm, high_fold s.reverse m hr,
    low_fold s m hm, low_fold s.reverse m hr, base]
  obtain ⟨front, back⟩ := prefix_constraints s small product m hm
  refine ⟨by exact_mod_cast front, ?_, by exact_mod_cast back⟩
  have left := ends s small (6*m) hm
  have right := ends s.reverse (fun d hd => small d (List.mem_reverse.mp hd)) (6*m) hr
  simp only [List.reverse_reverse, List.length_reverse] at right
  have eqn : 3 * Nat.ofDigits (10 : ℕ) s.reverse * Nat.ofDigits (10 : ℕ) s + 2 =
      2 * (10^(6*m) * 10^(s.length - 6*m))^2 := by
    rw [← pow_add, Nat.add_sub_of_le hm]
    simpa only [← pow_mul, Nat.mul_comm s.length 2] using product
  have tests := prefix_tests (10^(6*m)) (10^(s.length - 6*m)) _ _ _ _ _ _ (by positivity)
    eqn left.2.1 left.2.2 right.2.1 right.2.2 left.1 right.1
  exact_mod_cast tests.2.1

/-- A late first departure with the forced trailing residue. -/
def H1 : Prop := ∀ (s : List ℕ) (r k : ℕ),
    (∀ d ∈ s, d < 10) → 2^900 < r → 6*(r+1) ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    Nat.ofDigits 10 s % 10 = 7 → Nat.ofDigits 10 s.reverse % 10 = 8 →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
        ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ×ℕ×ℕ)) →
    (1000000:ℤ) ∣
      2574*↑(Nat.ofDigits (10:ℕ) ((s.drop (6*r)).take 6)) +
      2331*↑(Nat.ofDigits (10:ℕ) ((s.reverse.drop (6*r)).take 6)) + 2 →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

/-- Only the two indicated orientations in the narrow leading strip. -/
def H2 : Prop := ∀ (s : List ℕ) (r : ℕ),
    (∀ d ∈ s, d < 10) → 0 < r → r ≤ 2^900 → 6*(r+1) ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    Nat.ofDigits 10 s % 10 = 7 → Nat.ofDigits 10 s.reverse % 10 = 8 →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    let u := (s.drop (6*r)).take 6
    let v := (s.reverse.drop (6*r)).take 6
    (Nat.ofDigits 10 (u.take 3).reverse, Nat.ofDigits 10 (v.take 3).reverse) ∈
      ([(4,852),(774,2)] : List (ℕ×ℕ)) →
    (1000000:ℤ) ∣ 2574*↑(Nat.ofDigits (10:ℕ) u) + 2331*↑(Nat.ofDigits (10:ℕ) v) + 2 →
    (1998150000:ℤ) ≤ 2574*↑(Nat.ofDigits (10:ℕ) u.reverse) + 2331*↑(Nat.ofDigits (10:ℕ) v.reverse) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → OMA.R_oeis_a401895_R1_H3_R3.H2 := by
  intro late short s r k small rp width len h7 h8 old pref product
  let u := fun i => (s.drop (6*i)).take 6
  let v := fun i => (s.reverse.drop (6*i)).take 6
  let val := fun w : List ℕ => ((Nat.ofDigits (10:ℕ) w : ℕ):ℤ)
  let X := fun i => val (u i).reverse
  let Y := fun i => val (v i).reverse
  let RX := fun i => val (u i)
  let RY := fun i => val (v i)
  let a := fun i => if X i = 777000 then (1:ℤ) else 0
  let b := fun i => if Y i = 858000 then (1:ℤ) else 0
  have lu (i : ℕ) (hi : i≤r) : (u i).length=6 := by simp [u]; omega
  have lv (i : ℕ) (hi : i≤r) : (v i).length=6 := by simp [v]; omega
  have su (i : ℕ) (d : ℕ) (h : d ∈ u i) := small d (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have sv (i : ℕ) (d : ℕ) (h : d ∈ v i) :=
    small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have fa (i : ℕ) (_h : i<r) : a i=0 ∨ a i=1 := by unfold a; split <;> simp
  have fb (i : ℕ) (_h : i<r) : b i=0 ∨ b i=1 := by unfold b; split <;> simp
  obtain ⟨f,g⟩ := first_blocks s (by omega) small h7 h8 product
  have u0 : u 0 = [7,7,7,0,0,0] := by simpa [u] using f
  have v0 : v 0 = [8,5,8,0,0,0] := by simpa [v] using g
  have a0 : a 0=1 := by unfold a X; rw [u0]; decide
  have b0 : b 0=1 := by unfold b Y; rw [v0]; decide
  have regular (i : ℕ) (hi : i<r) :
      X i=777000*a i ∧ Y i=858000*b i ∧ RX i=777*a i ∧ RY i=858*b i := by
    obtain ⟨h₁,h₂⟩ := old i hi
    have hu := reversed_block_values (u i).reverse (by rw [List.length_reverse]; exact lu i hi.le)
      (fun z hz => su i z (List.mem_reverse.mp hz))
    have hv := reversed_block_values (v i).reverse (by rw [List.length_reverse]; exact lv i hi.le)
      (fun z hz => sv i z (List.mem_reverse.mp hz))
    have us : u i = [0,0,0,0,0,0] ∨ u i = [7,7,7,0,0,0] := by
      rcases h₁ with e|e
      · exact Or.inl (by rw [← List.reverse_reverse (u i),hu.1 e]; rfl)
      · exact Or.inr (by rw [← List.reverse_reverse (u i),hu.2.1 e]; rfl)
    have vs : v i = [0,0,0,0,0,0] ∨ v i = [8,5,8,0,0,0] := by
      rcases h₂ with e|e
      · exact Or.inl (by rw [← List.reverse_reverse (v i),hv.1 e]; rfl)
      · exact Or.inr (by rw [← List.reverse_reverse (v i),hv.2.2 e]; rfl)
    unfold a b X Y RX RY
    rcases us with ex|ex <;> rcases vs with ey|ey <;> rw [ex,ey] <;> decide
  have tests (i : ℕ) (hi : i≤r) :
      let U := 777000*(∑ t ∈ range i, a t*(1000000:ℤ)^(i-t))+X i
      let V := 858000*(∑ t ∈ range i, b t*(1000000:ℤ)^(i-t))+Y i
      3*U*V < 2*(1000000*(1000000:ℤ)^i)^2 ∧
      2*(1000000*(1000000:ℤ)^i)^2 ≤ 3*(U+1)*(V+1) ∧
      (1000000:ℤ)^(i+1) ∣
        3*(777*(∑ j ∈ range i, a j*(1000000:ℤ)^j)+(1000000:ℤ)^i*RX i)*
          (858*(∑ j ∈ range i, b j*(1000000:ℤ)^j)+(1000000:ℤ)^i*RY i)+2 := by
    have h := raw_word s small product (i+1) (by omega)
    simp only [List.reverse_reverse] at h
    change 3*(∑ j ∈ range (i+1), X j*(1000000:ℤ)^(i+1-1-j))*
      (∑ j ∈ range (i+1), Y j*(1000000:ℤ)^(i+1-1-j)) < 2*((1000000:ℤ)^(i+1))^2 ∧
      2*((1000000:ℤ)^(i+1))^2 ≤
        3*((∑ j ∈ range (i+1), X j*(1000000:ℤ)^(i+1-1-j))+1)*
          ((∑ j ∈ range (i+1), Y j*(1000000:ℤ)^(i+1-1-j))+1) ∧
      (1000000:ℤ)^(i+1) ∣ 3*(∑ j ∈ range (i+1), RX j*(1000000:ℤ)^j)*
        (∑ j ∈ range (i+1), RY j*(1000000:ℤ)^j)+2 at h
    rw [fold_high i X a 777000 (fun j hj => (regular j (hj.trans_le hi)).1),
      fold_high i Y b 858000 (fun j hj => (regular j (hj.trans_le hi)).2.1),
      fold_low i RX a 777 (fun j hj => (regular j (hj.trans_le hi)).2.2.1),
      fold_low i RY b 858 (fun j hj => (regular j (hj.trans_le hi)).2.2.2)] at h
    exact ⟨by simpa only [pow_succ' (1000000:ℤ) i] using h.1,
      by simpa only [pow_succ' (1000000:ℤ) i] using h.2.1,h.2.2⟩
  have exc := not_empty (u r) (v r) k (lu _ le_rfl) (lv _ le_rfl) (su _) (sv _) pref
  obtain ⟨one,zero,modu⟩ := invariants r rp a b X Y RX RY a0 b0 fa fb regular
    (fun _ _ => ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩)
    (fun i hi => ⟨(tests i hi).1,(tests i hi).2.2⟩) exc
  by_cases bd : r ≤ 2^900
  · have c : ∀ n, (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=n), a p.1*b p.2) ≤ 901 := bound_coeff a b rp bd a0 b0 fa fb one
    have top (w : List ℕ) (hw : w.length=6) (sw : ∀ i∈w, i<10) : val w.reverse < 1000000 := by
      have hh := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=w.reverse) (by decide)
        (by simpa using sw)
      rw [List.length_reverse,hw] at hh
      unfold val
      exact_mod_cast (show Nat.ofDigits 10 w.reverse < 1000000 from hh)
    have hp : (1000000:ℤ) ≤ (1000000:ℤ)^r := by
      simpa using pow_le_pow_right₀ (by decide : (1:ℤ)≤1000000) rp
    have near := cross_bound _ _ _ (X r) (Y r) hp (frontSize r a fa) (frontSize r b fb)
      (frontProduct a b one zero c) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (top _ (lu _ le_rfl) (su _)) (top _ (lv _ le_rfl) (sv _)) (tests r le_rfl).2.1
    obtain ⟨hk,choices⟩ := prefix_bound (u r) (v r) k (lu _ le_rfl) (lv _ le_rfl)
      (su _) (sv _) pref modu near
    subst k
    apply short s r small rp bd width len h7 h8 old _ modu _ product
    · simpa only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] using choices
    · exact near
  · exact late s r k small (by omega) width len h7 h8 old pref modu product

end OMA.R_oeis_a401895_R1_H3_R3_H2_R1
