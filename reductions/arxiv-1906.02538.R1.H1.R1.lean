import OMAReductions.R_arxiv_1906_02538_R1

/-!
Large-prime obstructions for the squarefree Hejda–Kala classification

Credit: @Ixionnyu. This refines the squarefree reduction by @artnoage.

* Sort the coefficients and use three progression values to bound the first two.
* Classify all primes up to 29 by exact masks of represented values.
* For larger primes use reciprocity at the odd coefficient factors together
  with a determinant test at 2 to force divisibility by p.
* A covering argument for the first eight values forces the p-factor
  into the largest coefficient and bounds the second by 8p/9.
* The first thirteen values modulo 16 restrict the multiplier to 1, 2 or 3.

The remaining problems ask for holes in translates of binary representation
sets. No sufficiency of checking a finite initial segment is assumed.
-/

namespace OMA.R_arxiv_1906_02538_R1_H1_R1

open OMA.S_arxiv_1906_02538
open private listed permutations swap_first swap_last from OMAReductions.R_arxiv_1906_02538_R1

private theorem nat_rep {p l a b c : ℕ} (h : IsUniversal p l a b c) (n : ℕ) :
    ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 = p*n+l := by
  obtain ⟨x,y,z,eq⟩ := h n
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  apply Int.natCast_inj.mp
  push_cast
  simpa only [Int.natCast_natAbs,sq_abs] using eq

private theorem unary_gap (p a x y : ℕ) (hp : p.Prime) (hx : 0 < x)
    (h : a*y^2 = a*x^2+p) : x+y=p := by
  have lt : x < y := by
    by_contra! hle
    have hle' := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hle 2)
    have := hp.pos
    omega
  have fac : a * (y-x) * (x+y) = p := by
    have e : y^2 = x^2 + (y-x)*(x+y) := by
      have := Nat.sub_add_cancel lt.le
      nlinarith
    rw [e, mul_add, ← mul_assoc] at h
    omega
  have hd : x+y ∣ p := fac ▸ dvd_mul_left _ _
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · omega
  · exact he

theorem ordered_bounds {p l a b c : ℕ} (hp : p.Prime) (hl : 1 ≤ l) (hlp : l < p)
    (hab : a ≤ b) (hbc : b ≤ c) (hu : IsUniversal p l a b c) :
    a ≤ l ∧ b ≤ 2*p+l := by
  have min (u v : ℕ) (h : v ≠ 0) : u ≤ u*v^2 := by
    exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero h) _)
  obtain ⟨x₀,y₀,z₀,e₀⟩ := nat_rep hu 0
  simp only [mul_zero,zero_add] at e₀
  constructor
  · by_cases h : x₀ = 0
    · by_cases h' : y₀ = 0
      · by_cases h'' : z₀ = 0
        · simp [h,h',h''] at e₀; omega
        · have := min c z₀ h''; omega
      · have := min b y₀ h'; omega
    · have := min a x₀ h; omega
  · by_contra! hbig
    have unary (n : ℕ) (hn : n ≤ 2) : ∃ x : ℕ, 0 < x ∧ a*x^2 = p*n+l := by
      obtain ⟨x,y,z,eq⟩ := nat_rep hu n
      have := Nat.mul_le_mul_left p hn
      have ey : y = 0 := by
        by_contra ne
        have hmin := min b y ne
        omega
      have ez : z = 0 := by
        by_contra ne
        have hmin := min c z ne
        omega
      simp only [ey,ez,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at eq
      refine ⟨x,?_,eq⟩
      by_contra! h
      rw [show x=0 by omega] at eq
      simp at eq
      omega
    obtain ⟨x,hx,ex⟩ := unary 0 (by decide)
    obtain ⟨y,hy,ey⟩ := unary 1 (by decide)
    obtain ⟨z,_,ez⟩ := unary 2 (by decide)
    have hxy := unary_gap p a x y hp hx (by omega)
    have hyz := unary_gap p a y z hp hy (by omega)
    rw [show z=x by omega] at ez
    omega

-- Small primes. Shift a bit mask by each weighted square and take the union.
private def binaryTest (a b N : ℕ) : Bool :=
  (List.range ((N / b).sqrt + 1)).any fun v =>
    let r := N - b * v^2
    a * ((r / a).sqrt)^2 == r

/-- A missing binary value bounds the third coefficient. -/
private def firstMiss (p l a b : ℕ) : Option ℕ :=
  [0,1,2,3,4,5].find? fun x => !(binaryTest a b (p*x + l))

/-- Bit n records whether n is a sum of the preceding weighted squares.
Allowing a new square of weight k amounts to shifting by k*i² for each i. -/
private def spanMask (k M inBits : ℕ) : ℕ :=
  (List.range ((M / k).sqrt + 1)).foldr (fun i S => (inBits <<< (k*i^2)) ||| S) 0

private def queryMask (K p l : ℕ) : ℕ :=
  (List.range (K+1)).foldr (fun i S => ((1:ℕ) <<< (p*i+l)) ||| S) 0

private def maskMiss (K p l a b c : ℕ) : Bool :=
  let M := p*K + l
  let attained := spanMask c M (spanMask b M (spanMask a M 1))
  let wanted := queryMask K p l
  (attained &&& wanted) != wanted

/-- Most triples are eliminated by the short test. -/
private def passes (p l a b c : ℕ) : Bool :=
  maskMiss 11 p l a b c || maskMiss 134 p l a b c || decide ((p,l,a,b,c) ∈ table)

private def scan (p l a b : ℕ) : Bool :=
  match firstMiss p l a b with
  | none => false
  | some x =>
    (List.range' b (p*x + l + 1 - b)).all fun c => passes p l a b c

private def checkPrime (p : ℕ) : Bool :=
  (List.range' 1 (p-1)).all fun l =>
    (List.range' 1 l).all fun a =>
      (List.range' a (2*p + l + 1 - a)).all fun b => scan p l a b

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test2 : checkPrime 2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test3 : checkPrime 3 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test5 : checkPrime 5 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test7 : checkPrime 7 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test11 : checkPrime 11 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test13 : checkPrime 13 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test17 : checkPrime 17 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test19 : checkPrime 19 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test23 : checkPrime 23 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem test29 : checkPrime 29 = true := by decide +kernel

private theorem in_run {i m n : ℕ} (h : m ≤ i) (h' : i < m+n) :
    i ∈ List.range' m n :=
  List.mem_range'.mpr ⟨i-m, by omega, by omega⟩

private theorem coord_bound {t a N : ℕ} (ha : 0 < a) (h : a * t^2 ≤ N) :
    t ∈ List.range ((N / a).sqrt + 1) := by
  apply List.mem_range.mpr
  apply Nat.lt_succ_of_le
  exact Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le ha).mpr (by rwa [Nat.mul_comm]))

private theorem binary_ok {a b u v N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a*u^2 + b*v^2 = N) : binaryTest a b N = true := by
  refine List.any_eq_true.mpr ⟨v, coord_bound hb (by omega), ?_⟩
  have hr : N - b * v^2 = a * u^2 := by omega
  simp [hr, Nat.mul_div_cancel_left _ ha, Nat.sqrt_eq']

private theorem foldBits (f : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
    (xs.foldr (fun i S => f i ||| S) 0).testBit n = true ↔
      ∃ i ∈ xs, (f i).testBit n = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [Nat.testBit_or, ih]

private theorem span_ok {k M t R x : ℕ} (ht : t ∈ List.range ((M/k).sqrt + 1))
    (hx : R.testBit x = true) :
    (spanMask k M R).testBit (x + k*t^2) = true := by
  refine (foldBits (fun i => R <<< (k*i^2)) _ _).mpr ⟨t, ht, ?_⟩
  rw [Nat.testBit_shiftLeft]
  simp [hx]

private theorem mask_ok {p l a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : IsUniversal p l a b c) (K : ℕ) : maskMiss K p l a b c = false := by
  unfold maskMiss
  dsimp only
  apply bne_eq_false_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : (queryMask K p l).testBit i with
  | false => simp
  | true =>
    rw [Bool.and_true]
    obtain ⟨x, hx, hi⟩ :=
      (foldBits (fun j => (1:ℕ) <<< (p*j+l)) (List.range (K+1)) i).mp h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
    have hei : i = p*x + l := by omega
    obtain ⟨u,v,w,he⟩ := nat_rep hu x
    have hle : p*x + l ≤ p*K + l :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (List.mem_range.mp hx))) _
    rw [hei, ← he]
    apply span_ok (coord_bound hc (by omega))
    apply span_ok (coord_bound hb (by omega))
    have hz : (1:ℕ).testBit 0 = true := by decide
    simpa only [zero_add] using
      span_ok (coord_bound (N := p*K+l) (t := u) ha (by omega)) hz

private theorem scan_sound {p l a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : IsUniversal p l a b c) (hs : scan p l a b = true) :
    (p,l,a,b,c) ∈ table := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  unfold scan at hs
  cases hm : firstMiss p l a b with
  | none => simp [hm] at hs
  | some x =>
    have hmiss : (!binaryTest a b (p*x + l)) = true :=
      List.find?_some (p := fun i => !(binaryTest a b (p*i+l))) (l := [0,1,2,3,4,5]) hm
    have hc' : c ≤ p*x + l := by
      obtain ⟨u,v,w,h⟩ := nat_rep hu x
      by_cases hw : w = 0
      · simp only [hw, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
        simp [binary_ok ha hb h] at hmiss
      have hw' : 1 ≤ w^2 := Nat.one_le_pow 2 w (by omega)
      exact le_trans (Nat.le_mul_of_pos_right _ hw') (by omega)
    simp only [hm] at hs
    have hpass : passes p l a b c = true :=
      List.all_eq_true.mp hs c (in_run hbc (by omega))
    simpa only [passes, mask_ok ha hb hc hu, Bool.false_or, decide_eq_true_eq] using hpass

private theorem checkPrime_sound {p l a b c : ℕ} (hl : 1 ≤ l) (hlp : l < p)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hal : a ≤ l) (hb : b ≤ 2*p+l)
    (hu : IsUniversal p l a b c) (h : checkPrime p = true) : (p,l,a,b,c) ∈ table := by
  unfold checkPrime at h
  have h₁ := List.all_eq_true.mp h l (in_run hl (by omega))
  have h₂ := List.all_eq_true.mp h₁ a (in_run ha (by omega))
  exact scan_sound ha hab hbc hu (List.all_eq_true.mp h₂ b (in_run hab (by omega)))

private theorem checked_primes (p : ℕ) (hp : p.Prime) (hb : p ≤ 29) :
    checkPrime p = true := by
  have h : p ∈ ([2,3,5,7,11,13,17,19,23,29] : List ℕ) := by
    have hc : ∀ i : Fin 30, i.val.Prime → i.val ∈ ([2,3,5,7,11,13,17,19,23,29] : List ℕ) := by
      decide +kernel
    exact hc ⟨p, by omega⟩ hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact test2
  · exact test3
  · exact test5
  · exact test7
  · exact test11
  · exact test13
  · exact test17
  · exact test19
  · exact test23
  · exact test29

theorem small_table (p l a b c : ℕ) (hp : p.Prime) (hp' : p ≤ 29) (hl : 1 ≤ l)
    (hlp : l < p) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hal : a ≤ l) (hb : b ≤ 2*p+l)
    (hu : IsUniversal p l a b c) : (p,l,a,b,c) ∈ table :=
  checkPrime_sound hl hlp ha hab hbc hal hb hu (checked_primes p hp hp')

-- Local obstructions at the odd primes and at 2.

private theorem all_residues {p l a b c m : ℕ} [NeZero m]
    (hu : IsUniversal p l a b c) (hpm : Nat.Coprime p m) (t : ZMod m) :
    ∃ x y z : ℕ, (a : ZMod m)*x^2 + b*y^2 + c*z^2 = t := by
  let u := ZMod.unitOfCoprime p hpm
  let n : ZMod m := (↑u⁻¹ : ZMod m)*(t-l)
  obtain ⟨x,y,z,eq⟩ := nat_rep hu n.val
  refine ⟨x,y,z,?_⟩
  have hh := congrArg (fun r : ℕ => (r : ZMod m)) eq
  push_cast at hh
  rw [hh,ZMod.natCast_zmod_val]
  have uu : (p:ZMod m) = (u:ZMod m) := rfl
  unfold n
  rw [uu,← mul_assoc,Units.mul_inv,one_mul,sub_add_cancel]

private theorem no_common_prime {p l a b c q : ℕ} (hq : q.Prime) (ho : q ≠ 2)
    (hu : IsUniversal p l a b c) (hpm : Nat.Coprime p q) (ha : q ∣ a) : ¬q ∣ b := by
  intro hb
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have e (t : ZMod q) : ∃ z : ℕ, (c:ZMod q)*z^2 = t := by
    obtain ⟨x,y,z,eq⟩ := all_residues hu hpm t
    exact ⟨z,by simpa [(ZMod.natCast_eq_zero_iff a q).mpr ha,
        (ZMod.natCast_eq_zero_iff b q).mpr hb] using eq⟩
  have nz : (c:ZMod q) ≠ 0 := by
    obtain ⟨z,h⟩ := e 1
    intro he
    simp [he] at h
  obtain ⟨t,ht⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨z,h⟩ := e (c*t)
  exact ht ⟨z,by rw [← sq]; exact (mul_left_cancel₀ nz h).symm⟩

private theorem residue_sign {p l a b c A : ℕ} (hp : p.Prime) (hu : IsUniversal p l a b c)
    (hs : Squarefree a) (ha : A ∣ a) (ho : Odd A) (hn : ¬ p ∣ a) :
    jacobiSym (-((b:ℤ)*c)) A = 1 := by
  have pq (q : ℕ) (hq : q.Prime) (h : q ∣ A) : Nat.Coprime p q := by
    apply hp.coprime_iff_not_dvd.mpr
    exact fun hd => hn (hd.trans (h.trans ha))
  have odd (q : ℕ) (h : q ∣ A) : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)
  have hc : Nat.Coprime A (b*c) := by
    apply Nat.coprime_of_dvd
    intro q hq h he
    rcases hq.dvd_mul.mp he with hb | hc
    · exact no_common_prime hq (odd _ h) hu (pq _ hq h) (h.trans ha) hb
    have swap : IsUniversal p l a c b := by
      intro n
      obtain ⟨x,y,z,e⟩ := hu n
      exact ⟨x,z,y,by linarith⟩
    exact no_common_prime hq (odd _ h) swap (pq _ hq h) (h.trans ha) hc
  suffices hh : ¬jacobiSym (-((b:ℤ)*c)) A = -1 by
    apply Or.resolve_right _ hh
    apply jacobiSym.eq_one_or_neg_one
    simpa [Int.gcd, Int.natAbs_mul] using hc.symm.gcd_eq_one
  intro hneg
  obtain ⟨q,hq,hqa,hleg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hneg
  have : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨t,ht⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact odd _ hqa)
  obtain ⟨x,y,z,hr⟩ := all_residues hu ((pq _ hq hqa).pow_right 2)
      ((a : ZMod (q^2))*t.val)
  have d : (q:ℤ)^2 ∣ (a:ℤ)*x^2 + b*y^2 + c*z^2 - a*t.val := by
    have he := sub_eq_zero.mpr hr
    have h' : ((q^2:ℕ):ℤ) ∣ (a:ℤ)*x^2 + b*y^2 + c*z^2 - a*t.val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      exact he
    simpa using h'
  have qa : (q:ℤ) ∣ (a:ℤ) := by exact_mod_cast hqa.trans ha
  have d₁ := (dvd_pow_self (q:ℤ) (by decide : (2:ℕ) ≠ 0)).trans d
  have d₂ : (q:ℤ) ∣ ((b:ℤ)*y)^2 - -((b:ℤ)*c)*z^2 := by
    have hd := dvd_add (dvd_mul_of_dvd_right d₁ (b:ℤ))
      (dvd_mul_of_dvd_left qa ((b:ℤ)*(t.val - (x:ℤ)^2)))
    rw [show ((b:ℤ)*y)^2 - -((b:ℤ)*c)*z^2 = b*((a:ℤ)*x^2 + b*y^2 + c*z^2 - a*t.val) + a*(b*((t.val:ℤ) - (x:ℤ)^2)) by ring]
    exact hd
  obtain ⟨dy,dz⟩ := jacobiSym.prime_dvd_of_eq_neg_one hleg d₂
  have hy : (q:ℤ) ∣ (y:ℤ) := by
    have h : q ∣ b*y := by exact_mod_cast dy
    exact_mod_cast (hq.dvd_mul.mp h).resolve_left
      (no_common_prime hq (odd _ hqa) hu (pq _ hq hqa) (hqa.trans ha))
  have d₃ : (q:ℤ)^2 ∣ (a:ℤ)*((x:ℤ)^2 - t.val) := by
    have hd := dvd_sub (dvd_sub d (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) (b:ℤ)))
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dz 2) (c:ℤ))
    rw [show (a:ℤ)*((x:ℤ)^2 - t.val) = (a:ℤ)*x^2 + b*y^2 + c*z^2 - a*t.val - b*y^2 - c*z^2 by ring]
    exact hd
  obtain ⟨u,eu⟩ := hqa.trans ha
  have nu : ¬q ∣ u := fun h =>
    Nat.squarefree_iff_prime_squarefree.mp hs q hq
      (eu.symm ▸ Nat.mul_dvd_mul_left q h)
  rw [eu,Nat.cast_mul,pow_two,mul_assoc] at d₃
  have dv := (mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero : (q:ℤ) ≠ 0)).mp d₃
  have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
  push_cast at red
  rw [ZMod.natCast_zmod_val] at red
  have root := sub_eq_zero.mp ((mul_eq_zero.mp red).resolve_left
    (mt (ZMod.natCast_eq_zero_iff u q).mp nu))
  exact ht ⟨x,by rw [← sq]; exact root.symm⟩

private theorem odd_part (a : ℕ) (h : Squarefree a) :
    ∃ i e : ℕ, e ≤ 1 ∧ a = 2^e*(2*i+1) := by
  by_cases d : 2 ∣ a
  · obtain ⟨b,rfl⟩ := d
    have nd : ¬2 ∣ b := fun h' => Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two
        (Nat.mul_dvd_mul_left 2 h')
    refine ⟨b/2,1,by decide,?_⟩
    rw [pow_one]
    omega
  · refine ⟨a/2,0,by decide,?_⟩
    rw [pow_zero, one_mul]
    omega

private theorem factor_symbol (i j k f g : ℕ) :
    jacobiSym (-(((2^f*(2*j+1) : ℕ):ℤ) * ↑(2^g*(2*k+1) : ℕ))) (2*i+1) =
    ZMod.χ₄ (2*i+1) * ZMod.χ₈ (2*i+1)^(f+g) *
      jacobiSym ↑(2*j+1 : ℕ) (2*i+1) * jacobiSym ↑(2*k+1 : ℕ) (2*i+1) := by
  have hi : Odd (2*i+1) := ⟨i,rfl⟩
  rw [← neg_one_mul, Nat.cast_mul, Nat.cast_mul (2^g), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]
  simp only [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_neg_one hi, jacobiSym.at_two hi]
  push_cast
  ring

private theorem jacobi_pair (i j : ℕ) :
    jacobiSym ↑(2*i+1 : ℕ) (2*j+1) =
      (-1)^(i*j) * jacobiSym ↑(2*j+1 : ℕ) (2*i+1) := by
  rw [jacobiSym.quadratic_reciprocity (show Odd (2*i+1) from ⟨i,rfl⟩)
       (show Odd (2*j+1) from ⟨j,rfl⟩),
      show (2*i+1)/2=i by omega, show (2*j+1)/2=j by omega]

private theorem global_sign {p l i j k e f g : ℕ} (hp : p.Prime)
    (hu : IsUniversal p l (2^e*(2*i+1)) (2^f*(2*j+1)) (2^g*(2*k+1)))
    (ha : Squarefree (2^e*(2*i+1))) (hb : Squarefree (2^f*(2*j+1)))
    (hc : Squarefree (2^g*(2*k+1)))
    (na : ¬p ∣ 2^e*(2*i+1)) (nb : ¬p ∣ 2^f*(2*j+1)) (nc : ¬p ∣ 2^g*(2*k+1)) :
    ZMod.χ₄ (2*i+1) * ZMod.χ₄ (2*j+1) * ZMod.χ₄ (2*k+1) *
      ZMod.χ₈ (2*i+1)^(f+g) * ZMod.χ₈ (2*j+1)^(g+e) * ZMod.χ₈ (2*k+1)^(e+f) *
      (-1:ℤ)^(i*j+j*k+k*i) ≠ -1 := by
  have cyc {a b c : ℕ} (h : IsUniversal p l a b c) : IsUniversal p l b c a := by
    intro n
    obtain ⟨x,y,z,eq⟩ := h n
    exact ⟨y,z,x,by linarith⟩
  have h₁ := residue_sign hp hu ha (dvd_mul_left _ _) (show Odd (2*i+1) from ⟨i,rfl⟩) na
  have h₂ := residue_sign hp (cyc hu) hb (dvd_mul_left _ _) (show Odd (2*j+1) from ⟨j,rfl⟩) nb
  have h₃ := residue_sign hp (cyc (cyc hu)) hc (dvd_mul_left _ _) (show Odd (2*k+1) from ⟨k,rfl⟩) nc
  rw [factor_symbol, jacobi_pair k i] at h₁
  rw [factor_symbol, jacobi_pair i j] at h₂
  rw [factor_symbol, jacobi_pair j k] at h₃
  intro hneg
  let d := jacobiSym ↑(2*j+1 : ℕ) (2*i+1) * jacobiSym ↑(2*k+1 : ℕ) (2*j+1) *
    jacobiSym ↑(2*i+1 : ℕ) (2*k+1)
  have heq : (1:ℤ) = -1*d^2 := by
    calc
      1 = (1:ℤ)*1*1 := by norm_num
      _ = -1*d^2 := by
        conv_lhs => lhs; lhs; rw [← h₁]
        conv_lhs => lhs; rhs; rw [← h₂]
        conv_lhs => rhs; rw [← h₃]
        conv_rhs => lhs; rw [← hneg]
        unfold d
        rw [pow_add (-1:ℤ),pow_add (-1:ℤ)]
        ring
  nlinarith [sq_nonneg d]

-- If the sign were positive, the negative squarefree part of the determinant
-- (up to an odd square) would be missing. Each square modulo 16 is 0, 1, 4 or 9.
set_option maxHeartbeats 1500000 in
private theorem sign16_cases :
    ∀ i j k : Fin 4, ∀ e f g : Fin 2,
      ZMod.χ₄ (2*i.val+1) * ZMod.χ₄ (2*j.val+1) * ZMod.χ₄ (2*k.val+1) *
        ZMod.χ₈ (2*i.val+1)^(f.val+g.val) * ZMod.χ₈ (2*j.val+1)^(g.val+e.val) *
        ZMod.χ₈ (2*k.val+1)^(e.val+f.val) *
        (-1:ℤ)^(i.val*j.val+j.val*k.val+k.val*i.val) = -1 ∨
      ∀ x y z : Fin 4,
        (2^e.val*(2*i.val+1)*x.val^2 + 2^f.val*(2*j.val+1)*y.val^2 +
          2^g.val*(2*k.val+1)*z.val^2 +
          2^((e.val+f.val+g.val)%2)*(2*i.val+1)*(2*j.val+1)*(2*k.val+1)) % 16 ≠ 0 := by
  decide +kernel

-- Replacing an odd coefficient by its reduction modulo 8 preserves its
-- square multiples modulo 16. The two odd square residues may interchange.
private theorem square16 (i x : ℕ) :
    ∃ r : Fin 4, ((2*i+1 : ℕ) : ZMod 16) * (x : ZMod 16)^2 =
      ((2*(i%4)+1 : ℕ) : ZMod 16) * (r.val : ZMod 16)^2 := by
  have tab : ∀ a : Fin 8, ∀ b : Fin 16, ∃ r : Fin 4,
      ((2*a.val+1 : ℕ) : ZMod 16) * (b.val : ZMod 16)^2 =
        ((2*(a.val%4)+1 : ℕ) : ZMod 16) * (r.val : ZMod 16)^2 := by decide +kernel
  have h := tab ⟨i%8, by omega⟩ ⟨x%16, by omega⟩
  dsimp only at h
  rw [ZMod.natCast_mod, show i%8%4 = i%4 by omega,
    show ((2*(i%8)+1 : ℕ) : ZMod 16) = ((2*i+1 : ℕ) : ZMod 16) by
      rw [ZMod.natCast_eq_natCast_iff']; omega] at h
  exact h

private theorem sign16 (i j k e f g : ℕ)
    (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (h : ∀ t : ZMod 16, ∃ x y z : ℕ,
      (↑(2^e*(2*i+1) : ℕ) : ZMod 16)*x^2 + ↑(2^f*(2*j+1) : ℕ)*y^2 +
        ↑(2^g*(2*k+1) : ℕ)*z^2 = t) :
    ZMod.χ₄ (2*i+1) * ZMod.χ₄ (2*j+1) * ZMod.χ₄ (2*k+1) *
      ZMod.χ₈ (2*i+1)^(f+g) * ZMod.χ₈ (2*j+1)^(g+e) *
      ZMod.χ₈ (2*k+1)^(e+f) * (-1:ℤ)^(i*j+j*k+k*i) = -1 := by
  have cases16 := sign16_cases ⟨i%4, by omega⟩ ⟨j%4, by omega⟩ ⟨k%4, by omega⟩
    ⟨e, by omega⟩ ⟨f, by omega⟩ ⟨g, by omega⟩
  dsimp only at cases16
  rcases cases16 with good | bad
  · have c4 (a : ℕ) : 2*(a : ZMod 4)+1 = 2*((a%4 : ℕ) : ZMod 4)+1 := by
      rw [ZMod.natCast_mod]
    have c8 (a : ℕ) : 2*(a : ZMod 8)+1 = 2*((a%4 : ℕ) : ZMod 8)+1 := by
      have hh : ((2*a+1 : ℕ) : ZMod 8) = ((2*(a%4)+1 : ℕ) : ZMod 8) := by
        rw [ZMod.natCast_eq_natCast_iff']; omega
      push_cast at hh
      exact hh
    have r (a : ℕ) : a ≡ a%4 [MOD 2] := by change a%2 = a%4%2; omega
    have parity := (((r i).mul (r j)).add ((r j).mul (r k))).add ((r k).mul (r i))
    have s : (-1:ℤ)^(i*j+j*k+k*i) =
        (-1:ℤ)^((i%4)*(j%4)+(j%4)*(k%4)+(k%4)*(i%4)) := by
      apply neg_one_pow_congr
      rw [Nat.even_iff, Nat.even_iff, parity]
    rw [c4 i, c4 j, c4 k, c8 i, c8 j, c8 k, s]
    exact good
  · let d := 2^((e+f+g)%2)*(2*(i%4)+1)*(2*(j%4)+1)*(2*(k%4)+1)
    obtain ⟨x,y,z,eq⟩ := h (-(d : ZMod 16))
    obtain ⟨u,hu⟩ := square16 i x
    obtain ⟨v,hv⟩ := square16 j y
    obtain ⟨w,hw⟩ := square16 k z
    exfalso
    apply bad u v w
    change (_ + d)%16 = 0
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    push_cast at hu hv hw eq ⊢
    rw [mul_assoc, mul_assoc (2^f : ZMod 16), mul_assoc (2^g : ZMod 16), hu, hv, hw] at eq
    rw [mul_assoc, mul_assoc (2^f : ZMod 16), mul_assoc (2^g : ZMod 16), eq, neg_add_cancel]

-- All residues away from p have to be represented. At odd factors
-- of the coefficients this determines the three Jacobi symbols.
-- Reciprocity contradicts the local determinant test at 2 unless
-- p itself divides a coefficient.
private theorem divides_one {p l a b c : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c)
    (hu : IsUniversal p l a b c) (na : ¬p ∣ a) : p ∣ b ∨ p ∣ c := by
  by_contra! h
  obtain ⟨nb,nc⟩ := h
  obtain ⟨i,e,he,rfl⟩ := odd_part a ha
  obtain ⟨j,f,hf,rfl⟩ := odd_part b hb
  obtain ⟨k,g,hg,rfl⟩ := odd_part c hc
  apply global_sign hp hu ha hb hc na nb nc
  apply sign16 i j k e f g he hf hg
  have cop : p.Coprime 16 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 16) hd
    omega
  exact all_residues hu cop

private theorem no_two_even {p l a b c : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (sa : Squarefree a) (sb : Squarefree b)
    (hu : IsUniversal p l a b c) (da : 2 ∣ a) (db : 2 ∣ b) : False := by
  have na4 := Nat.squarefree_iff_prime_squarefree.mp sa 2 Nat.prime_two
  have nb4 := Nat.squarefree_iff_prime_squarefree.mp sb 2 Nat.prime_two
  have t : ∀ i j k : Fin 8, i.val%4=2 → j.val%4=2 → ∃ r : Fin 8, ∀ x y z : Fin 4,
      (i.val*x.val^2+j.val*y.val^2+k.val*z.val^2)%8 ≠ r.val := by decide +kernel
  obtain ⟨r,hr⟩ := t ⟨a%8,by omega⟩ ⟨b%8,by omega⟩ ⟨c%8,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have cop : p.Coprime 8 := hp.coprime_iff_not_dvd.mpr fun h =>
    (by have := Nat.le_of_dvd (by decide : 0 < 8) h; omega)
  obtain ⟨u,v,w,eq⟩ := all_residues hu cop r.val
  have sq8 (x : ℕ) : ((x%4:ℕ) : ZMod 8)^2 = (x:ZMod 8)^2 := by
    have e : ∀ i : Fin 8, ((i.val%4:ℕ) : ZMod 8)^2 = (i.val:ZMod 8)^2 := by decide
    have h := e ⟨x%8,by omega⟩
    dsimp only at h
    rwa [show x%8%4=x%4 by omega, ZMod.natCast_mod] at h
  apply hr ⟨u%4,by omega⟩ ⟨v%4,by omega⟩ ⟨w%4,by omega⟩
  have h : ((a%8*(u%4)^2+b%8*(v%4)^2+c%8*(w%4)^2 : ℕ): ZMod 8) = r.val := by
    push_cast
    simp only [ZMod.natCast_mod,sq8]
    exact eq
  have := (ZMod.natCast_eq_natCast_iff' _ _ 8).mp h
  rwa [Nat.mod_eq_of_lt r.isLt] at this

private theorem form_coprime {p l a b c : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (sa : Squarefree a) (sb : Squarefree b)
    (hu : IsUniversal p l a b c) (na : ¬ p ∣ a) : Nat.Coprime a b := by
  apply Nat.coprime_of_dvd
  intro q hq hqa hqb
  by_cases h : q = 2
  · subst q
    exact no_two_even hp hp31 sa sb hu hqa hqb
  exact no_common_prime hq h hu (hp.coprime_iff_not_dvd.mpr fun h' => na (h'.trans hqa)) hqa hqb

-- The first eight values cannot all be obtained from three translates of
-- the scaled squares. Only 0, 1 and 4 can contribute in this range.
private theorem translates (d s t u : ℕ) (hd : 1 ≤ d)
    (hs : s ≤ 7) (ht : t ≤ 7) (hu : u ≤ 7)
    (h : ∀ n : ℕ, n ≤ 7 → ∃ v : ℕ, (v=s ∨ v=t ∨ v=u) ∧
      (n = v ∨ n = v+d ∨ n = v+4*d)) : False := by
  have cert : ∀ S T U D : Fin 8, ∃ n : Fin 8, ∀ v : Fin 8, v=S ∨ v=T ∨ v=U →
      ¬((n:ℕ) = v ∨ (n:ℕ) = v + ((D:ℕ)+1) ∨ (n:ℕ) = v + 4*((D:ℕ)+1)) := by
    decide +kernel
  obtain ⟨n,hn⟩ := cert ⟨s,by omega⟩ ⟨t,by omega⟩ ⟨u,by omega⟩ ⟨min (d-1) 7,by omega⟩
  obtain ⟨v,hv,he⟩ := h n (by omega)
  have hv7 : v < 8 := by omega
  apply hn ⟨v,hv7⟩
  · simp only [Fin.mk.injEq]; exact hv
  · simp only
    omega

private theorem close_roots {p a x y : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (ha : 1 ≤ a) (hap : a < p) (hx : x^2 < 8*p) (hy : y^2 < 8*p)
    (he : (a:ZMod p)*x^2 = a*y^2) : x = y := by
  have bound (z : ℕ) (h : z^2 < 8*p) : 2*z < p := by
    by_cases ep : p = 31
    · subst p
      by_contra! h'
      have : 16 ≤ z := by omega
      nlinarith
    · have h32 : 32 ≤ p := by omega
      by_contra! h'
      nlinarith
  have bx := bound x hx
  have by' := bound y hy
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have nz : (a:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hap.not_ge (Nat.le_of_dvd ha h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ nz he) with h | h
  · exact ((ZMod.natCast_eq_natCast_iff x y p).mp h).eq_of_lt_of_lt (by omega) (by omega)
  · have hx' : ((x+y:ℕ) : ZMod p) = 0 := by rw [Nat.cast_add,h,neg_add_cancel]
    have di := (ZMod.natCast_eq_zero_iff (x+y) p).mp hx'
    by_cases hz : x+y = 0
    · omega
    · have := Nat.le_of_dvd (by omega : 0 < x+y) di
      omega

private theorem no_three {p l a b c : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (hlp : l < p) (ha : 1 ≤ a) (hap : a < p) (hb : p ≤ b) (hc : 8*p ≤ 9*c)
    (hu : IsUniversal p l a b c) (hdv : p ∣ b) : False := by
  obtain ⟨d,rfl⟩ := hdv
  have hd : 1 ≤ d := by
    by_contra! h
    rw [show d=0 by omega, mul_zero] at hb
    omega
  let R (z n : ℕ) := n ≤ 7 ∧ ∃ x : ℕ, a*x^2+c*z^2 = p*n+l
  have unique {z m n : ℕ} (hm : R z m) (hn : R z n) : m = n := by
    obtain ⟨hm,x,ex⟩ := hm
    obtain ⟨hn,y,ey⟩ := hn
    have bd (u i : ℕ) (hi : i ≤ 7) (h : a*u^2+c*z^2 = p*i+l) : u^2 < 8*p := by
      have := Nat.mul_le_mul_right (u^2) ha
      have := Nat.mul_le_mul_left p hi
      omega
    have eq : x = y := by
      apply close_roots hp hp31 ha hap (bd x m hm ex) (bd y n hn ey)
      have modp (v i : ℕ) (h : a*v^2+c*z^2 = p*i+l) :
          (a:ZMod p)*v^2+c*z^2 = l := by
        have h' := congrArg (fun r : ℕ => (r:ZMod p)) h
        push_cast at h'
        simpa using h'
      exact add_right_cancel ((modp _ _ ex).trans (modp _ _ ey).symm)
    subst y
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  classical
  let r (z : ℕ) := if h : ∃ n : ℕ, R z n then h.choose else 0
  have small (z : ℕ) : r z ≤ 7 := by
    unfold r
    split
    · rename_i h; exact h.choose_spec.1
    · decide
  apply translates d (r 0) (r 1) (r 2) hd (small _) (small _) (small _)
  intro n hn
  obtain ⟨x,y,z,eq⟩ := nat_rep hu n
  have hupp : p*n + l < 8*p := by
    have := Nat.mul_le_mul_left p hn
    omega
  have hz : z = 0 ∨ z = 1 ∨ z = 2 := by
    by_contra! h
    have h3 : 3 ≤ z := by omega
    have := Nat.mul_le_mul_left c (show 9 ≤ z^2 by nlinarith)
    omega
  have hy : y = 0 ∨ y = 1 ∨ y = 2 := by
    by_contra! h
    have h3 : 3 ≤ y := by omega
    have := Nat.mul_le_mul_left (p*d) (show 9 ≤ y^2 by nlinarith)
    omega
  have hdy : d*y^2 ≤ n := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show n+1 ≤ d*y^2 from h)
    rw [Nat.mul_succ,← mul_assoc p d] at this
    omega
  have hr : R z (n-d*y^2) := by
    refine ⟨by omega,x,?_⟩
    have hn' := Nat.mul_le_mul_left p hdy
    rw [← mul_assoc p d] at hn'
    rw [Nat.mul_sub,← mul_assoc p d]
    omega
  have er : r z = n-d*y^2 := by
    have hr' : ∃ n, R z n := ⟨_,hr⟩
    unfold r
    rw [dif_pos hr']
    exact unique hr'.choose_spec hr
  refine ⟨r z,?_,?_⟩
  · rcases hz with rfl|rfl|rfl <;> simp
  · rw [er]
    rcases hy with rfl|rfl|rfl <;> norm_num at hdy ⊢ <;> omega

-- Divide the equation by p modulo 16. The first six indices cannot
-- all come from the binary form. If d = 5, up to index 12 the only
-- possible shifts are 0 and 5, and these still miss an index.
set_option maxHeartbeats 6000000 in
private theorem shift_test :
    ∀ A B L : Fin 16,
      (∃ n : Fin 6, ∀ x y : Fin 4,
        (A.val*x.val^2 + B.val*y.val^2)%16 ≠ (n.val+L.val)%16) ∧
      (∃ n : Fin 13, ∀ x y : Fin 4,
        (A.val*x.val^2 + B.val*y.val^2)%16 ≠ (n.val+L.val)%16 ∧
        (5 ≤ n.val → (A.val*x.val^2 + B.val*y.val^2+5)%16 ≠ (n.val+L.val)%16)) := by
  decide +kernel

private theorem scale_options {p l a b d : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p) (hlp : l < p)
    (hu : IsUniversal p l a b (p*d)) (hs : Squarefree (p*d)) :
    d=1 ∨ d=2 ∨ d=3 := by
  have cop : p.Coprime 16 := hp.coprime_iff_not_dvd.mpr fun h =>
    (by have := Nat.le_of_dvd (by decide : 0 < 16) h; omega)
  let u := ZMod.unitOfCoprime p cop
  let V (t : ℕ) := (↑u⁻¹ : ZMod 16)*t
  have red (n : ℕ) : ∃ x y : Fin 4, ∃ z : ℕ, d*z^2 ≤ n ∧
      ((V a).val*x.val^2+(V b).val*y.val^2+d*z^2)%16 = (n+(V l).val)%16 := by
    obtain ⟨i,j,z,eq⟩ := nat_rep hu n
    have bd : d*z^2 ≤ n := by
      by_contra! h
      have := Nat.mul_le_mul_left p (show n+1 ≤ d*z^2 from h)
      rw [Nat.mul_succ,← mul_assoc p d] at this
      omega
    obtain ⟨x,hx⟩ := square16 0 i
    obtain ⟨y,hy⟩ := square16 0 j
    norm_num at hx hy
    refine ⟨x,y,z,bd,?_⟩
    rw [← ZMod.natCast_eq_natCast_iff' _ _ 16]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← hx,← hy]
    have h := congrArg (fun r : ℕ => (r:ZMod 16)) eq
    push_cast at h
    have ui : (↑u⁻¹:ZMod 16)*p = 1 := Units.inv_mul u
    unfold V
    linear_combination (↑u⁻¹:ZMod 16)*h + ((n:ZMod 16)-d*z^2)*ui
  obtain ⟨⟨r,hr⟩,⟨s,h's⟩⟩ :=
    shift_test ⟨_,(V a).val_lt⟩ ⟨_,(V b).val_lt⟩ ⟨_,(V l).val_lt⟩
  have hd : d ≤ 5 := by
    by_contra! h
    obtain ⟨x,y,z,hz,e⟩ := red r
    have ez : z=0 := by
      by_contra ne
      have := Nat.le_mul_of_pos_right d (pow_pos (Nat.pos_of_ne_zero ne) 2)
      omega
    apply hr x y
    simpa [ez] using e
  have nd : d ≠ 5 := by
    intro ed
    obtain ⟨x,y,z,hz,e⟩ := red s
    rw [ed] at hz e
    have ez : z=0 ∨ z=1 := by
      by_contra! h
      have h2 : 2 ≤ z := by omega
      have : 4 ≤ z^2 := by nlinarith
      omega
    rcases ez with rfl|rfl
    · apply (h's x y).1; simpa using e
    · apply (h's x y).2 (by norm_num at hz; exact hz)
      simpa using e
  have nd4 : ¬ 2*2 ∣ d := by
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two (h.trans (dvd_mul_left _ _))
  omega

private theorem no_hole {p l a b d : ℕ} (hlp : l < p)
    (hu : IsUniversal p l a b (p*d)) : ¬ (∃ n : ℕ, ∀ z : ℕ, d*z^2 ≤ n → ∀ x y : ℕ, a*x^2+b*y^2 ≠ p*(n-d*z^2)+l) := by
  rintro ⟨n,h⟩
  obtain ⟨x,y,z,eq⟩ := nat_rep hu n
  have hd : d*z^2 ≤ n := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show n+1 ≤ d*z^2 from h)
    rw [Nat.mul_succ,← mul_assoc p d] at this
    omega
  apply h z hd x y
  have hn := Nat.mul_le_mul_left p hd
  rw [← mul_assoc] at hn
  rw [Nat.mul_sub,← mul_assoc p d]
  omega

/-- Unit multiplier. The only possible exception is the row at p = 101. -/
def H1 : Prop :=
  ∀ p l a b : ℕ, p.Prime → 31 ≤ p → 1 ≤ l → l < p → 1 ≤ a → a ≤ l → a ≤ b → 9*b < 8*p →
    Squarefree a → Squarefree b → Squarefree p →
    Nat.Coprime a b → Nat.Coprime a p → Nat.Coprime b p →
    (∀ i : ℕ, i ≤ 134 → ∃ x y z : ℕ, a*x^2+b*y^2+p*z^2 = p*i+l) →
    (p,l,a,b) ≠ (101,98,1,2) →
    ∃ n : ℕ, ∀ z : ℕ, z^2 ≤ n → ∀ x y : ℕ, a*x^2+b*y^2 ≠ p*(n-z^2)+l

/-- For shifts by twice or three times a square there should always be a gap. -/
def H2 : Prop :=
  ∀ p l a b d : ℕ, p.Prime → 31 ≤ p → 1 ≤ l → l < p → 1 ≤ a → a ≤ l → a ≤ b → 9*b < 8*p →
    Squarefree a → Squarefree b → Squarefree (p*d) →
    Nat.Coprime a b → Nat.Coprime a (p*d) → Nat.Coprime b (p*d) →
    (∀ i : ℕ, i ≤ 134 → ∃ x y z : ℕ, a*x^2+b*y^2+(p*d)*z^2 = p*i+l) →
    (d=2 ∨ d=3) →
    ∃ n : ℕ, ∀ z : ℕ, d*z^2 ≤ n → ∀ x y : ℕ, a*x^2+b*y^2 ≠ p*(n-d*z^2)+l

theorem main : H1 → H2 → OMA.R_arxiv_1906_02538_R1.H1 := by
  intro single multiple p l a b c hp hl hlp
  have sorted {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
      (sa : Squarefree a) (sb : Squarefree b) (sc : Squarefree c)
      (hu : IsUniversal p l a b c) : (p,l,a,b,c) ∈ table := by
    have ha := Nat.pos_of_ne_zero sa.ne_zero
    have hb := Nat.pos_of_ne_zero sb.ne_zero
    have hc := Nat.pos_of_ne_zero sc.ne_zero
    obtain ⟨hal,hbu⟩ := ordered_bounds hp hl hlp hab hbc hu
    by_cases small : p ≤ 29
    · exact small_table p l a b c hp small hl hlp ha hab hbc hal hbu hu
    have hp31 : 31 ≤ p := by
      have ne : p ≠ 30 := by rintro rfl; norm_num at hp
      omega
    have na : ¬p ∣ a := fun h => (by have := Nat.le_of_dvd ha h; omega)
    have nb : ¬p ∣ b := by
      intro div
      have := Nat.le_of_dvd hb div
      exact no_three hp hp31 hlp ha (by omega) this (by omega) hu div
    have dc := (divides_one hp hp31 sa sb sc hu na).resolve_left nb
    have bsize : 9*b < 8*p := by
      by_contra! he
      exact no_three hp hp31 hlp ha (by omega) (Nat.le_of_dvd hc dc) he (swap_last hu) dc
    obtain ⟨d,rfl⟩ := dc
    have h₁ := form_coprime hp hp31 sa sb hu na
    have h₂ := form_coprime hp hp31 sa sc (swap_last hu) na
    have h₃ := form_coprime hp hp31 sb sc (swap_last (swap_first hu)) nb
    have initial (i : ℕ) (_hi : i ≤ 134) := nat_rep hu i
    rcases scale_options hp hp31 hlp hu sc with h | h
    · subst d
      have e : (p,l,a,b) = (101,98,1,2) := by
        by_contra ne
        have gap := single p l a b hp hp31 hl hlp ha hal hab bsize sa sb
          (by simpa using sc) h₁ (by simpa using h₂) (by simpa using h₃)
          (by simpa using initial) ne
        exact no_hole hlp hu (by simpa using gap)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      decide
    · exact (no_hole hlp hu (multiple p l a b d hp hp31 hl hlp ha hal hab bsize
        sa sb sc h₁ h₂ h₃ initial h)).elim
  intro sa sb sc hu
  rcases le_total a b with hab|hba
  · rcases le_total b c with hbc|hcb
    · exact ⟨a,b,c,sorted hab hbc sa sb sc hu,by simp [permutations]⟩
    rcases le_total a c with hac|hca
    · exact ⟨a,c,b,sorted hac hcb sa sc sb (swap_last hu),by simp [permutations]⟩
    · exact ⟨c,a,b,sorted hca hab sc sa sb (swap_first (swap_last hu)),by simp [permutations]⟩
  · rcases le_total a c with hac|hca
    · exact ⟨b,a,c,sorted hba hac sb sa sc (swap_first hu),by simp [permutations]⟩
    rcases le_total b c with hbc|hcb
    · exact ⟨b,c,a,sorted hbc hca sb sc sa (swap_last (swap_first hu)),by simp [permutations]⟩
    · exact ⟨c,b,a,sorted hcb hba sc sb sa (swap_first (swap_last (swap_first hu))),
          by simp [permutations]⟩

end OMA.R_arxiv_1906_02538_R1_H1_R1
