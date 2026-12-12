import OMAReductions.R_mo_144208_R1_H4_R1_H2_R1
import Mathlib

/-!
For the first powers on the left, the binary valuation fixes n+3 relative
to b, and a second-order congruence fixes the next binary digits. At three
the first-order comparison detects the exceptional class 4 modulo 9. In
the other classes b grows with the 3-adic order of n-1 or n+2. Both
remaining tests have a finite range for n at each b.
-/

namespace OMA.R_mo_144208_R1_H4_R1_H2_R1_H1_R1

/-- The exceptional class modulo nine gives an extra power of three in c+3b. -/
def H1 : Prop :=
  ∀ b c n s q m : ℕ, 24 ≤ b → b < c → 3*b < 2*c → c+2 ≤ 2*b →
    Odd c → 2 ≤ s → Odd q → Odd m → b=2^s*q → n+3=2^(s+2)*m →
    n%144=13 → n^(2*b-c-1) < 2^b →
    (let X := (2:ℤ)^(s+1)
     X^2 ∣ 3^b-1-X*m*(5*(b:ℤ)*3^(b-1)-2*c)) →
    padicValNat 3 c = padicValNat 3 b + 1 →
    3^(padicValNat 3 b + 3) ∣ c+3*b →
    (∀ k : ℕ, 3^k ∣ n-1 ∨ 3^k ∣ n+2 →
      (3:ℤ)^(padicValNat 3 b+k+1) ∣ 2*(c:ℤ)-3*b ∧
      2*3^(padicValNat 3 b+k+1) ≤ b-6) →
    (∑ k ∈ Finset.Icc 1 n, k)^b ≠ ∑ k ∈ Finset.Icc 1 n, k^c

/-- For the other residues the size bound on b increases with the order at n−1 or n+2. -/
def H2 : Prop :=
  ∀ b c n s q m : ℕ, 60 ≤ b → b < c → 3*b < 2*c → c+2 ≤ 2*b →
    Odd c → 2 ≤ s → Odd q → Odd m → b=2^s*q → n+3=2^(s+2)*m →
    (n%144=61 ∨ n%144=109) → n^(2*b-c-1) < 2^b →
    (let X := (2:ℤ)^(s+1)
     X^2 ∣ 3^b-1-X*m*(5*(b:ℤ)*3^(b-1)-2*c)) →
    padicValNat 3 c = padicValNat 3 b + 1 →
    3^(padicValNat 3 b + 2) ∣ c+3*b →
    (∀ k : ℕ, 3^k ∣ n-1 ∨ 3^k ∣ n+2 →
      (3:ℤ)^(padicValNat 3 b+k+1) ∣ 2*(c:ℤ)-3*b ∧
      2*3^(padicValNat 3 b+k+1) ≤ b-6) →
    (∑ k ∈ Finset.Icc 1 n, k)^b ≠ ∑ k ∈ Finset.Icc 1 n, k^c

section Arithmetic

open Finset
open OMA.R_mo_144208_R1_H4_R1 (icc_eq_P sum_one decomp8 F3 P_succ)
open OMA.R_mo_144208_R1_H4_R1_H2_R1 (fsg_pow)

private lemma power_expand (x d : ℤ) (c : ℕ) :
    ∃ q : ℤ, (x+d)^c = x^c + (c:ℤ)*x^(c-1)*d + d^2*q := by
  induction c with
  | zero => exact ⟨0, by simp⟩
  | succ c ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q*(x+d)+(c:ℤ)*x^(c-1), ?_⟩
    rw [pow_succ, hq, Nat.cast_succ, Nat.add_sub_cancel]
    cases c with
    | zero => simp; ring
    | succ k =>
      rw [Nat.add_sub_cancel]
      simp only [pow_succ x]
      ring

/-- Comparison with the number of odd summands modulo eight. -/
private lemma even_power_count (c : ℕ) (hc : 3 ≤ c) (he : Even c) (d : ℕ) :
    (∑ k ∈ Icc 1 (2*d+1), (k : ZMod 8)^c) = d+1 := by
  have oddpow (j : ℕ) : ((2 : ZMod 8)*j+1)^c = 1 := by
    obtain ⟨a,ha⟩ := he
    rw [ha,← two_mul,pow_mul]
    have h : ∀ x : ZMod 8, (2*x+1)^2=1 := by decide
    rw [h,one_pow]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1)+1 = 2*d+1+1+1 by omega, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega),ih]
    rw [show 2*d+1+1 = 2*(d+1) by omega]
    push_cast
    have hz : (2:ZMod 8)^c = 0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hc
      rw [hk,pow_add,show (2 : ZMod 8)^3 = 0 by decide,zero_mul]
    rw [mul_pow,hz,zero_mul,add_zero]
    have h := oddpow (d+1)
    push_cast at h
    rw [h]

private lemma tri_residue (n : ℕ) (hn : n%8=5) :
    ∃ k : ℕ, n=8*k+5 ∧ (∑ j ∈ Icc 1 n, (j:ZMod 8))=4*k+7 := by
  obtain ⟨k,hk⟩ : ∃ k, n=8*k+5 := ⟨n/8,by omega⟩
  refine ⟨k,hk,?_⟩
  have h := sum_one n
  simp only [pow_one] at h
  have t : (∑ j ∈ Icc 1 n, j) = 32*k^2+44*k+15 := by
    rw [hk] at h ⊢
    nlinarith
  have hz := congrArg (fun x : ℕ => (x:ZMod 8)) t
  push_cast at hz
  rw [hz]
  exact (show ∀ x : ZMod 8, 32*x^2+44*x+15=4*x+7 by decide) _

private lemma odd_exponent {b c n : ℕ} (hc : 3 ≤ c) (hn : n%8=5)
    (he : (∑ k ∈ Icc 1 n, k)^b = ∑ k ∈ Icc 1 n, k^c) : Odd c := by
  rcases Nat.even_or_odd c with ec|oc
  · obtain ⟨k,hk,t⟩ := tri_residue n hn
    have h := congrArg (fun x : ℕ => (x:ZMod 8)) he
    push_cast at h
    rw [t,show n = 2*(4*k+2)+1 by omega,even_power_count c hc ec] at h
    push_cast at h
    have hh : ∀ x : ZMod 8, (4*x+7)^2=1 ∧ 4*x+7≠4*x+2+1 ∧ 1≠4*x+2+1 := by decide
    obtain ⟨sq,ne,no⟩ := hh k
    rcases Nat.even_or_odd b with ⟨v,hv⟩|⟨v,hv⟩
    · rw [hv,← two_mul,pow_mul,sq,one_pow] at h
      exact False.elim (no h)
    · rw [hv,pow_succ,pow_mul,sq,one_pow,one_mul] at h
      exact False.elim (ne h)
  exact oc

/-- At odd exponent, the first nonzero correction to 1 from the last
odd summand has exact order i+3. Keep the 2^c term separate. -/
private lemma odd_sum_expansion {i m n c : ℕ} (hn : n+3=2^(i+3)*m)
    (hm : Odd m) (hc : Odd c) (hc3 : 3 ≤ c) :
    ∃ u v : ℤ, Odd u ∧ ((∑ k ∈ Icc 1 n, k^c : ℕ):ℤ) =
      1+2^(i+3)*u+2^c*v := by
  rw [icc_eq_P c n (by omega)]
  obtain ⟨w,hw⟩ := F3 i c m hc hc3
  rw [← hn] at hw
  change (∑ k ∈ range (n+1+1+1+1), (k:ℤ)^c) = _ at hw
  rw [P_succ,P_succ,P_succ] at hw
  push_cast at hw
  let M := (2:ℤ)^(i+3)*m
  have hz : (n:ℤ)+3=M := by unfold M; exact_mod_cast hn
  have h₁ : (n:ℤ)+1=2*(2^(i+2)*(m:ℤ)-1) := by unfold M at hz; linear_combination hz
  have h₂ : (n:ℤ)+2= -1+M := by linear_combination hz
  have h₃ : (n:ℤ)+3= 2*(2^(i+2)*(m:ℤ)) := by unfold M at hz; linear_combination hz
  obtain ⟨d,hd⟩ := power_expand (-1) M c
  have ep : Even (c-1) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp hc; omega
  rw [hc.neg_one_pow,ep.neg_one_pow] at hd
  rw [h₁,h₂,h₃,hd,mul_pow (2:ℤ) _ c,mul_pow (2:ℤ) (2^(i+2)*(m:ℤ)) c] at hw
  refine ⟨-(c:ℤ)*m + 2*(w-2^(i+2)*(m:ℤ)^2*d),
    -((2^(i+2)*(m:ℤ)-1)^c+(2^(i+2)*(m:ℤ))^c),?_,?_⟩
  · have ho : Odd (-(c:ℤ)*m) := (Odd.neg (by exact_mod_cast hc)).mul (by exact_mod_cast hm)
    exact ho.add_even (even_two_mul _)
  · unfold M at hw
    linear_combination hw

private lemma exact_gap {s t c : ℕ} {u w : ℤ} (hu : Odd u) (hw : Odd w) (sc : s < c)
    (v : ℤ) (he : (2:ℤ)^s*w = 2^t*u + 2^c*v) : s=t := by
  have aux {a b d : ℕ} {x y z : ℤ} (hx : Odd x) (ab : a < b) (ad : a < d)
      (e : (2:ℤ)^a*x = 2^b*y + 2^d*z) : False := by
    obtain ⟨k,hk⟩ := pow_dvd_pow (2:ℤ) (show a+1 ≤ b by omega)
    obtain ⟨l,hl⟩ := pow_dvd_pow (2:ℤ) (show a+1 ≤ d by omega)
    rw [hk,hl,pow_succ] at e
    have h : x=2*(k*y+l*z) := by
      apply mul_left_cancel₀ (by positivity : (2:ℤ)^a≠0)
      linear_combination e
    obtain ⟨i,hi⟩ := hx
    omega
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (aux hw h sc he)
  · exact h
  · exact False.elim (aux (z := -v) (y := w) hu h (h.trans sc) (by linear_combination -he))

private lemma residue_T {i n m : ℕ} (hm : Odd m) (hn : n+3=2^(i+3)*m) :
    ∃ z : ℤ, -((∑ k ∈ Icc 1 n, k : ℕ):ℤ) = 1+2^2*z ∧ (i=0 ↔ Even z) := by
  have h := sum_one n
  simp only [pow_one] at h
  have t := congrArg (fun x : ℕ => (x:ℤ)) h
  push_cast at t
  have hz : (n:ℤ)+3=2^(i+3)*(m:ℤ) := by exact_mod_cast hn
  refine ⟨-1+5*2^i*(m:ℤ)-2^(2*i+3)*(m:ℤ)^2,?_,?_⟩
  · push_cast
    rw [two_mul i,pow_add _ (i+i),pow_add]
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -t - ((n:ℤ)-2+2^(i+3)*m)*hz
  · cases i with
    | zero =>
      obtain ⟨j,hj⟩ := hm
      rw [hj]
      push_cast
      norm_num
      rw [even_iff_two_dvd]
      exact ⟨2+5*j-4*(2*(j:ℤ)+1)^2,by ring⟩
    | succ i =>
      have h : 2*i.succ+3=(2*i+4)+1 := by omega
      rw [h,pow_succ _ (2*i+4),pow_succ _ i]
      constructor
      · omega
      · rintro ⟨y,hy⟩
        have : (1:ℤ) = 2*(5*2^i*(m:ℤ)-2^(2*i+4)*(m:ℤ)^2-y) := by linear_combination -hy
        omega
/-- The order on the binary side is rigid. The two odd multipliers
record exact orders without a separate convention for zero. -/
theorem binary_restriction (b c n : ℕ) (hb : 4 ≤ b) (hbc : b < c) (hn : n%8=5)
    (he : (∑ k ∈ Icc 1 n, k)^b = ∑ k ∈ Icc 1 n, k^c) :
    Odd c ∧ ∃ s q m : ℕ, 2 ≤ s ∧ Odd q ∧ Odd m ∧ b=2^s*q ∧ n+3=2^(s+2)*m := by
  have hc := odd_exponent (by omega) hn he
  refine ⟨hc,?_⟩
  obtain ⟨i,m,hm,hi⟩ := decomp8 (n+4) (by omega) (by omega)
  have hn' : n+3=2^(i+3)*m := by omega
  obtain ⟨u,v,hu,eq⟩ := odd_sum_expansion hn' hm hc (by omega)
  let T := ((∑ k ∈ Icc 1 n, k : ℕ):ℤ)
  obtain ⟨z,hz,hz0⟩ := residue_T hm hn'
  change -T = 1+2^2*z at hz
  have hp : T^b = 1+2^(i+3)*u+2^c*v := by
    rw [← eq,← he,Nat.cast_pow]
  have even : Even b := by
    rcases Nat.even_or_odd b with h | h
    · exact h
    have d : 4 ∣ T^b-1 := by
      rw [hp]
      have h₁ := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (show 2 ≤ i+3 by omega)) u
      have h₂ := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (show 2 ≤ c by omega)) v
      rw [show 1+2^(i+3)*u+2^c*v-1=2^(i+3)*u+2^c*v by ring]
      exact dvd_add h₁ h₂
    obtain ⟨w,hw⟩ := sub_dvd_pow_sub_pow (-T) (1:ℤ) b
    rw [h.neg_pow,one_pow] at hw
    have e : -T^b-1 = 4*(z*w) := by
      linear_combination hw+w*hz
    omega
  have pos : 0 < i := by
    by_contra! h
    obtain rfl : i=0 := by omega
    obtain ⟨d,hd⟩ := hz0.mp rfl
    obtain ⟨j,hj⟩ := even
    have pow : (16:ℤ) ∣ T^b-1 := by
      rw [hj, ← two_mul, pow_mul]
      have hsq : (16:ℤ) ∣ T^2-1 := by
        rw [hd] at hz
        refine ⟨d+4*d^2,?_⟩
        linear_combination (-T+1+8*d)*hz
      simpa using hsq.trans (sub_dvd_pow_sub_pow (T^2) 1 j)
    obtain ⟨w,hw⟩ := pow
    obtain ⟨a,ha⟩ := pow_dvd_pow (2:ℤ) (show 4 ≤ c by omega)
    rw [ha] at hp
    obtain ⟨x,hx⟩ := hu
    have : (-1:ℤ) = 2*(x+a*v-w) := by
      norm_num at hp ha
      apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
      linear_combination hp-hw+8*hx
    omega
  obtain ⟨s,q,hq,hbq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b ≠ 0)
  have bound : 2+s < c := by
    have hs : 2^s ≤ b := hbq ▸ Nat.le_mul_of_pos_right _ hq.pos
    by_cases small : s ≤ 1
    · omega
    have two : s+2 ≤ 2^s := by
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases base : s=1
        · subst s; decide
        rw [pow_succ]
        have : s < 2^s := Nat.lt_two_pow_self
        omega
    omega
  have oz : Odd z := by
    rcases Int.even_or_odd z with h|h
    · have := hz0.mpr h; omega
    exact h
  obtain ⟨w,hw,eqw⟩ := fsg_pow 2 s z q le_rfl oz (by exact_mod_cast hq) q rfl
  rw [← hbq,← hz,even.neg_pow] at eqw
  have h := exact_gap (t := i+3) hu hw bound v (by linear_combination hp-eqw)
  exact ⟨s,q,m,by omega,hq,hm,hbq,by rwa [show s+2=i+3 by omega]⟩

/-- The order restriction also fixes the odd part of n+3 modulo 2^s.
Here X = 2^(s+1). The coefficient multiplying X*m is twice an odd
integer, since b is divisible by four and c is odd. -/
theorem binary_congruence (b c n s m : ℕ) (hs : 2 ≤ s)
    (hn : n+3=2^(s+2)*m) (hc : Odd c) (hl : 2*(s+1) ≤ c)
    (he : (∑ k ∈ Icc 1 n, k)^b = ∑ k ∈ Icc 1 n, k^c) :
    let X := (2:ℤ)^(s+1)
    X^2 ∣ 3^b-1-X*m*(5*(b:ℤ)*3^(b-1)-2*c) := by
  let X := (2:ℤ)^(s+1)
  let T := ((∑ k ∈ Icc 1 n, k : ℕ):ℤ)
  have hz : (n:ℤ)+3=2*X*m := by
    have hz' : (n:ℤ)+3=2^(s+2)*(m:ℤ) := by exact_mod_cast hn
    unfold X
    rw [hz',pow_succ (2:ℤ) (s+1)]
    ring
  have t : T = 3+X*(2*X*(m:ℤ)^2-5*m) := by
    have h := sum_one n
    simp only [pow_one] at h
    have h' := congrArg (fun x : ℕ => (x:ℤ)) h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h'
    change T*2=(n:ℤ)*((n:ℤ)+1) at h'
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination h'+((n:ℤ)-2+2*X*m)*hz
  have tp : X^2 ∣ T^b - (3^b-5*(b:ℤ)*3^(b-1)*X*m) := by
    let V := 2*X*(m:ℤ)^2-5*m
    obtain ⟨q,hq⟩ := power_expand 3 (X*V) b
    rw [t]
    refine ⟨2*(b:ℤ)*3^(b-1)*(m:ℤ)^2+V^2*q,?_⟩
    unfold V at hq ⊢
    linear_combination hq
  have block : X^2 ∣ ∑ k ∈ range (n+3+1), (k:ℤ)^c := by
    obtain ⟨q,hq⟩ := OMA.R_mo_144208_R1_H4_R1.pair (n+3) c hc
    have h0 := OMA.R_mo_144208_R1_H4_R1.F1 (s-1) (c-1) m (by omega)
    rw [show s-1+3=s+2 by omega,← hn,show s-1+2=s+1 by omega] at h0
    obtain ⟨v,hv⟩ := h0
    change _ = X*v at hv
    push_cast at hq
    rw [hz,hv] at hq
    refine ⟨2*(m:ℤ)^2*q+(c:ℤ)*m*v,?_⟩
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination hq
  have even_pow (k : ℤ) (hk : 2 ∣ k) : X^2 ∣ k^c := by
    unfold X
    rw [← pow_mul, mul_comm (s+1) 2]
    exact (pow_dvd_pow (2:ℤ) hl).trans (pow_dvd_pow_of_dvd hk c)
  have ha := even_pow ((n:ℤ)+1) (by rw [show (n:ℤ)+1=2*(X*m-1) by linear_combination hz]; exact dvd_mul_right _ _)
  have hd := even_pow ((n:ℤ)+3) (by rw [hz]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hb : X^2 ∣ ((n:ℤ)+2)^c - (-1+2*(c:ℤ)*X*m) := by
    obtain ⟨d,h⟩ := power_expand (-1) (2*X*m) c
    have ep : Even (c-1) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp hc; omega
    rw [hc.neg_one_pow,ep.neg_one_pow] at h
    rw [show (n:ℤ)+2= -1+2*X*m by linear_combination hz]
    refine ⟨4*(m:ℤ)^2*d,?_⟩
    linear_combination h
  change X^2 ∣ ∑ k ∈ range (n+1+1+1+1), (k:ℤ)^c at block
  rw [P_succ,P_succ,P_succ] at block
  push_cast at block
  rw [← icc_eq_P c n (by omega),← he,Nat.cast_pow] at block
  have all := dvd_sub (dvd_sub (dvd_sub (dvd_sub block ha) hb) hd) tp
  change X^2 ∣ T^b + _ + _ + _ - _ - _ - _ - _ at all
  apply OMA.R_mo_144208_R1_H4_R1.dvd_of_eq _ _ _ all
  ring


/-- If 3^s divides the exponent and 3 divides the increment, the linear
Taylor expansion of a monomial has remainder divisible by 3^s times d². -/
private lemma power_expand_three (x d : ℤ) (c s : ℕ) (hd : 3 ∣ d)
    (hc : 3^s ∣ c) (hp : 0 < c) :
    ∃ q : ℤ, (x+d)^c = x^c + (c:ℤ)*x^(c-1)*d + 3^s*d^2*q := by
  induction s generalizing c with
  | zero => simpa only [pow_zero, one_mul] using power_expand x d c
  | succ s ih =>
    rw [pow_succ'] at hc
    obtain ⟨v,hv⟩ := hc
    let a := 3^s*v
    have he : c = 3*a := by rw [hv, mul_assoc]
    have ha : 0 < a := by omega
    obtain ⟨q,hq⟩ := ih a (dvd_mul_right _ _) ha
    obtain ⟨u,hu⟩ := hd
    let z := (v:ℤ)*x^(a-1)
    have hz : (a:ℤ)*x^(a-1) = 3^s*z := by unfold z a; push_cast; ring
    let r := z+d*q
    have h₁ : (x+d)^a = x^a + 3^s*d*r := by rw [hq,hz]; unfold r; ring
    refine ⟨(x^a)^2*q+3^s*x^a*r^2+(3^s)^2*u*r^3, ?_⟩
    rw [he, show 3*a-1 = a*2 + (a-1) by omega, mul_comm 3 a, pow_mul (x+d) a 3, h₁, pow_mul x a 3,
      pow_add x (a*2), pow_mul x a 2, Nat.cast_mul, Nat.cast_ofNat, pow_succ (3:ℤ) s]
    have hd₁ : (a:ℤ)*3*((x^a)^2*x^(a-1)) = 3*(x^a)^2*(3^s*z) := by
      rw [← hz]; ring
    rw [hd₁]
    unfold r
    rw [hu]
    ring

/-- For an even positive exponent, the sum on a complete block of
3^(j+1) residues is −3^j modulo 3^(j+1). -/
private lemma even_block_three (e : ℕ) (he : Even e) (hp : 0 < e) (j u : ℕ) :
    ∃ z : ℤ, (∑ i ∈ range (3^(j+1)*u), (i:ℤ)^e) = -(3^j*u) + 3^(j+1)*z := by
  induction j with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul]
    induction u with
    | zero => exact ⟨0, by simp⟩
    | succ u ih =>
      obtain ⟨z,hz⟩ := ih
      have hh : (3:ℤ) ∣ (3*u:ℤ)^e + (3*u+1:ℤ)^e + (3*u+2:ℤ)^e + 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
        push_cast
        rw [show (3:ZMod 3) = 0 by decide, zero_mul, zero_pow hp.ne', zero_add, zero_add,
          zero_add, one_pow, show (2:ZMod 3) = -1 by decide, he.neg_one_pow]
        decide
      obtain ⟨w,hw⟩ := hh
      refine ⟨z+w, ?_⟩
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,hz]
      push_cast
      linarith
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    let m := 3^(j+1)*u
    have hm : (m:ℤ) = 3^(j+1)*u := by unfold m; push_cast; rfl
    have h3 : (3:ℤ) ∣ m := by rw [hm,pow_succ',mul_assoc]; exact dvd_mul_right _ _
    obtain ⟨v,hv⟩ := h3
    have shifts (i : ℕ) : ∃ t : ℤ,
        ((m+i:ℕ):ℤ)^e + ((m+m+i:ℕ):ℤ)^e = 2*(i:ℤ)^e + 3*m*t := by
      obtain ⟨q,hq⟩ := power_expand (i:ℤ) m e
      obtain ⟨r,hr⟩ := power_expand (i:ℤ) (m+m) e
      refine ⟨(e:ℤ)*(i:ℤ)^(e-1)+v*(q+4*r), ?_⟩
      push_cast
      rw [add_comm (m:ℤ) i,add_comm ((m:ℤ)+m) i,hq,hr,hv]
      ring
    choose t ht using shifts
    have step := sum_congr (rfl : range m = range m) (fun i _ => ht i)
    simp only [sum_add_distrib,← Finset.mul_sum] at step
    refine ⟨z+u*(∑ i ∈ range m, t i), ?_⟩
    have hshape : 3^(j+1+1)*u = m+m+m := by unfold m; rw [pow_succ]; ring
    rw [hshape,sum_range_add _ (m+m),sum_range_add _ m m,add_assoc,step]
    change (∑ i ∈ range m, (i:ℤ)^e) = _ at hz
    rw [hz,hm,pow_succ (3:ℤ) (j+1),pow_succ (3:ℤ) j]
    ring

/-- Pair k with M−k and sum the Taylor expansion on a complete block.
Here c=3^s·v and M=3^(j+1)·u. -/
private lemma odd_block_three {c s v M j u : ℕ} (hc : Odd c) (hp : 1 < c)
    (hcv : c = 3^s*v) (hm : M = 3^(j+1)*u) :
    ∃ z : ℤ, 2*(∑ i ∈ range (M+1), (i:ℤ)^c) =
      3^(s+2*j+1)*(-((v:ℤ)*u^2)+3*z) := by
  have he : Even (c-1) := by obtain ⟨k,h⟩ := hc; exact ⟨k,by omega⟩
  have hdiv : 3^s ∣ c := ⟨v,hcv⟩
  have hM : (M:ℤ) = 3^(j+1)*u := by exact_mod_cast hm
  have h3 : (3:ℤ) ∣ M := by rw [hM,pow_succ',mul_assoc]; exact dvd_mul_right _ _
  have terms (i : ℕ) : ∃ t : ℤ, (-(i:ℤ)+M)^c + (i:ℤ)^c =
      ((c:ℤ)*M)*(i:ℤ)^(c-1) + 3^s*(M:ℤ)^2*t := by
    obtain ⟨t,ht⟩ := power_expand_three (-(i:ℤ)) M c s h3 hdiv (by omega)
    refine ⟨t,?_⟩
    rw [ht,hc.neg_pow,he.neg_pow]
    ring
  choose t ht using terms
  have hsum := sum_congr (rfl : range (M+1) = range (M+1)) (fun i _ => ht i)
  have hreflect : (∑ i ∈ range (M+1), (-(i:ℤ)+M)^c) =
      ∑ i ∈ range (M+1), (i:ℤ)^c := by
    conv_rhs => rw [← sum_range_reflect _ (M+1)]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.add_sub_cancel, Int.natCast_sub hi', sub_eq_neg_add]
  simp only [sum_add_distrib,← Finset.mul_sum,hreflect,← two_mul] at hsum
  obtain ⟨w,hw⟩ := even_block_three (c-1) he (by omega) j u
  rw [← hm] at hw
  obtain ⟨r,hr⟩ : (3:ℤ)^(j+1) ∣ (M:ℤ)^(c-1) :=
    dvd_pow (show (3:ℤ)^(j+1) ∣ M from ⟨u,hM⟩) (by omega)
  refine ⟨(v:ℤ)*u*(w+r)+(u:ℤ)^2*(∑ i ∈ range (M+1), t i), ?_⟩
  rw [hsum,sum_range_succ _ M,hw,hr,hM,
    show (c:ℤ)=3^s*v by exact_mod_cast hcv,
    show (3:ℤ)^(s+2*j+1) = 3^s*3^j*3^j*3 by ring,
    pow_succ (3:ℤ) j]
  ring

private lemma three_complete {c s v M j u n : ℕ} (hc : Odd c) (hp : 1 < c)
    (hcv : c = 3^s*v) (hm : M = 3^(j+1)*u) (hn : n=M ∨ n+1=M) :
    ∃ z : ℤ, 2*(∑ i ∈ range (n+1), (i:ℤ)^c) =
      3^(s+2*j+1)*(-((v:ℤ)*u^2)+3*z) := by
  obtain ⟨z,hz⟩ := odd_block_three hc hp hcv hm
  rcases hn with rfl | rfl
  · exact ⟨z,hz⟩
  have hM : ((n+1:ℕ):ℤ) = 3^(j+1)*u := by exact_mod_cast hm
  have h3 : (3:ℤ) ∣ ((n+1:ℕ):ℤ) := by
    rw [hM,pow_succ',mul_assoc]; exact dvd_mul_right _ _
  obtain ⟨t,ht⟩ := power_expand_three 0 ((n+1:ℕ):ℤ) c s h3 ⟨v,hcv⟩ (by omega)
  simp only [zero_add, zero_pow (show c ≠ 0 by omega), zero_pow (show c-1 ≠ 0 by omega),
    mul_zero,zero_mul] at ht
  rw [sum_range_succ _ (n+1), ht] at hz
  refine ⟨z-2*(u:ℤ)^2*t,?_⟩
  rw [hM] at hz
  linear_combination hz

/-- At the adjacent residues let M=3^(j+1)u. For n=M+1 take a=1,
for n=M−2 take a=−1. The factor 2a−M/3 records the extra endpoint. -/
private lemma three_adjacent {c s v M j u n : ℕ} {a : ℤ} (hc : Odd c) (hp : 1 < c)
    (hcv : c = 3^s*v) (hm : M = 3^(j+1)*u)
    (hn : (n=M+1 ∧ a=1) ∨ (n+2=M ∧ a= -1)) :
    ∃ z : ℤ, 2*((∑ i ∈ range (n+1), (i:ℤ)^c)-1) =
      3^(s+j+1)*((v:ℤ)*u*(2*a-3^j*u)+3^(j+1)*z) := by
  have hM : (M:ℤ) = 3^(j+1)*u := by exact_mod_cast hm
  have h3 : (3:ℤ) ∣ M := by rw [hM,pow_succ',mul_assoc]; exact dvd_mul_right _ _
  have hq : (c:ℤ) = 3^s*v := by exact_mod_cast hcv
  rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨z,hz⟩ := odd_block_three hc hp hcv hm
    obtain ⟨t,ht⟩ := power_expand_three 1 M c s h3 ⟨v,hcv⟩ (by omega)
    rw [one_pow,one_pow,mul_one,hq,hM] at ht
    refine ⟨z+2*(u:ℤ)^2*t,?_⟩
    rw [sum_range_succ _ (M+1), Nat.cast_add, Nat.cast_one,add_comm (M:ℤ) 1,hM,ht]
    linear_combination hz
  · obtain ⟨z,hz⟩ := three_complete (n:=n+1) hc hp hcv hm (Or.inr rfl)
    obtain ⟨t,ht⟩ := power_expand_three (-1) ((n+2:ℕ):ℤ) c s h3 ⟨v,hcv⟩ (by omega)
    have he : Even (c-1) := by obtain ⟨k,h⟩ := hc; exact ⟨k,by omega⟩
    rw [show -(1:ℤ)+((n+2:ℕ):ℤ) = ((n+1:ℕ):ℤ) by omega,
      hc.neg_one_pow,he.neg_one_pow,mul_one,hq,hM] at ht
    refine ⟨z-2*(u:ℤ)^2*t,?_⟩
    rw [sum_range_succ _ (n+1),ht] at hz
    linear_combination hz

private lemma exact_three {n : ℕ} (hn : 0 < n) :
    ∃ u : ℕ, n=3^(padicValNat 3 n)*u ∧ ¬(3:ℤ) ∣ u := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u,hu⟩ := pow_padicValNat_dvd (p:=3) (n:=n)
  refine ⟨u,hu,?_⟩
  intro hd
  have hh : 3 ∣ u := Int.natCast_dvd_natCast.mp hd
  have hx : 3^(padicValNat 3 n+1) ∣ n := by
    rw [pow_succ]
    exact (mul_dvd_mul (dvd_refl _) hh).trans (dvd_of_eq hu.symm)
  have := (padicValNat_dvd_iff_le hn.ne').mp hx
  omega

private lemma split_three {n : ℕ} (hn : 0 < n) (hd : 3 ∣ n) :
    ∃ j u : ℕ, n=3^(j+1)*u ∧ ¬(3:ℤ) ∣ u := by
  obtain ⟨u,h,h₃⟩ := exact_three hn
  cases hj : padicValNat 3 n with
  | zero =>
    rw [hj,pow_zero,one_mul] at h
    exact False.elim (h₃ (by exact_mod_cast h ▸ hd))
  | succ j => exact ⟨j,u,by rw [← hj]; exact h,h₃⟩

private lemma unit_three_bound {x : ℤ} {s t : ℕ} (hx : ¬3 ∣ x)
    (h : (3:ℤ)^s ∣ 3^t*x) : s ≤ t := by
  by_contra hl
  have hh := (pow_dvd_pow (3:ℤ) (show t+1 ≤ s by omega)).trans h
  rw [pow_succ] at hh
  exact hx (Int.dvd_of_mul_dvd_mul_left (by positivity) hh)

private lemma product_unit_three {x y : ℤ} (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) :
    ¬3 ∣ x*y := fun h => (Int.prime_three.dvd_mul.mp h).elim hx hy

private lemma coprime_three {x : ℤ} (h : ¬3 ∣ x) : IsCoprime 3 x := by
  rcases (show 3 ∣ x-1 ∨ 3 ∣ x+1 by omega) with ⟨r,hr⟩ | ⟨r,hr⟩
  · exact ⟨-r,1,by linarith⟩
  · exact ⟨r,-1,by linarith⟩

/-- If 3 divides M=n or M=n+1 the exact valuation of 2S_c(n)
is s+2j+1, strictly less than that of the proposed b-th power. -/
private lemma three_exclude {b c s v M j u n : ℕ} {T : ℤ}
    (hb : 4 ≤ b) (hcb : c+2 ≤ 2*b) (hc : Odd c) (hp : 1 < c)
    (hcv : c = 3^s*v) (hv : ¬(3:ℤ) ∣ v)
    (hm : M = 3^(j+1)*u) (hu : ¬(3:ℤ) ∣ u) (hn : n=M ∨ n+1=M)
    (hT : 2*T=(n:ℤ)*(n+1)) (he : T^b = ∑ i ∈ range (n+1), (i:ℤ)^c) :
    False := by
  obtain ⟨z,hz⟩ := three_complete hc hp hcv hm hn
  have hunit : ¬(3:ℤ) ∣ -((v:ℤ)*u^2)+3*z := by
    have hu₂ : ¬(3:ℤ) ∣ (u:ℤ)^2 := by rw [pow_two]; exact product_unit_three hu hu
    have := product_unit_three hv hu₂
    omega
  have hd : (3:ℤ)^(j+1) ∣ T := by
    have cop : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
    apply (show IsCoprime ((3:ℤ)^(j+1)) 2 from cop.pow_left).dvd_of_dvd_mul_left
    rw [hT]
    have hM : (3:ℤ)^(j+1) ∣ M := ⟨u,by exact_mod_cast hm⟩
    rcases hn with rfl | rfl
    · exact dvd_mul_of_dvd_left hM _
    · exact dvd_mul_of_dvd_right (by simpa using hM) _
  have hpow : (3:ℤ)^((j+1)*b) ∣ 2*T^b := by
    rw [pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd _) _
  rw [he,hz] at hpow
  have hlo := unit_three_bound hunit hpow
  have hlarge (i : ℕ) : 2*i < 3^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have hsmall := Nat.le_of_dvd (show 0 < c by omega) (show 3^s ∣ c from ⟨v,hcv⟩)
  nlinarith only [hlo, Nat.mul_le_mul_right j hb, hlarge s, hsmall, hcb]

private lemma three_compare {b c s v M j u n : ℕ} {a T : ℤ}
    (hb : 4 ≤ b) (hc : Odd c) (hp : 1 < c)
    (hcv : c = 3^s*v) (hv : ¬(3:ℤ) ∣ v)
    (hm : M = 3^(j+1)*u) (hu : ¬(3:ℤ) ∣ u)
    (hn : (n=M+1 ∧ a=1) ∨ (n+2=M ∧ a= -1))
    (hf : ¬(3:ℤ) ∣ (3:ℤ)^j*u+a) (hT : 2*T=(n:ℤ)*(n+1))
    (he : T^b = ∑ i ∈ range (n+1), (i:ℤ)^c) :
    s = padicValNat 3 b + 1 ∧
      (3:ℤ)^(padicValNat 3 b+j+2) ∣ 2*(c:ℤ)-3*b := by
  obtain ⟨z,hz⟩ := three_adjacent hc hp hcv hm hn
  have hw : ¬(3:ℤ) ∣ (v:ℤ)*u*(2*a-3^j*u)+3^(j+1)*z := by
    have hu' := product_unit_three (product_unit_three hv hu)
      (show ¬(3:ℤ) ∣ 2*a-3^j*u by omega)
    rw [pow_succ',mul_assoc (3:ℤ) (3^j) z]
    omega
  let W := (u:ℤ)*(3^j*u+a)
  have hw' : ¬(3:ℤ) ∣ W := product_unit_three hu hf
  have ht : 2*(T-1)=3^(j+2)*W := by
    have h₀ : 2*(T-1) = (M:ℤ)*((M:ℤ)+3*a) := by
      rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> push_cast at hT ⊢ <;> linarith only [hT]
    rw [h₀,show (M:ℤ)=3^(j+1)*u by exact_mod_cast hm]
    unfold W
    ring
  have hd : 3 ∣ T-1 := by
    have h₀ : (3:ℤ) ∣ 2*(T-1) := by
      rw [ht, pow_succ', mul_assoc]
      exact dvd_mul_right _ _
    omega
  let t := padicValNat 3 b
  obtain ⟨y,hy,hy'⟩ := exact_three (show 0 < b by omega)
  change b = 3^t*y at hy
  obtain ⟨q,hq⟩ := power_expand_three 1 (T-1) b t hd ⟨y,hy⟩ (by omega)
  rw [show 1+(T-1) = T by ring,one_pow,one_pow,mul_one,
    show (b:ℤ) = 3^t*y by exact_mod_cast hy] at hq
  let A := (v:ℤ)*u*(2*a-3^j*u)+3^(j+1)*z
  let B := 2*(y:ℤ)*W+3*(3^(j+1)*W^2*q)
  have hB : ¬(3:ℤ) ∣ B := by
    have hu' := product_unit_three (product_unit_three
      (show ¬(3:ℤ) ∣ 2 by decide) hy') hw'
    unfold B
    omega
  have hA : ¬(3:ℤ) ∣ 2*A := product_unit_three (by decide) hw
  have h₁ : 4*(T^b-1) = 3^(t+j+2)*B := by
    calc 4*(T^b-1) = 2*(3^t*y)*(2*(T-1)) + 3^t*(2*(T-1))^2*q := by rw [hq]; ring
         _ = _ := by rw [ht]; unfold B; ring
  have h₂ : (3:ℤ)^(s+j+1)*(2*A) = 3^(t+j+2)*B := by
    change 2*(_-1) = 3^(s+j+1)*A at hz
    rw [← h₁,he]
    linear_combination -2*hz
  have h₃ := unit_three_bound hA (show (3:ℤ)^(t+j+2) ∣ 3^(s+j+1)*(2*A)
    from ⟨B,h₂⟩)
  have h₄ := unit_three_bound hB (show (3:ℤ)^(s+j+1) ∣ 3^(t+j+2)*B
    from ⟨2*A,h₂.symm⟩)
  have hs : s=t+1 := by omega
  refine ⟨hs,?_⟩
  subst s
  rw [show t+1+j+1=t+j+2 by omega] at h₂
  have heq : 2*A=B := mul_left_cancel₀ (by positivity) h₂
  have hdiv : (3:ℤ)^(j+1) ∣ 2*W*(2*(v:ℤ)-y) := by
    refine ⟨2*(v:ℤ)*u^2+3*W^2*q-2*z,?_⟩
    unfold A B at heq
    unfold W at heq ⊢
    linear_combination heq
  have hunit := product_unit_three (show ¬(3:ℤ) ∣ 2 by decide) hw'
  have cop : IsCoprime ((3:ℤ)^(j+1)) (2*W) := (coprime_three hunit).pow_left
  obtain ⟨w,hw⟩ := cop.dvd_of_dvd_mul_left hdiv
  refine ⟨w,?_⟩
  change 2*(c:ℤ)-3*b = 3^(t+j+2)*w
  calc 2*(c:ℤ)-3*b = 3^(t+1)*(2*(v:ℤ)-y) := by
                        rw [hcv,hy]; push_cast; ring
       _ = 3^(t+j+2)*w := by rw [hw]; ring

/-- For c divisible by three use (−2)^3=1−9 to gain a full additional
3-adic digit at the residue 4 modulo nine. -/
private lemma three_at_four {c t v : ℕ} (hc : Odd c) (hp : 5 ≤ c) (hcv : c = 3^(t+1)*v) :
    ∃ z : ℤ, (∑ i ∈ range 4, ((i:ℤ)+1)^c)-1 = 3^(t+2)*(-(v:ℤ)+9*z) := by
  let w := 3^t*v
  have hw : c = 3*w := by rw [hcv,pow_succ',mul_assoc]
  obtain ⟨q,hq⟩ := power_expand_three 1 (-9) w t (by decide) ⟨v,rfl⟩ (by omega)
  rw [show (1:ℤ)+ -9 = (-2)^3 by norm_num,← pow_mul,← hw,hc.neg_pow,
    one_pow,one_pow,mul_one,show (w:ℤ) = 3^t*v by unfold w; push_cast; rfl] at hq
  let V := (v:ℤ)-9*q
  have h2 : (2:ℤ)^c = 3^(t+2)*V-1 := by unfold V; linear_combination -hq
  have hlarge (i : ℕ) : 2*i < 3^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have hsmall := Nat.le_of_dvd (show 0 < c by omega) (show 3^(t+1) ∣ c from ⟨v,hcv⟩)
  have := hlarge (t+1)
  obtain ⟨r,hr⟩ := pow_dvd_pow (3:ℤ) (show t+4 ≤ c by omega)
  refine ⟨q + 3^t*V^2 + r,?_⟩
  norm_num [Finset.sum_range_succ]
  rw [show (4:ℤ)^c = (2^c)^2 by rw [← pow_mul,mul_comm c,pow_mul]; norm_num,h2,hr]
  unfold V
  ring

private lemma three_four_shift {c t v : ℕ} (hc : Odd c) (hp : 5 ≤ c)
    (hcv : c = 3^(t+1)*v) (h : ℕ) :
    ∃ z : ℤ, 2*((∑ i ∈ range (9*h+4+1), (i:ℤ)^c)-1) =
      3^(t+2)*(-2*(v:ℤ)+9*z) := by
  have hd : (3:ℤ) ∣ 9*h := by omega
  have he : Even (c-1) := by obtain ⟨k,hk⟩ := hc; exact ⟨k,by omega⟩
  have hder : (3:ℤ) ∣ ∑ i ∈ range 4, ((i:ℤ)+1)^(c-1) := by
    norm_num [sum_range_succ]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    rw [show (2:ZMod 3) = -1 by decide,show (3:ZMod 3)=0 by decide,
      show (4:ZMod 3) = 1 by decide,he.neg_one_pow,zero_pow (by omega : c-1 ≠ 0),one_pow]
    decide
  obtain ⟨d,hder⟩ := hder
  have hn (i : ℕ) : ∃ q : ℤ, ((9*h+1+i:ℕ):ℤ)^c =
      ((i:ℤ)+1)^c + ((c:ℤ)*(9*h))*((i:ℤ)+1)^(c-1) + 3^(t+1)*(9*h:ℤ)^2*q := by
    obtain ⟨q,hq⟩ := power_expand_three ((i:ℤ)+1) (9*h) c (t+1) hd ⟨v,hcv⟩ (by omega)
    refine ⟨q,?_⟩
    rw [show ((9*h+1+i:ℕ):ℤ) = (i:ℤ)+1+9*h by omega,hq]
    ring
  choose q hq using hn
  have hsum := sum_congr (rfl : range 4 = range 4) (fun i _ => hq i)
  simp only [sum_add_distrib,← Finset.mul_sum,hder] at hsum
  obtain ⟨z,hz⟩ := three_at_four hc hp hcv
  obtain ⟨r,hr⟩ := odd_block_three (M:=9*h) (j:=1) (u:=h) hc (by omega) hcv rfl
  refine ⟨-((v:ℤ)*h^2)+3*r + 2*z + 2*(v:ℤ)*h*d + 6*(h:ℤ)^2*(∑ i ∈ range 4, q i),?_⟩
  rw [show 9*h+4+1=9*h+1+4 by omega,sum_range_add _ (9*h+1),hsum,
    show (c:ℤ) = 3^(t+1)*v by exact_mod_cast hcv]
  linear_combination hr + 2*hz

private lemma three_four_compare {b c t v n : ℕ} {T : ℤ}
    (hb : 4 ≤ b) (hc : Odd c) (hp : 5 ≤ c) (hcv : c = 3^(t+1)*v)
    (ht : t = padicValNat 3 b) (hn : n%9=4) (hT : 2*T=(n:ℤ)*(n+1))
    (he : T^b = ∑ i ∈ range (n+1), (i:ℤ)^c) :
    3^(t+3) ∣ c+3*b := by
  obtain ⟨h,rfl⟩ : ∃ h : ℕ, n=9*h+4 := ⟨n/9,by omega⟩
  obtain ⟨z,hz⟩ := three_four_shift hc hp hcv h
  obtain ⟨y,hy,_⟩ := exact_three (show 0 < b by omega)
  rw [← ht] at hy
  let Y := (h:ℤ)*(h+1)
  have heq : 2*(T-1)=9*(2+9*Y) := by
    unfold Y
    push_cast at hT
    linarith only [hT]
  have hd : 3 ∣ T-1 := by omega
  obtain ⟨q,hq⟩ := power_expand_three 1 (T-1) b t hd ⟨y,hy⟩ (by omega)
  rw [show 1+(T-1) = T by ring,one_pow,one_pow,mul_one,
    show (b:ℤ) = 3^t*y by exact_mod_cast hy] at hq
  let V := 2*(y:ℤ)*Y+(2+9*Y)^2*q
  have h₁ : 4*(T^b-1) = 3^(t+2)*(4*(y:ℤ)+9*V) := by
    calc 4*(T^b-1) = 2*(3^t*y)*(2*(T-1)) + 3^t*(2*(T-1))^2*q := by rw [hq]; ring
         _ = _ := by rw [heq]; unfold V; ring
  have h₂ : (3:ℤ)^(t+2)*(2*(-2*(v:ℤ)+9*z)) = 3^(t+2)*(4*(y:ℤ)+9*V) := by
    rw [← h₁,he]
    linear_combination -2*hz
  have h₃ := mul_left_cancel₀ (by positivity : (3:ℤ)^(t+2) ≠ 0) h₂
  obtain ⟨w,hw⟩ : 9 ∣ v+y := by omega
  refine ⟨w,?_⟩
  calc c+3*b = 3^(t+1)*(v+y) := by rw [hcv,hy]; ring
       _ = 3^(t+3)*w := by rw [hw]; ring

/-- For an odd power sum that is a b-th power of the triangular number,
the residue 1 modulo three is forced and c has one more factor of three
than b. The second congruence gains a digit for each extra power of three
in n−1 or n+2. The remaining residue class has a separate refinement. -/
theorem three_adic (b c n : ℕ) (hb : 4 ≤ b) (hbc : b < c) (hcb : c+2 ≤ 2*b)
    (hn : n%8=5) (hc : Odd c)
    (he : (∑ k ∈ Finset.Icc 1 n, k)^b = ∑ k ∈ Finset.Icc 1 n, k^c) :
    n % 3 = 1 ∧ padicValNat 3 c = padicValNat 3 b + 1 ∧
      3^(padicValNat 3 b + 2) ∣ c+3*b ∧
      (n%9=4 → 3^(padicValNat 3 b + 3) ∣ c+3*b) ∧
      (∀ k : ℕ, 3^k ∣ n-1 ∨ 3^k ∣ n+2 →
        (3:ℤ)^(padicValNat 3 b+k+1) ∣ 2*(c:ℤ)-3*b) := by
  have hp : 1 < c := by omega
  have hsum (f : ℕ → ℕ) (hf : f 0 = 0) : (∑ i ∈ Icc 1 n, f i) =
      ∑ i ∈ range (n+1), f i := by
    have hs : Icc 1 n = (range (n+1)).erase 0 := by ext; simp; omega
    rw [hs]
    simpa only [hf,zero_add] using add_sum_erase (range (n+1)) f (by simp : 0 ∈ range (n+1))
  rw [hsum (fun i => i) rfl,hsum (fun i => i^c) (zero_pow (by omega))] at he
  let T : ℤ := ∑ i ∈ range (n+1), (i:ℤ)
  have ht : 2*T=(n:ℤ)*(n+1) := by
    have ht' := sum_range_id_mul_two (n+1)
    rw [Nat.add_sub_cancel,mul_comm _ 2,mul_comm (n+1)] at ht'
    unfold T
    have hh := congrArg (fun x : ℕ => (x:ℤ)) ht'
    push_cast at hh
    exact hh
  have heq : T^b = ∑ i ∈ range (n+1), (i:ℤ)^c := by
    unfold T
    have hh := congrArg (fun x : ℕ => (x:ℤ)) he
    push_cast at hh
    exact hh
  obtain ⟨v,hcv,hv⟩ := exact_three (show 0 < c by omega)
  have hn3 : n%3 = 1 := by
    by_contra h
    obtain ⟨M,hM,hd,hside⟩ : ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧ (n=M ∨ n+1=M) := by
      by_cases h0 : 3 ∣ n
      · exact ⟨n,by omega,h0,Or.inl rfl⟩
      · exact ⟨n+1,by omega,by omega,Or.inr rfl⟩
    obtain ⟨j,u,hm,hu⟩ := split_three hM hd
    exact three_exclude hb hcb hc hp hcv hv hm hu hside ht heq
  refine ⟨hn3,?_⟩
  obtain ⟨M,a,hM,hd,hside,hgood⟩ :
      ∃ (M : ℕ) (a : ℤ), 0 < M ∧ 3 ∣ M ∧
        ((n=M+1 ∧ a=1) ∨ (n+2=M ∧ a= -1)) ∧ ¬(9:ℤ) ∣ (M:ℤ)+3*a := by
    by_cases h : n%9 = 7
    · exact ⟨n+2,-1,by omega,by omega,Or.inr ⟨rfl,rfl⟩,by omega⟩
    · exact ⟨n-1,1,by omega,by omega,Or.inl ⟨by omega,rfl⟩,by omega⟩
  obtain ⟨j,u,hm,hu⟩ := split_three hM hd
  have hm' : (M:ℤ) = 3*(3^j*u) := by
    rw [show (M:ℤ)=3^(j+1)*u by exact_mod_cast hm,pow_succ',mul_assoc]
  have hf : ¬(3:ℤ) ∣ 3^j*u+a := by omega
  obtain ⟨hs,hsharp⟩ := three_compare hb hc hp hcv hv hm hu hside hf ht heq
  rw [hs] at hcv
  refine ⟨hs,?_,fun h => three_four_compare hb hc (by omega) hcv rfl h ht heq,?_⟩
  · have hweak := (pow_dvd_pow (3:ℤ)
      (show padicValNat 3 b+2 ≤ padicValNat 3 b+j+2 by omega)).trans hsharp
    have hc3 : (3:ℤ)^(padicValNat 3 b+2) ∣ 3*(c:ℤ) := by
      refine ⟨v,?_⟩
      rw [hcv]
      push_cast
      ring
    have hh := dvd_sub hc3 hweak
    rw [show 3*(c:ℤ)-(2*c-3*b)=(c:ℤ)+3*b by ring] at hh
    exact_mod_cast hh
  · intro k hk
    have h₁ : (3:ℤ)^k ∣ (M:ℤ) ∨ (3:ℤ)^k ∣ (M:ℤ)+3*a := by
      have hh : (3:ℤ)^k ∣ ((n-1:ℕ):ℤ) ∨ (3:ℤ)^k ∣ ((n+2:ℕ):ℤ) := by exact_mod_cast hk
      rcases hside with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [Nat.add_sub_cancel,show ((M+1+2:ℕ):ℤ) = (M:ℤ)+3*1 by omega] at hh
        exact hh
      · rw [show ((n-1:ℕ):ℤ) = ((n+2:ℕ):ℤ)+3* -1 by omega] at hh
        exact hh.symm
    have h₂ : k ≤ j+1 := by
      rcases h₁ with h | h
      · rw [show (M:ℤ)=3^(j+1)*u by exact_mod_cast hm] at h
        exact unit_three_bound hu h
      · by_contra hl
        exact hgood ((pow_dvd_pow (3:ℤ) (show 2 ≤ k by omega)).trans h)
    exact (pow_dvd_pow (3:ℤ) (by omega : padicValNat 3 b+k+1 ≤ padicValNat 3 b+j+2)).trans hsharp


/-- The gap between the triangular power and n^(2b)/2^b is strict. It
forces 2c > 3b by parity, turning the 3-adic congruences into size bounds. -/
theorem size_three (b c n : ℕ) (hb : 4 ≤ b) (hbc : b < c) (hcb : c+2 ≤ 2*b)
    (hn : n%8=5) (hc : Odd c) (hb4 : 4 ∣ b)
    (he : (∑ k ∈ Finset.Icc 1 n, k)^b = ∑ k ∈ Finset.Icc 1 n, k^c) :
    n^(2*b-c-1) < 2^b ∧ 3*b < 2*c ∧
      (∀ k : ℕ, 3^k ∣ n-1 ∨ 3^k ∣ n+2 → 2*3^(padicValNat 3 b+k+1) ≤ b-6) := by
  let T := ∑ k ∈ Icc 1 n, k
  have ht : n^2 < 2*T := by
    have hs : Icc 1 n = (range (n+1)).erase 0 := by ext; simp; omega
    have hsum : T = ∑ k ∈ range (n+1), k := by
      unfold T
      rw [hs]
      simpa only [zero_add] using add_sum_erase (range (n+1)) (fun k => k)
        (by simp : 0 ∈ range (n+1))
    rw [hsum,mul_comm,sum_range_id_mul_two,Nat.add_sub_cancel]
    nlinarith only [show 0 < n by omega]
  have hs : T^b ≤ n^(c+1) := by
    unfold T
    rw [he]
    calc (∑ k ∈ Icc 1 n, k^c) ≤ ∑ _k ∈ Icc 1 n, n^c :=
            sum_le_sum fun _ hk => Nat.pow_le_pow_left (mem_Icc.mp hk).2 _
         _ = n^(c+1) := by simp [Nat.card_Icc,pow_succ']
  have hsize : n^(2*b-c-1) < 2^b := by
    have hp : (n^2)^b < (2*T)^b := Nat.pow_lt_pow_left ht (by omega)
    rw [← pow_mul,mul_pow] at hp
    have hprod := hp.trans_le (Nat.mul_le_mul_left (2^b) hs)
    rw [show 2*b = 2*b-c-1 + (c+1) by omega,pow_add] at hprod
    exact Nat.lt_of_mul_lt_mul_right hprod
  have hpar := Nat.odd_iff.mp hc
  have hgap : 3*b < 2*c := by
    have hlow : 2^(2*(2*b-c-1)) ≤ n^(2*b-c-1) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlow.trans_lt hsize)
    omega
  refine ⟨hsize,hgap,?_⟩
  intro k hk
  let L := padicValNat 3 b+k+1
  have h3 : 3^L ∣ 2*c-3*b := by
    have h := (three_adic b c n hb hbc hcb hn hc he).2.2.2.2 k hk
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub hgap.le]
    push_cast
    exact h
  have cop : Nat.Coprime 2 (3^L) := (show Nat.Coprime 2 3 by decide).pow_right L
  have hbig := Nat.le_of_dvd (show 0 < 2*c-3*b by omega)
    (cop.mul_dvd_of_dvd_of_dvd (by omega) h3)
  change 2*3^L ≤ b-6
  omega

end Arithmetic

theorem main : H1 → H2 → OMA.R_mo_144208_R1_H4_R1_H2_R1.H1 := by
  intro four other b c n hb hbc hcb hn he
  obtain ⟨hc,s,q,m,hs,hq,hm,hbq,hmn⟩ := binary_restriction b c n hb hbc hn he
  have hb4 : 4 ∣ b := by rw [hbq]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hs) _
  obtain ⟨hn3,hval,hweak,h4,hsharp⟩ := three_adic b c n hb hbc hcb hn hc he
  obtain ⟨size,ratio,bound⟩ := size_three b c n hb hbc hcb hn hc hb4 he
  have h24 : 24 ≤ b := by
    have low := bound 1 (Or.inl (by norm_num; omega))
    have h := Nat.pow_le_pow_right (by decide : 0 < 3)
      (by omega : 2 ≤ padicValNat 3 b+1+1)
    norm_num at h
    omega
  have h16 : 16 ∣ n+3 := by
    rw [hmn]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4 ≤ s+2 by omega)) _
  have small : 2*(s+1) ≤ c := by
    have sp : 2^s ≤ b := hbq ▸ Nat.le_mul_of_pos_right _ hq.pos
    by_cases h : s < 3
    · omega
    have est (t : ℕ) (ht : 3 ≤ t) : 2*(t+1) ≤ 2^t := by
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases e : t = 2
        · subst t; decide
        rw [pow_succ]
        have := ih (by omega)
        omega
    have := est s (by omega)
    omega
  have lift := binary_congruence b c n s m hs hmn hc small he
  by_cases h : n%9=4
  · exact four b c n s q m h24 hbc ratio hcb hc hs hq hm hbq hmn (by omega)
      size lift hval (h4 h) (fun k hk => ⟨hsharp k hk,bound k hk⟩) he
  have h60 : 60 ≤ b := by
    have low := bound 2 (by norm_num; omega)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3)
      (by omega : 3 ≤ padicValNat 3 b+2+1)
    norm_num at hpow
    omega
  exact other b c n s q m h60 hbc ratio hcb hc hs hq hm hbq hmn (by omega)
    size lift hval hweak (fun k hk => ⟨hsharp k hk,bound k hk⟩) he

end OMA.R_mo_144208_R1_H4_R1_H2_R1_H1_R1
