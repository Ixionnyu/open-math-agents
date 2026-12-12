import OMAReductions.R_oeis_a001013_R1_H2_R2
import Mathlib

/-!
# Consecutive products of factorials in the gap-two case of A001013

This continues https://github.com/lefttosolve2/open-math-agents/pull/162922.
Stripping (k-2)! gives a Jordan–Pólya number n = k(k-1). The converse
for k > 256 is also proved below, so we can work directly with n.

For primes p ≤ q, Legendre's formula gives ⌊q/p⌋ v_q(n) ≤ v_p(n).
If an odd endpoint is q^a then the other is divisible by 2^(⌊q/2⌋a).
This excludes q ≥ 7 by size and the forced prime 3. For q = 3 or 5
lifting the exponent bounds the odd endpoint by 243. A separate finite
argument handles all k ≤ 256. The only possible power of two left as a
counterexample would be k-1, which cannot occur by reduction modulo 15.

Consequently any remaining counterexample has at least two distinct primes
on each side and is divisible by 7!. Below the prime 11 all factorial
products have a four-generator description. The large even part of the
generators forces the odd endpoint to contain the prime 3. We thus get a
four-prime equation (H1) and the larger-support problem (H2). Both are open.

The prime_factorial argument and finite-range motivation are from
https://github.com/lefttosolve2/open-math-agents/blob/71fb7fd5b673bc6473f830626d26c6fdad75d0f5/reductions/oeis-a001013.R1.H2.R1.lean
The weighted proof strengthens and adapts the valuation lemmas from
https://github.com/lefttosolve2/open-math-agents/blob/71fb7fd5b673bc6473f830626d26c6fdad75d0f5/reductions/oeis-a001013.R3.lean
-/

namespace OMA.R_oeis_a001013_R1_H2_R2_H2_R1

open OMA.S_oeis_a001013

private lemma prime_factorial {n p : ℕ} (hj : IsJordanPolya n) (hp : p.Prime)
    (hd : p ∣ n) : p.factorial ∣ n := by
  obtain ⟨s, _, rfl⟩ := hj
  obtain ⟨j, hj, h⟩ := hp.prime.exists_mem_multiset_map_dvd hd
  exact (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp h)).trans
    (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj))

/-- The factor ⌊q/p⌋ improves the mere monotonicity of the valuations. -/
private lemma legendre {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    q/p * padicValNat q n.factorial ≤ padicValNat p n.factorial := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  rw [padicValNat_factorial (p := q) (b := n+1) (Nat.lt_succ_of_le (Nat.log_le_self _ _)),
    padicValNat_factorial (p := p) (b := n+1) (Nat.lt_succ_of_le (Nat.log_le_self _ _)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Finset.mem_Ico.mp hi).1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos)]
  calc
    _ = n/q^(j+1) * ((q/p*p)*p^j) := by rw [pow_succ p j]; ac_rfl
    _ ≤ n/q^(j+1) * (q*q^j) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.div_mul_le_self q p) (Nat.pow_le_pow_left hpq j))
    _ ≤ n := by rw [← pow_succ']; exact Nat.div_mul_le_self _ _

private lemma weighted {n p q : ℕ} (hj : IsJordanPolya n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) : q/p * padicValNat q n ≤ padicValNat p n := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨s, hs, rfl⟩ := hj
  clear hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (by simp [Nat.factorial_ne_zero]),
      padicValNat.mul (Nat.factorial_ne_zero _) (by simp [Nat.factorial_ne_zero]), mul_add]
    exact Nat.add_le_add (legendre hp hq hpq) ih

private lemma jp_two_pow (a : ℕ) : IsJordanPolya (2^a) := by
  exact ⟨Multiset.replicate a 2, fun j h => le_of_eq (Multiset.eq_of_mem_replicate h).symm, by simp [Nat.factorial]⟩

private lemma big_base (m : ℕ) (hm : 3 ≤ m) : 2*m+2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private lemma big_exponent (m : ℕ) (hm : 6 ≤ m) : 8*m < 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private lemma odd_power {p a u : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (ha : 0 < a)
    (hu : 0 < u) (hadj : u+1 = p^a ∨ p^a+1 = u)
    (hj : IsJordanPolya (p^a*u)) : p^a ≤ 243 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := hp.two_le
  have hp0 : 0 < p^a := by positivity
  have h := weighted hj Nat.prime_two hp h2
  have ho : ¬2 ∣ p := by simpa [Nat.prime_dvd_prime_iff_eq Nat.prime_two hp, eq_comm] using hodd
  rw [padicValNat.mul hp0.ne' hu.ne', padicValNat.mul hp0.ne' hu.ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ p^a from
      fun ht => ho (Nat.prime_two.dvd_of_dvd_pow ht)), zero_add] at h
  have hdiv : 2^(p/2*a) ∣ u := (padicValNat_dvd_iff_le hu.ne').mpr
    (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) h)
  by_cases hb : 7 ≤ p
  · have hb' : p < 2 ^ (p/2) := by have := big_base (p/2) (by omega); omega
    have hu' := Nat.le_of_dvd hu hdiv
    rw [pow_mul] at hu'
    have hlt := Nat.pow_lt_pow_left hb' ha.ne'
    have he : u = (2^(p/2))^a := by omega
    have heq : p ∣ p^a*u := dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') _
    have hfac := prime_factorial hj hp heq
    have h3 : 3 ∣ p^a*u := (Nat.dvd_factorial (by decide : 0 < 3) (by omega)).trans hfac
    have hnp : ¬3 ∣ p := by rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three hp]; omega
    have hn : ¬3 ∣ u := by
      rw [he]
      exact fun hh => (show ¬3 ∣ 2 by decide)
        (Nat.prime_three.dvd_of_dvd_pow (Nat.prime_three.dvd_of_dvd_pow hh))
    exact ((Nat.prime_three.dvd_mul.mp h3).elim
      (fun hh => hnp (Nat.prime_three.dvd_of_dvd_pow hh)) hn).elim
  have hp35 : p = 3 ∨ p = 5 := by interval_cases p <;> norm_num at *
  have hd : u ∣ p^(a*2)-1 := by
    rw [pow_mul, sq]
    have hid : p^a*p^a-1 = (p^a-1)*(p^a+1) := by
      exact Nat.sub_eq_of_eq_add (by nlinarith [Nat.sub_add_cancel hp0])
    rw [hid]
    rcases hadj with h'|h'
    · apply dvd_mul_of_dvd_left
      rw [← h', Nat.add_sub_cancel]
    · apply dvd_mul_of_dvd_right
      rw [h']
  have hgt := one_lt_pow₀ hp.one_lt (show a*2 ≠ 0 by omega)
  have he := (padicValNat_dvd_iff_le (show p^(a*2)-1 ≠ 0 by omega)).mp (hdiv.trans hd)
  have hl := padicValNat.pow_two_sub_one hp.one_lt ho (show a*2 ≠ 0 by omega)
    ⟨a, by omega⟩
  have hs : padicValNat 2 (p+1) + padicValNat 2 (p-1) = 3 := by
    rcases hp35 with rfl|rfl <;> decide +kernel
  rw [hs, padicValNat.mul ha.ne' (by decide : (2:ℕ) ≠ 0),
    show padicValNat 2 2 = 1 by decide +kernel] at hl
  have he' : p/2*a ≤ 3+padicValNat 2 a := by omega
  have hupp := Nat.pow_le_pow_right (by decide : 0 < 2) he'
  rw [pow_add] at hupp
  have bound := Nat.le_of_dvd ha (pow_padicValNat_dvd (p:=2))
  rcases hp35 with rfl|rfl
  · have hsmall : a < 6 := by
      by_contra! hn
      simp only [show 3/2 = (1:ℕ) by decide, one_mul] at hupp
      have := big_exponent a hn
      omega
    exact Nat.pow_le_pow_right (by decide) (show a ≤ 5 by omega)
  · have hsmall : a < 3 := by
      by_contra! hn
      have := big_exponent (2*a) (by omega)
      norm_num at hupp
      omega
    exact le_trans (Nat.pow_le_pow_right (by decide) (show a ≤ 2 by omega)) (by decide)

private lemma small_facts {n : ℕ} (hj : IsJordanPolya n) (hn : n < (Nat.factorial 9)) :
    n ∣ ((Nat.factorial 8))^18 ∧ padicValNat 3 n + 2 * padicValNat 5 n ≤ padicValNat 2 n ∧
    3 * padicValNat 5 n ≤ padicValNat 2 n := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have table : ∀ j : Fin 9, 2 ≤ j.val →
      padicValNat 3 (j.val.factorial) + 2*padicValNat 5 (j.val.factorial) ≤
        padicValNat 2 (j.val.factorial) ∧
      3*padicValNat 5 (j.val.factorial) ≤ padicValNat 2 (j.val.factorial) := by
    decide +kernel
  obtain ⟨s,hs,rfl⟩ := hj
  have h : (s.map Nat.factorial).prod ∣ ((Nat.factorial 8))^s.card ∧
      2^s.card ≤ (s.map Nat.factorial).prod ∧
      padicValNat 3 (s.map Nat.factorial).prod + 2*padicValNat 5 (s.map Nat.factorial).prod ≤
        padicValNat 2 (s.map Nat.factorial).prod ∧
      3*padicValNat 5 (s.map Nat.factorial).prod ≤ padicValNat 2 (s.map Nat.factorial).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      have ha := hs a (by simp)
      have hd : 2 ∣ a.factorial := Nat.dvd_factorial (by decide) ha
      have ha' := Nat.le_of_dvd (Nat.factorial_pos a) hd
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at hn ⊢
      have hs' : (s.map Nat.factorial).prod ≠ 0 := by simp [Nat.factorial_ne_zero]
      have hlt : a < 9 := by
        by_contra! hle
        have h1 := Nat.factorial_le hle
        have h2 := Nat.le_mul_of_pos_right a.factorial (Nat.pos_of_ne_zero hs')
        omega
      obtain ⟨d,l,f,g⟩ := ih (fun j hj => hs j (by simp [hj]))
        (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.factorial_pos a)) hn)
      have hsmall := table ⟨a,hlt⟩ ha
      simp only at hsmall
      rw [pow_succ', pow_succ' 2, padicValNat.mul (Nat.factorial_ne_zero _) hs',
        padicValNat.mul (Nat.factorial_ne_zero _) hs', padicValNat.mul (Nat.factorial_ne_zero _) hs']
      exact ⟨Nat.mul_dvd_mul (Nat.factorial_dvd_factorial (by omega)) d,
        Nat.mul_le_mul ha' l, by omega, by omega⟩
  refine ⟨h.1.trans (pow_dvd_pow _ ?_), h.2.2⟩
  by_contra! hl
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 19 ≤ s.card by omega)
  have := h.2.1
  norm_num [Nat.factorial] at hn
  omega

private lemma small {k : ℕ} (hl : 4 ≤ k) (hu : k ≤ 256) (hx : k ≠ 9)
    (hj : IsJordanPolya (k*(k-1))) : IsJordanPolya k := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht : (List.range 257).filter (fun x => decide (4 ≤ x ∧ x ≠ 9 ∧
      x*(x-1) ∣ 40320^18 ∧ (5 ∣ x*(x-1) → 120 ∣ x*(x-1)) ∧
      (7 ∣ x*(x-1) → 5040 ∣ x*(x-1)) ∧
      (25 ∣ x*(x-1) → 64 ∣ x*(x-1)) ∧
      (405 ∣ x*(x-1) → 32 ∣ x*(x-1)))) = [4,16] := by
    decide +kernel
  let n := k*(k-1)
  have hn : n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt : k*(k-1) < (Nat.factorial 9) := lt_of_le_of_lt
    (Nat.mul_le_mul hu (show k-1 ≤ 255 by omega)) (by decide)
  obtain ⟨hd,hb,hc⟩ := small_facts hj hlt
  have h25 (h : 25 ∣ n) : 64 ∣ n := by
    have := (padicValNat_dvd_iff_le (p := 5) (n:=2) hn).mp h
    apply (padicValNat_dvd_iff_le (p:=2) (n:=6) hn).mpr
    change 3 * padicValNat 5 n ≤ padicValNat 2 n at hc
    omega
  have h405 (h : 405 ∣ n) : 32 ∣ n := by
    have h3 := (padicValNat_dvd_iff_le (p := 3) (n:=4) hn).mp ((show 3^4 ∣ 405 by decide).trans h)
    have h5 := (padicValNat_dvd_iff_le (p := 5) (n:=1) hn).mp ((show 5^1 ∣ 405 by decide).trans h)
    apply (padicValNat_dvd_iff_le (p:=2) (n:=5) hn).mpr
    change padicValNat 3 n + 2 * padicValNat 5 n ≤ padicValNat 2 n at hb
    omega
  have he : k = 4 ∨ k = 16 := by
    have hh : k ∈ ([4,16] : List ℕ) := by
      rw [← ht, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hl, hx, hd, prime_factorial hj (by decide : Nat.Prime 5),
        prime_factorial hj (by decide : Nat.Prime 7), h25, h405⟩
    simpa using hh
  rcases he with rfl|rfl
  · exact jp_two_pow 2
  · exact jp_two_pow 4

private lemma two_primes {u : ℕ} (hu : 1 < u) (hn : ¬ IsPrimePow u) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ u ∧ q ∣ u := by
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd hu.ne'
  by_contra h
  apply hn
  refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp,hpu⟩, ?_⟩
  rintro q ⟨hq,hqu⟩
  rcases lt_trichotomy p q with l|l|l
  · exact (h ⟨p,q,hp,hq,l,hpu,hqu⟩).elim
  · exact l.symm
  · exact (h ⟨q,p,hq,hp,l,hqu,hpu⟩).elim

private lemma first_two {u v : ℕ} (hu : 256 ≤ u) (hv : 256 ≤ v)
    (huv : u+1 = v ∨ v+1 = u) (hj : IsJordanPolya (u*v))
    (h : IsPrimePow u) : ∃ a : ℕ, u = 2^a := by
  obtain ⟨p,a,hp,e⟩ := (isPrimePow_iff_pow_succ u).mp h
  rw [← Nat.prime_iff] at hp
  by_cases hp2 : p = 2
  · exact ⟨a+1, by rw [← e,hp2]⟩
  have he := odd_power hp hp2 (Nat.succ_pos a) (show 0 < v by omega)
    (by rw [e]; exact huv.symm) (by rwa [e])
  rw [e] at he
  omega

private lemma five_of_not_power {u v : ℕ} (hu : 1 < u) (hv : 2 ∣ v)
    (hco : Nat.Coprime u v) (hn : ¬ IsPrimePow u) (hj : IsJordanPolya (u*v)) :
    120 ∣ u*v := by
  obtain ⟨p,q,hp,hq,hlt,hpu,hqu⟩ := two_primes hu hn
  have hpn : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hpu hv) hco
  have h5 : 5 ≤ q := by
    have := hp.two_le
    by_contra! hle
    interval_cases q <;> norm_num at * <;> omega
  exact (Nat.factorial_dvd_factorial h5).trans (prime_factorial hj hq (dvd_mul_of_dvd_left hqu v))

private lemma two_mod (a : ℕ) : 2^a % 15 ∈ ([1,2,4,8] : List ℕ) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ih
    rcases ih with h|h|h|h <;> rw [h] <;> decide

private lemma neither {k : ℕ} (hk : 256 < k) (hj : IsJordanPolya (k*(k-1)))
    (hn : ¬ IsJordanPolya k) : ¬ IsPrimePow k ∧ ¬ IsPrimePow (k-1) := by
  have lo : 256 ≤ k-1 := by omega
  have co : Nat.Coprime k (k-1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have hk' : ¬ IsPrimePow k := by
    intro h
    obtain ⟨a,ha⟩ := first_two hk.le lo (.inr (by omega)) hj h
    exact hn (ha ▸ jp_two_pow a)
  refine ⟨hk',?_⟩
  intro h
  obtain ⟨a,ha⟩ := first_two lo hk.le (.inl (by omega)) (by rwa [mul_comm]) h
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha; omega
  have hd := five_of_not_power (by omega : 1 < k) (show 2 ∣ k-1 by rw [ha]; exact dvd_pow_self 2 ha0) co hk' hj
  have hm := two_mod a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hm' : Nat.Coprime (2^a) 15 := (show Nat.Coprime 2 15 by decide).pow_left a
  have hv : 15 ∣ k := by
    rw [← ha] at hm'
    exact hm'.symm.dvd_of_dvd_mul_right ((show 15 ∣ 120 by decide).trans hd)
  omega

private lemma four_primes {k : ℕ} (hk : 256 < k) (hj : IsJordanPolya (k*(k-1)))
    (ha : ¬ IsPrimePow k) (hb : ¬ IsPrimePow (k-1)) : 5040 ∣ k*(k-1) := by
  obtain ⟨p,q,hp,hq,hpq,hpk,hqk⟩ := two_primes (show 1 < k by omega) ha
  obtain ⟨r,s,hr,hs,hrs,hrk,hsk⟩ := two_primes (show 1 < k-1 by omega) hb
  have hc : Nat.Coprime k (k-1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have he {a b : ℕ} (ha : a.Prime) (ha' : a ∣ k) (hb' : b ∣ k-1) : a ≠ b :=
    fun h => (Nat.not_coprime_of_dvd_of_dvd ha.one_lt ha' (h.symm ▸ hb')) hc
  by_contra hn
  have hlt {x : ℕ} (hx : x.Prime) (hd : x ∣ k*(k-1)) : x = 2 ∨ x = 3 ∨ x = 5 := by
    have hh : x < 7 := by
      by_contra! h
      exact hn ((Nat.factorial_dvd_factorial h).trans (prime_factorial hj hx hd))
    interval_cases x <;> norm_num at *
  have h1 := he hp hpk hrk
  have h2 := he hp hpk hsk
  have h3 := he hq hqk hrk
  have h4 := he hq hqk hsk
  have hp' := hlt hp (dvd_mul_of_dvd_left hpk _)
  have hq' := hlt hq (dvd_mul_of_dvd_left hqk _)
  have hr' := hlt hr (dvd_mul_of_dvd_right hrk _)
  have hs' := hlt hs (dvd_mul_of_dvd_right hsk _)
  omega

/-- Below 11!, only the prime-indexed factorials up to 7! are needed. -/
private lemma short_basis {n : ℕ} (hj : IsJordanPolya n) (hn : ¬ 11 ∣ n) :
    ∃ a b c d : ℕ, n = 2^a * 6^b * 120^c * 5040^d := by
  obtain ⟨s,hs,rfl⟩ := hj
  clear hs
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp⟩
  | @cons j s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hn ⊢
    obtain ⟨a,b,c,d,he⟩ := ih (fun h => hn (dvd_mul_of_dvd_right h _))
    have hj : j < 11 := by
      by_contra! h
      exact hn (dvd_mul_of_dvd_left (Nat.dvd_factorial (by decide : 0 < 11) h) _)
    have hrep : ∃ w x y z : ℕ, j.factorial = 2^w * 6^x * 120^y * 5040^z := by
      interval_cases j
      · exact ⟨0,0,0,0,by decide⟩
      · exact ⟨0,0,0,0,by decide⟩
      · exact ⟨1,0,0,0,by decide⟩
      · exact ⟨0,1,0,0,by decide⟩
      · exact ⟨2,1,0,0,by decide⟩
      · exact ⟨0,0,1,0,by decide⟩
      · exact ⟨0,1,1,0,by decide⟩
      · exact ⟨0,0,0,1,by decide⟩
      · exact ⟨3,0,0,1,by decide⟩
      · exact ⟨1,2,0,1,by decide⟩
      · exact ⟨0,1,1,1,by decide⟩
    obtain ⟨w,x,y,z,h⟩ := hrep
    refine ⟨w+a, x+b, y+c, z+d, ?_⟩
    rw [he,h,pow_add,pow_add,pow_add,pow_add]
    ac_rfl

/-- In a consecutive pair with this support the odd member has to be divisible by 3. -/
private lemma triple_on_odd {u v a b c d : ℕ} (hu : 1 < u) (hv : 1 < v)
    (huv : u+1 = v ∨ v+1 = u) (ho : ¬ 2 ∣ u)
    (he : u*v = 2^a * 6^b * 120^c * 5040^d) (hd : 0 < d) : 3 ∣ u := by
  by_contra hn
  let L : ℕ := 2^a * 6^b * 24^c * 144^d
  let R : ℕ := 5^c * 35^d
  have hL : u*v = L*R := by
    rw [he, show (120:ℕ) = 24*5 by decide, show (5040:ℕ) = 144*35 by decide,
      mul_pow, mul_pow]
    dsimp [L,R]
    ring
  have h23 : Nat.Coprime u 6 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm)
  have hc : Nat.Coprime u L := by
    have hc2 := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm
    have hc24 : Nat.Coprime u 24 := h23.mul_right (hc2.pow_right 2)
    have hc144 : Nat.Coprime u 144 := hc24.mul_right h23
    exact (((hc2.pow_right a).mul_right (h23.pow_right b)).mul_right
      (hc24.pow_right c)).mul_right (hc144.pow_right d)
  have hlu := Nat.le_of_dvd (show 0 < R by unfold R; positivity)
    (hc.dvd_of_dvd_mul_left (show u ∣ L*R by rw [← hL]; simp))
  have hlv := Nat.le_of_dvd (show 0 < v by omega)
    (hc.symm.dvd_of_dvd_mul_left (show L ∣ u*v by rw [hL]; simp))
  have hh : 2*R ≤ L := by
    obtain ⟨e,he'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    unfold L R
    rw [he', pow_succ, pow_succ]
    have h1 : 5^c ≤ 2^a * 6^b * 24^c :=
      (Nat.pow_le_pow_left (by decide : 5 ≤ 24) c).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have h2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by decide : 35 ≤ 144) e)
    convert Nat.mul_le_mul h2 (by decide : 70 ≤ 144) using 1 <;> ring
  omega

private lemma cancel_two {k : ℕ} {s : Multiset ℕ} (hk : 3 ≤ k)
    (hs : ∀ j ∈ s, 2 ≤ j ∧ j < k) (hprod : (s.map Nat.factorial).prod = k.factorial)
    (hh : k-2 ∈ s) : IsJordanPolya (k*(k-1)) := by
  refine ⟨s.erase (k-2),fun j hj => (hs j (Multiset.mem_of_mem_erase hj)).1,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k-2))
  rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase hh, hprod]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [show 2+n = n+2 by omega, Nat.factorial_succ, Nat.factorial_succ]
  simp only [Nat.add_sub_cancel, show n+2-1 = n+1 by omega]
  ring

/-- No mixed pair on the four-prime support. -/
def H1 : Prop :=
  ∀ k a b c d : ℕ, 256 < k → 0 < d →
    ¬ IsPrimePow k → ¬ IsPrimePow (k-1) →
    3 ∣ (if 2 ∣ k then k-1 else k) →
    k*(k-1) ≠ 2^a * 6^b * 120^c * 5040^d

/-- Only longer supports passing every weighted valuation test remain. -/
def H2 : Prop :=
  ∀ k : ℕ, 256 < k → Nat.factorial 11 ∣ k*(k-1) →
    ¬ IsPrimePow k → ¬ IsPrimePow (k-1) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
      q/p * padicValNat q (k*(k-1)) ≤ padicValNat p (k*(k-1))) →
    IsJordanPolya (k*(k-1)) → IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a001013_R1_H2_R2.H2 := by
  intro h1 h2 k s hk h9 hs hprod _ hh _
  have hj := cancel_two hk hs hprod hh
  have hk4 : 4 ≤ k := by have := (hs _ hh).1; omega
  by_cases hu : k ≤ 256
  · exact small hk4 hu h9 hj
  have hl := Nat.lt_of_not_ge hu
  by_contra hn
  obtain ⟨ha,hb⟩ := neither hl hj hn
  by_cases h11 : 11 ∣ k*(k-1)
  · exact hn (h2 k hl (prime_factorial hj (by decide : Nat.Prime 11) h11)
      ha hb (fun _ _ hp hq hpq => weighted hj hp hq hpq) hj)
  have h7 : 7 ∣ k*(k-1) :=
    (show 7 ∣ 5040 by decide).trans (four_primes hl hj ha hb)
  obtain ⟨a,b,c,d,he⟩ := short_basis hj h11
  have hd : 0 < d := by
    by_contra! hle
    rw [he,show d = 0 by omega,pow_zero,mul_one] at h7
    have hp : Nat.Prime 7 := by decide
    simp only [hp.dvd_mul] at h7
    rcases h7 with (h|h)|h
    · exact (by decide : ¬7 ∣ 2) (hp.dvd_of_dvd_pow h)
    · exact (by decide : ¬7 ∣ 6) (hp.dvd_of_dvd_pow h)
    · exact (by decide : ¬7 ∣ 120) (hp.dvd_of_dvd_pow h)
  refine h1 k a b c d hl hd ha hb ?_ he
  split
  · exact triple_on_odd (by omega : 1 < k-1) (by omega : 1 < k) (.inl (by omega))
      (by omega) (by rw [mul_comm]; exact he) hd
  · exact triple_on_odd (by omega : 1 < k) (by omega : 1 < k-1) (.inr (by omega))
      (by omega) he hd

private lemma jp_mul {x y : ℕ} (hx : IsJordanPolya x) (hy : IsJordanPolya y) :
    IsJordanPolya (x*y) := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  refine ⟨s+t,?_,by simp⟩
  intro j hj
  exact (Multiset.mem_add.mp hj).elim (hs j) (ht j)

private lemma fac_power {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    IsJordanPolya (p.factorial^e) :=
  ⟨Multiset.replicate e p, fun j h => le_trans hp (le_of_eq
    (Multiset.eq_of_mem_replicate h).symm), by simp⟩

private lemma recover {k : ℕ} (h : OMA.R_oeis_a001013_R1_H2_R2.H2) (hk : 256 < k)
    (hb : ¬ IsPrimePow (k-1)) (hj : IsJordanPolya (k*(k-1))) : IsJordanPolya k := by
  obtain ⟨s,hs,hprod⟩ := hj
  have hn : ¬ (k-1).Prime := by
    intro hp
    exact hb ⟨k-1,1,Nat.prime_iff.mp hp,by decide,by simp⟩
  have hbig : k*(k-1) < (k-1).factorial := by
    have hl : k < (k-2).factorial := by
      have ht : k-3 ≤ (k-3).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by omega) le_rfl)
      have hd : (k-2).factorial = (k-2)*(k-3).factorial := by
        simpa [show k-3+1 = k-2 by omega] using (Nat.factorial_succ (k-3))
      rw [hd]
      nlinarith [Nat.mul_le_mul_left (k-2) ht, Nat.sub_add_cancel (show 3 ≤ k by omega),
        Nat.sub_add_cancel (show 2 ≤ k by omega)]
    have hd : (k-1).factorial = (k-1)*(k-2).factorial := by
      simpa [show k-2+1 = k-1 by omega] using (Nat.factorial_succ (k-2))
    rw [hd,mul_comm k]
    exact Nat.mul_lt_mul_of_pos_left hl (by omega)
  have hlo (j : ℕ) (hj : j ∈ s) : j < k-1 := by
    have hd : j.factorial ∣ k*(k-1) := by
      rw [← hprod]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj)
    exact lt_of_not_ge (fun hj' => (not_lt.mpr ((Nat.factorial_le hj').trans
      (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd))) hbig)
  apply h k ((k-2) ::ₘ s) (by omega) (by omega) _ _ _ (by simp) hn
  · intro j hj
    rcases Multiset.mem_cons.mp hj with rfl|hs'
    · omega
    · exact ⟨hs j hs',by have := hlo j hs'; omega⟩
  · rw [Multiset.map_cons, Multiset.prod_cons,hprod]
    have h1 := Nat.factorial_succ (k-1)
    have h2 := Nat.factorial_succ (k-2)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
    rw [show k-2+1 = k-1 by omega] at h2
    rw [h1,h2]
    ring
  · intro he
    rcases Multiset.mem_cons.mp he with he|hs'
    · omega
    · exact (lt_irrefl _ (hlo _ hs'))

/-- Neither residual condition strengthens the original gap-two assertion. -/
theorem necessary : OMA.R_oeis_a001013_R1_H2_R2.H2 → H1 ∧ H2 := by
  intro h
  constructor
  · intro k a b c d hk hd ha hb ho he
    have hj : IsJordanPolya (k*(k-1)) := by
      rw [he]
      exact jp_mul (jp_mul (jp_mul (jp_two_pow a) (fac_power (p:=3) (by decide) b))
        (fac_power (p:=5) (by decide) c)) (fac_power (p:=7) (by decide) d)
    have hkj := recover h hk hb hj
    obtain ⟨p,q,hp,hq,hlt,hpk,hqk⟩ := two_primes (show 1 < k by omega) ha
    have h6 : 6 ∣ k := (Nat.factorial_dvd_factorial
      (show 3 ≤ q by have := hp.two_le; omega)).trans (prime_factorial hkj hq hqk)
    rw [if_pos (show 2 ∣ k by omega)] at ho
    omega
  · intro k hk _ _ hb _ hj
    exact recover h hk hb hj

end OMA.R_oeis_a001013_R1_H2_R2_H2_R1
