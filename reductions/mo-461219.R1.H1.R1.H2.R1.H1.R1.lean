import OMAReductions.R_mo_461219_R1_H1_R1_H2_R1
import Mathlib

/-!
# An effective bound in terms of the odd part for MO 461219

This refines the multiple-of-four branch of @josephabickel's reduction
`mo-461219.R1.H1.R1.H2.R1`, https://lefttosolve.com/r/15064#reductions/mo-461219.R1.H1.R1.H2.R1.lean.
The original question is https://mathoverflow.net/questions/461219.

Write n = 2^k m with m odd, let N = 2n+1, and write V(t) for the largest
power of two dividing σ(t). Put D = τ(N), the number of divisors of N.
The core result here is an explicit cutoff for *every* fixed odd part m.

* For odd t, V(t) ≤ 2t. Only a Mersenne prime can make a local loss.
  The product of (p+1)/p over such primes is at most two by telescoping.
* For N on the plus side, D V(N) ≤ 4(m+1)N. Indeed the odd parts of
  prime-power divisor sums absorb the local divisor counts, except at 3
  and at Mersenne primes. Each exceptional p satisfies p+1 ≤ 2m+2.
* The original divisibility forces 2^(2k) to divide V(2n−1)V(N).
  Thus N ≤ 8m² V(N), and combining the inequalities gives D ≤ 32m²(m+1).
* For any d dividing N, σ(N)d − (N−1)σ(d) is positive and divisible by
  the common power of two in N−1 and V(N). This gives a lower bound
  N/(8m²) for the gap. Taking successive least common multiples with
  missing divisors now gives N ≤ (16m²(D+1))^(2^D).

The theorem `power_of_two` handles m = 1 completely in this branch.
It also applies to the powers of two in the parallel prime-power branch
`mo-461219.R2.H1` discussed in PRs #250198 and #272150.

For m > 1, the bound gives a finite search for each m. Two infinite families
remain as m varies, according to whether m has one prime divisor or several.
-/

namespace OMA.R_mo_461219_R1_H1_R1_H2_R1_H1_R1

open Finset Nat ArithmeticFunction

private theorem double_geom (p r : ℕ) :
    ∑ i ∈ range (2*r), p^i = (p+1) * ∑ i ∈ range r, (p^2)^i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, pow_succ, pow_mul]
    ring

/-- The odd part of a geometric sum dominates its length by a factor
5/4, except for one term or a sum of two terms which is a power of two.
Doubling the length squares the base in the shorter sum. The stronger
bound at square bases supplies the factor lost in that doubling. -/
private theorem odd_geom (r p : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) (ho : Odd p) :
    ∃ a b : ℕ, Odd b ∧ (∑ i ∈ range r, p^i) = 2^a*b ∧
      (r = 1 ∨ (r = 2 ∧ b = 1) ∨ 5*r ≤ 4*b) ∧
      (p % 4 = 1 → 9 ≤ p → r = 1 ∨ 5*r ≤ 2*b) := by
  induction r using Nat.strong_induction_on generalizing p with
  | h r ih =>
    by_cases h : Odd r
    · have hodd : Odd (∑ i ∈ range r, p^i) := by
        rw [odd_sum_iff_odd_card_odd]
        simpa [ho.pow] using h
      refine ⟨0, _, hodd, by simp, ?_⟩
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      have hl : s*p+1 ≤ ∑ i ∈ range (s+1), p^i := by
        rw [sum_range_succ', pow_zero]
        apply Nat.add_le_add_right
        calc
          _ = ∑ _i ∈ range s, p := by simp
          _ ≤ _ := sum_le_sum fun _ _ => Nat.le_self_pow (by omega) _
      rw [Nat.succ_eq_add_one]
      constructor
      · have := Nat.mul_le_mul_left s hp
        omega
      · intro _ h9
        have := Nat.mul_le_mul_left s h9
        omega
    obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp h
    have he : r = 2*s := by omega
    have hfour : p^2 % 4 = 1 := by
      obtain ⟨q, hq⟩ := ho
      rw [hq, show (2*q+1)^2 = 4*(q*q+q)+1 by ring]
      omega
    obtain ⟨a, b, hb, hsum, _, hrb⟩ := ih s (by omega) (p^2) (by omega) (by nlinarith) ho.pow
    have hsb := hrb hfour (by nlinarith)
    have ha : ∃ c d : ℕ, Odd d ∧ p+1 = 2^c*d ∧ (p%4=1 → 9 ≤ p → 5 ≤ d) := by
      by_cases hp4 : p%4 = 1
      · refine ⟨1, (p+1)/2, Nat.odd_iff.mpr (by omega), ?_, fun _ _ => by omega⟩
        norm_num
        omega
      obtain ⟨c,d,hd,hd'⟩ := Nat.exists_eq_two_pow_mul_odd (show p+1 ≠ 0 by omega)
      exact ⟨c,d,hd,hd',fun h' => (hp4 h').elim⟩
    obtain ⟨c,d,hd,hpd,h2⟩ := ha
    refine ⟨c+a, d*b, hd.mul hb, ?_, ?_, ?_⟩
    · rw [he, double_geom, hsum, hpd, pow_add]
      ring
    · have hd1 := Nat.odd_iff.mp hd
      have hb1 := Nat.odd_iff.mp hb
      have hdb : b ≤ d*b := Nat.le_mul_of_pos_left _ (by omega)
      rcases hsb with h | h
      · by_cases eq : d*b = 1
        · exact Or.inr (Or.inl ⟨by omega, eq⟩)
        have := Nat.odd_iff.mp (hd.mul hb)
        omega
      · omega
    · intro h4 h9
      have hb1 := Nat.odd_iff.mp hb
      have hdb := Nat.mul_le_mul_right b (h2 h4 h9)
      omega

private theorem hscale {p e a b f : ℕ} (hp : p.Prime)
    (heq : sigma 1 (p^e) = 2^a*b) (hf : f+1 ≤ p) : f*(2^a*b) ≤ (f+1)*p^e := by
  rw [sigma_one_apply_prime_pow hp] at heq
  have hgeom := geom_sum_mul_add (p-1) (e+1)
  have := hp.two_le
  rw [Nat.sub_add_cancel (by omega), heq, pow_succ] at hgeom
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
  rw [Nat.mul_assoc, Nat.mul_assoc (f+1)]
  have hc : f*p ≤ (f+1)*(p-1) := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ p)
    nlinarith
  nlinarith [Nat.mul_le_mul_left (p^e) hc]

/-- Prime-power estimates. The only possible loss is a single Mersenne prime. -/
private theorem local_cost {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e) :
    ∃ a b : ℕ, Odd b ∧ sigma 1 (p^e) = 2^a*b ∧
      (b = 1 → e = 1 ∧ p+1 = 2^a) ∧ (b ≠ 1 → 2*2^a ≤ p^e) ∧
      (e+1)*2^a*(if p = 3 ∨ b = 1 then p else 1) ≤
        p^e*(if p = 3 ∨ b = 1 then 2*(p+1) else 1) := by
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨a,b,hb,hgeo,hterm,_⟩ := odd_geom (e+1) p (by omega) hp3 ho
  have hb' := Nat.odd_iff.mp hb
  have hs : sigma 1 (p^e) = 2^a*b := by rw [sigma_one_apply_prime_pow hp]; exact hgeo
  have hsmall := hscale hp hs (f := 2) hp3
  have hbad (h : b = 1) : e = 1 ∧ p+1 = 2^a := by
    have he1 : e = 1 := by omega
    subst e
    simp [h, sum_range_succ, add_comm] at hgeo
    exact ⟨rfl, hgeo⟩
  refine ⟨a,b,hb,hs,hbad,?_,?_⟩
  · intro hn
    have h3 : 3 ≤ b := by omega
    have h := Nat.mul_le_mul_left (2^a) h3
    omega
  by_cases hn : b = 1
  · obtain ⟨he1, heq⟩ := hbad hn
    rw [if_pos (Or.inr hn), if_pos (Or.inr hn), he1, pow_one, ← heq]
    apply le_of_eq
    ring
  have hterm' : 5*(e+1) ≤ 4*b := by omega
  by_cases h3 : p = 3
  · rw [if_pos (Or.inl h3), if_pos (Or.inl h3)]
    have hu : (e+1)*2^a ≤ 2*p^e := calc
      _ ≤ b*2^a := Nat.mul_le_mul_right _ (by omega)
      _ = 2^a*b := Nat.mul_comm _ _
      _ ≤ _ := by omega
    apply (Nat.mul_le_mul_right _ hu).trans
    rw [show 2*p^e*p = p^e*(2*p) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [if_neg (not_or.mpr ⟨h3, hn⟩), if_neg (not_or.mpr ⟨h3, hn⟩), mul_one, mul_one]
    have h5 := hscale hp hs (f := 4) (by have := Nat.odd_iff.mp ho; omega)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
    calc
      _ = 5*(e+1)*2^a := (Nat.mul_assoc _ _ _).symm
      _ ≤ 4*b*2^a := Nat.mul_le_mul_right _ hterm'
      _ = 4*(2^a*b) := by ring
      _ ≤ _ := h5

/-- For distinct p with p+1 powers of two, telescoping controls the
product of the ratios (p+1)/p, as well as the number of such primes. -/
private theorem mersenne_chain (s : Finset ℕ)
    (hs : ∀ p ∈ s, 3 ≤ p ∧ ∃ a : ℕ, p+1 = 2^a)
    (z : ℕ) (hz : 2 ≤ z) (hb : ∀ p ∈ s, p+1 ≤ z) :
    2^s.card ≤ z ∧ z*(∏ p ∈ s, (p+1)) + 2*(∏ p ∈ s, p) ≤ 2*z*(∏ p ∈ s, p) := by
  induction s using Finset.induction_on_max generalizing z with
  | empty => simp; omega
  | insert p s hmax ih =>
    have hn : p ∉ s := fun h => lt_irrefl _ (hmax _ h)
    obtain ⟨hp, a, ha⟩ := hs p (mem_insert_self _ _)
    have hpz := hb p (mem_insert_self _ _)
    obtain ⟨d,rfl⟩ : ∃ d, a = d+1 := by
      cases a with
      | zero => simp at ha; omega
      | succ d => exact ⟨d,rfl⟩
    have hg (q : ℕ) (hq : q ∈ s) : q+1 ≤ 2^d := by
      obtain ⟨_,i,hi⟩ := hs q (mem_insert_of_mem hq)
      have hi' : i < d+1 := by
        by_contra! h
        have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
        have := hmax q hq
        omega
      rw [hi]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨hcard, hprod⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
      (2^d) (by rw [pow_succ] at ha; omega) hg
    rw [card_insert_of_notMem hn, prod_insert hn, prod_insert hn]
    rw [pow_succ] at ha
    constructor
    · rw [pow_succ]
      omega
    · have hstep : (p+1)*(∏ q ∈ s, (q+1)) + 2*(∏ q ∈ s, q) ≤ 2*p*(∏ q ∈ s, q) := by
        nlinarith [congrArg (fun t => t * ∏ q ∈ s, (q+1)) ha,
          congrArg (fun t => t * ∏ q ∈ s, q) ha]
      calc
        _ ≤ z*((p+1)*(∏ q ∈ s, (q+1))) + 2*(z*(∏ q ∈ s, q)) := by gcongr; omega
        _ = z*((p+1)*(∏ q ∈ s, (q+1)) + 2*(∏ q ∈ s, q)) := by ring
        _ ≤ z*(2*p*(∏ q ∈ s, q)) := Nat.mul_le_mul_left _ hstep
        _ = _ := by ring

/-- Every Mersenne divisor on the plus side is bounded by the odd part. -/
private theorem small_mersenne {k m p a : ℕ} (hp : 0 < p) (ha : p+1 = 2^a)
    (hd : p ∣ 2^k*m + 1) : p+1 ≤ 2*m+2 := by
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,pow_zero] at ha; omega)
  obtain ⟨j,hj,hjk⟩ : ∃ j < a, a ∣ k+j := by
    by_cases h : k%a = 0
    · exact ⟨0, ha0, Nat.dvd_of_mod_eq_zero h⟩
    · refine ⟨a-(k%a), by omega, (k/a+1), ?_⟩
      have := Nat.mod_add_div k a
      have := Nat.mod_lt k ha0
      rw [Nat.mul_add, Nat.mul_one]
      omega
  have hpow : 2^(k+j) ≡ 1 [MOD p] := by
    have h : 2^a ≡ 1 [MOD p] := by rw [← ha]; simp [Nat.ModEq]
    obtain ⟨b,hb⟩ := hjk
    rw [hb, pow_mul]
    simpa using h.pow b
  have hplus : p ∣ m + 2^j := by
    have hm : 2^(k+j)*m + 2^j ≡ m + 2^j [MOD p] := by
      simpa using (hpow.mul_right m).add_right (2^j)
    apply (hm.dvd_iff (dvd_refl _)).mp
    rw [show 2^(k+j)*m + 2^j = (2^k*m+1)*2^j by ring]
    exact dvd_mul_of_dvd_left hd _
  have hle := Nat.le_of_dvd (show 0 < m + 2^j by positivity) hplus
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ a from hj)
  rw [pow_succ] at hu
  omega

/-- For odd N, the 2-part of σ(N) is at most 2N. On the plus side,
multiplying the local costs bounds the divisor count in terms of this same part. -/
private theorem two_part {N : ℕ} (hN : Odd N) :
    ∃ a b : ℕ, Odd b ∧ sigma 1 N = 2^a*b ∧ 2^a ≤ 2*N ∧
      (∀ j : ℕ, 1 < N → N+1 = 2^j → ¬ N.Prime → 2^a ≤ N) ∧
      ∀ k m : ℕ, N = 2^k*m+1 → N.divisors.card*2^a ≤ (4*(m+1))*N := by
  have hn : N ≠ 0 := by have := Nat.odd_iff.mp hN; omega
  have h3 (p : ℕ) (hp : p ∈ N.primeFactors) : 3 ≤ p := by
    have := (prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
    omega
  have hc (p : ℕ) (hp : p ∈ N.primeFactors) :=
    local_cost (prime_of_mem_primeFactors hp) (h3 p hp)
      ((prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (dvd_of_mem_primeFactors hp))
  choose! a b ho heq hbad hgood hcost using hc
  let s := N.primeFactors.filter (fun p => p = 3 ∨ b p = 1)
  have hs (p : ℕ) (hp : p ∈ s) : 3 ≤ p ∧ ∃ c : ℕ, p+1 = 2^c := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    refine ⟨h3 p hp, ?_⟩
    rcases hb with rfl | hb
    · exact ⟨2,rfl⟩
    · exact ⟨a p, (hbad p hp hb).2⟩
  have hprod : (∏ p ∈ N.primeFactors, p^N.factorization p) = N :=
    (Nat.prod_primeFactors_pow_factorization hn).symm
  have hodd : Odd (∏ p ∈ N.primeFactors, b p) := by
    apply Nat.coprime_two_left.mp
    exact Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (ho p hp))
  let A := ∑ p ∈ N.primeFactors, a p
  let T := N.primeFactors.filter (fun p => b p ≠ 1)
  have he : sigma 1 N = 2^A * ∏ p ∈ N.primeFactors, b p := by
    unfold A
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib,
      isMultiplicative_sigma.multiplicative_factorization _ hn]
    exact prod_congr N.support_factorization heq
  have htel := (mersenne_chain s hs (N+1) (by omega)
      (fun p hp => Nat.add_le_add_right
        (Nat.le_of_dvd (by omega) (dvd_of_mem_primeFactors (mem_filter.mp hp).1)) 1)).2
  have htel' : (∏ p ∈ s, (p+1)) ≤ 2*∏ p ∈ s, p := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos N)
    rw [show (N+1)*(2*∏ p ∈ s, p) = 2*(N+1)*(∏ p ∈ s, p) by ring]
    exact (Nat.le_add_right _ _).trans htel
  have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p hp => lt_of_lt_of_le (by decide) (hs p hp).1
  have hV : 2^T.card*2^A ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ N * (∏ p ∈ s, (p+1)) := by
        conv_rhs => lhs; rw [← hprod]
        unfold s A
        rw [← prod_const, show T = N.primeFactors.filter (fun p => b p ≠ 1) from rfl,
          ← prod_pow_eq_pow_sum, prod_filter, prod_filter, prod_filter,
          ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        by_cases h : b p = 1
        · obtain ⟨he1,hp'⟩ := hbad p hp h
          rw [if_neg (not_not.mpr h), one_mul, if_pos (Or.inr h), if_pos (Or.inr h),
            he1, pow_one, hp', Nat.mul_comm]
        · rw [if_pos h]
          apply (Nat.mul_le_mul_right _ (hgood p hp h)).trans
          apply Nat.mul_le_mul_left
          split <;> omega
      _ ≤ N*(2*∏ p ∈ s, p) := Nat.mul_le_mul_left _ htel'
      _ = _ := by ring
  have hv : 2^A ≤ 2*N :=
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hV
  refine ⟨A, _, hodd, he, hv, ?_, ?_⟩
  · intro j hj hj' hnp
    by_cases h : T.Nonempty
    · have h2 := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ T.card from card_pos.mpr h)
      have := (Nat.mul_le_mul_right (2^A) h2).trans hV
      omega
    · have hall : ∏ p ∈ N.primeFactors, b p = 1 := by
        refine prod_eq_one fun p hp => ?_
        by_contra hb
        exact h ⟨p, mem_filter.mpr ⟨hp,hb⟩⟩
      rw [hall, mul_one, sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self] at he
      have hsum : 0 < ∑ t ∈ N.properDivisors, t := by
        apply lt_of_lt_of_le (by decide : 0 < 1)
        exact single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _)
          (one_mem_properDivisors_iff_one_lt.mpr hj)
      have hne := mt sum_properDivisors_eq_one_iff_prime.mp hnp
      have hjA : 2^j < 2^A := by omega
      have hjA' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hjA
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ A from hjA')
      rw [pow_succ] at hh
      omega
  · intro k m hkm
    have hs' (p : ℕ) (hp : p ∈ s) : p+1 ≤ 2*m+2 := by
      have hd := dvd_of_mem_primeFactors (mem_filter.mp hp).1
      rw [hkm] at hd
      obtain ⟨h,_,ha⟩ := hs p hp
      exact small_mersenne (by omega) ha hd
    have hb := (mersenne_chain s hs (2*m+2) (by omega) hs').1
    have hmul := Finset.prod_le_prod (s := N.primeFactors) (fun _ _ => Nat.zero_le _) hcost
    have hinit : N.divisors.card*2^A*(∏ p ∈ s,p) ≤ N*(∏ p ∈ s,2*(p+1)) := by
      rw [Nat.card_divisors hn]
      conv_rhs => lhs; rw [← hprod]
      unfold A s
      rw [← prod_pow_eq_pow_sum, prod_filter, prod_filter, ← prod_mul_distrib,
        ← prod_mul_distrib, ← prod_mul_distrib]
      exact hmul
    rw [prod_mul_distrib, prod_const] at hinit
    apply Nat.le_of_mul_le_mul_right _ hpos
    apply hinit.trans
    exact (Nat.mul_le_mul_left N (Nat.mul_le_mul hb htel')).trans (by apply le_of_eq; ring)

/-- Every proper partial sum has a strictly positive integral gap, divisible by
the common power of two in N−1 and σ(N). -/
private theorem scaled_gap {N m k a b : ℕ} (hm : 0 < m)
    (hN : N = 2^(k+1)*m + 1) (hs : sigma 1 N = 2^a*b)
    (hA : N ≤ 8*m^2*2^a) (d : ℕ) (hd : d ∈ N.divisors) :
    N ≤ 8*m^2*((∑ t ∈ N.divisors, t)*d - (N-1)*(∑ t ∈ d.divisors, t)) := by
  let G := (∑ t ∈ N.divisors, t)*d - (N-1)*(∑ t ∈ d.divisors, t)
  have hn := (mem_divisors.mp hd).2
  have sub := divisors_subset_of_dvd hn (mem_divisors.mp hd).1
  have hpos : 0 < G := by
    have hu : N*(∑ t ∈ d.divisors, t) ≤ (∑ t ∈ N.divisors, t)*d := by
      rw [← sum_div_divisors N (fun t => t), ← sum_div_divisors d (fun t => t),
        sum_mul, mul_sum]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
      apply le_of_eq
      refine sum_congr rfl fun t ht => ?_
      apply Nat.eq_of_mul_eq_mul_right (pos_of_mem_divisors ht)
      rw [mul_assoc, Nat.div_mul_cancel (mem_divisors.mp ht).1,
        mul_right_comm (N/t), Nat.div_mul_cancel (mem_divisors.mp (sub ht)).1]
    have hsum : 0 < ∑ t ∈ d.divisors, t := by
      apply lt_of_lt_of_le (pos_of_mem_divisors hd)
      exact single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self _ (pos_of_mem_divisors hd).ne')
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (by omega) hsum) hu)
  have hcommon : 2^min a (k+1) ∣ G := by
    apply Nat.dvd_sub
    · apply dvd_mul_of_dvd_left
      rw [← sigma_one_apply, hs]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (min_le_left _ _)) _
    · apply dvd_mul_of_dvd_left
      rw [hN, Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (min_le_right _ _)) _
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hcommon))
  rcases le_total a (k+1) with h | h
  · rw [min_eq_left h]; exact hA
  · rw [min_eq_right h, hN]
    have hfactor : m+1 ≤ 8*m^2 := by nlinarith
    have hw := Nat.mul_le_mul_right (2^(k+1)) hfactor
    rw [add_mul, one_mul, Nat.mul_comm m] at hw
    have := Nat.two_pow_pos (k+1)
    omega

private theorem totient_twos {n k m : ℕ} (h : n = 2^k*m) :
    2^(2*k) ∣ 2*n*Nat.totient n := by
  cases k with
  | zero => simp
  | succ k =>
    have hd : 2^(k+1) ∣ n := ⟨m,h⟩
    have ht := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k), Nat.succ_sub_one] at ht
    norm_num at ht
    rw [show 2*(k.succ) = 1+(k+1)+k by omega, pow_add, pow_add, pow_one]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ hd) ht

/-- Each new divisor is at most linear in the lcm of the ones already present.
Compare the sum over divisors of d with the whole sum, after reversing the latter. -/
private theorem bound_by_divisors {N K W : ℕ} (hN : 2 ≤ N) (hK : N.divisors.card ≤ K)
    (hW : 0 < W) (hgap : ∀ d ∈ N.divisors, N ≤ W * ((∑ t ∈ N.divisors, t)*d -
      (N-1)*(∑ t ∈ d.divisors, t))) : N ≤ (2*W*(K+1))^(2^K) := by
  let C := 2*W*(K+1)
  have hc : 0 < C := by unfold C; positivity
  have hn : N ≠ 0 := by omega
  have step (d : ℕ) (hd : d ∈ N.divisors) :
      ∃ t ∈ N.divisors, ¬ t ∣ d ∧ t ≤ C*d ∨ N ≤ C*d := by
    have dd := (mem_divisors.mp hd).1
    have dp := pos_of_mem_divisors hd
    have sub := divisors_subset_of_dvd hn dd
    by_cases small : N ≤ C*d
    · exact ⟨d,hd,Or.inr small⟩
    by_contra! h
    let T := N.divisors \ d.divisors
    have ht (t : ℕ) (ht : t ∈ T) : C*(N/t*d) ≤ N := by
      obtain ⟨htn,htd⟩ := mem_sdiff.mp ht
      have hb : C*d < t :=
        (h t htn).1 (fun e => htd (mem_divisors.mpr ⟨e,dp.ne'⟩))
      calc
        _ = (C*d)*(N/t) := by ring
        _ ≤ t*(N/t) := Nat.mul_le_mul_right _ hb.le
        _ ≤ N := Nat.mul_div_le N t
    let S := ∑ t ∈ d.divisors, t
    let U := ∑ t ∈ T, N/t*d
    have hu : C*U ≤ K*N := by
      unfold U
      rw [mul_sum]
      exact (sum_le_card_nsmul _ _ N (fun t h' => ht t h')).trans (by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hK))
    have hs : C*S < (K+1)*N := by
      calc
        _ ≤ C*(d.divisors.card*d) := by
          apply Nat.mul_le_mul_left
          simpa only [smul_eq_mul] using
            (sum_le_card_nsmul d.divisors (fun t => t) d (fun _ h' => Nat.le_of_dvd dp (mem_divisors.mp h').1))
        _ = d.divisors.card*(C*d) := by ring
        _ ≤ K*(C*d) := Nat.mul_le_mul_right _ ((card_le_card sub).trans hK)
        _ < (K+1)*N := Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have e : (∑ t ∈ N.divisors, t)*d = U + N*S := by
      rw [← sum_div_divisors N (fun t => t), ← sum_sdiff sub, add_mul, sum_mul, sum_mul]
      change U + _ = U + _
      congr 1
      unfold S
      rw [← sum_div_divisors d (fun t => t), mul_sum]
      refine sum_congr rfl fun t ht' => ?_
      apply Nat.eq_of_mul_eq_mul_right (pos_of_mem_divisors ht')
      rw [mul_right_comm, Nat.div_mul_cancel (mem_divisors.mp (sub ht')).1,
        mul_assoc, Nat.div_mul_cancel (mem_divisors.mp ht').1]
    have g : N ≤ W*(U+S) := by
      have g := hgap d hd
      rw [e] at g
      have e' : N*S = (N-1)*S + S := by
        calc
          N*S = (N-1+1)*S := by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
          _ = _ := by ring
      change N ≤ W*(U + N*S - (N-1)*S) at g
      rwa [e', add_left_comm, Nat.add_sub_cancel_left] at g
    have bad : 2*(K+1)*N ≤ C*(U+S) := by
      calc
        _ ≤ 2*(K+1)*(W*(U+S)) := Nat.mul_le_mul_left _ g
        _ = C*(U+S) := by unfold C; ring
    rw [mul_add] at bad
    nlinarith
  have loop (i : ℕ) : ∃ d ∈ N.divisors, C*d ≤ C^(2^i) ∧ (N ≤ C*d ∨ i < d.divisors.card) := by
    induction i with
    | zero =>
      refine ⟨1, mem_divisors.mpr ⟨one_dvd _,hn⟩, by simp, Or.inr ?_⟩
      simp
    | succ i ih =>
      obtain ⟨d,hd,hdc,hdi⟩ := ih
      have dp := pos_of_mem_divisors hd
      have big : C*d ≤ C^(2^(i+1)) :=
        hdc.trans (Nat.pow_le_pow_right hc (Nat.pow_le_pow_right (by decide) (by omega)))
      by_cases good : N ≤ C*d
      · exact ⟨d,hd,big,Or.inl good⟩
      obtain ⟨t,ht,ht'⟩ := step d hd
      obtain ⟨hnd,hbd⟩ := ht'.resolve_right good
      have hl := Nat.lcm_dvd (mem_divisors.mp hd).1 (mem_divisors.mp ht).1
      have lp := Nat.pos_of_dvd_of_pos hl (by omega : 0 < N)
      refine ⟨Nat.lcm d t, mem_divisors.mpr ⟨hl,hn⟩, ?_, Or.inr ?_⟩
      · calc
          _ ≤ C*(d*t) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos dp (pos_of_mem_divisors ht))
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
          _ = C*d*t := by ring
          _ ≤ C^(2^i) * C^(2^i) := Nat.mul_le_mul hdc (hbd.trans hdc)
          _ = C^(2^(i+1)) := by rw [pow_succ 2, pow_mul, sq]
      · have ss : d.divisors ⊂ (Nat.lcm d t).divisors := by
          refine ⟨divisors_subset_of_dvd lp.ne' (Nat.dvd_lcm_left _ _), fun hv => ?_⟩
          exact hnd (mem_divisors.mp (hv (mem_divisors.mpr ⟨Nat.dvd_lcm_right _ _,lp.ne'⟩))).1
        exact lt_of_le_of_lt (hdi.resolve_left good) (card_lt_card ss)
  obtain ⟨d,hd,hc',h⟩ := loop K
  exact (h.resolve_right (not_lt.mpr ((card_le_card (divisors_subset_of_dvd hn
    (mem_divisors.mp hd).1)).trans hK))).trans hc'

/-- For each fixed odd part m, all admissible n lie below an explicit cutoff. -/
private theorem effective_bound {n k m : ℕ} (hn : 6 ≤ n) (hm : 0 < m)
    (hkm : n = 2^k*m)
    (hd : 2*n*Nat.totient n ∣ (∑ d ∈ (2*n-1).divisors, d) * (∑ d ∈ (2*n+1).divisors, d)) :
    let N := 2*n+1
    let D := N.divisors.card
    ∃ a b : ℕ, Odd b ∧ sigma 1 N = 2^a*b ∧ N ≤ 8*m^2*2^a ∧
      D*2^a ≤ (4*(m+1))*N ∧ D ≤ 32*m^2*(m+1) ∧
      N ≤ (2*(8*m^2)*(D+1))^(2^D) := by
  let N := 2*n+1
  have he : N = 2^(k+1)*m + 1 := by unfold N; rw [hkm]; ring
  obtain ⟨r,s,hs,hminus,hr,_,_⟩ := two_part (N := 2*n-1) (Nat.odd_iff.mpr (by omega))
  obtain ⟨a,b,hb,hplus,_,_,ha⟩ := two_part (N := N) (Nat.odd_iff.mpr (by unfold N; omega))
  have hpow : 2^(2*k) ∣ 2^r*2^a := by
    have hc : (2^(2*k)).Coprime (s*b) := (Nat.coprime_two_left.mpr (hs.mul hb)).pow_left _
    apply hc.dvd_of_dvd_mul_right
    have hv := (totient_twos hkm).trans hd
    rw [← sigma_one_apply, ← sigma_one_apply, hminus, hplus, mul_mul_mul_comm] at hv
    exact hv
  have hmain : N ≤ 8*m^2*2^a := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (2*k))
    have hcross : 2*(2*n-1)*N ≤ 8*n^2 := by
      unfold N
      have h := Nat.mul_le_mul_right (2*n+1) (show 2*n-1+1 ≤ 2*n by omega)
      rw [add_mul] at h
      nlinarith
    calc
      _ ≤ 2^r*2^a*N := Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) hpow)
      _ = 2^r*N*2^a := mul_right_comm _ _ _
      _ ≤ 2*(2*n-1)*N*2^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
      _ ≤ 8*n^2*2^a := Nat.mul_le_mul_right _ hcross
      _ = _ := by rw [hkm, show 2*k = k*2 from Nat.mul_comm _ _, pow_mul]; ring
  have hcost := ha (k+1) m he
  refine ⟨a,b,hb,hplus,hmain,hcost,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos a)
    exact hcost.trans ((Nat.mul_le_mul_left _ hmain).trans (by apply le_of_eq; ring))
  · exact bound_by_divisors (N := N) (W := 8*m^2) (by unfold N; omega)
      le_rfl (by positivity) (scaled_gap hm he hplus hmain)

private theorem ratio_from_one (s : Finset ℕ) (u v : ℕ → ℕ) (A B : ℕ)
    (h : ∀ p ∈ s, A*u p ≤ B*v p) (h' : ∀ p ∈ s, u p ≤ v p)
    (hne : s.Nonempty) : A * (∏ p ∈ s, u p) ≤ B * (∏ p ∈ s, v p) := by
  obtain ⟨p,hp⟩ := hne
  rw [← mul_prod_erase s u hp, ← mul_prod_erase s v hp, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul (h p hp)
    (prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => h' q (mem_of_mem_erase hq))

/-- The extra factor 3 in the upper neighbor rules out both 5 and 7.
Even allowing a factor 4/3 for 3, the next block costs at most 11/30. -/
private theorem plus_strict {N k : ℕ} (hN : Odd N) (hn : 65 ≤ N) (he : N = 2^k+1) :
    ∃ a b : ℕ, Odd b ∧ sigma 1 N = 2^a*b ∧ 45*2^a ≤ 22*N := by
  have hn0 : N ≠ 0 := by omega
  have h3 (p : ℕ) (hp : p ∈ N.primeFactors) : 3 ≤ p := by
    have := (prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
    omega
  have hc (p : ℕ) (hp : p ∈ N.primeFactors) :=
    local_cost (prime_of_mem_primeFactors hp) (h3 p hp)
      ((prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (dvd_of_mem_primeFactors hp))
  choose! a b ho heq hbad hgood hcost using hc
  let u (p : ℕ) := 2^a p
  let v (p : ℕ) := p^N.factorization p
  have hprod : (∏ p ∈ N.primeFactors, v p) = N :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hodd : Odd (∏ p ∈ N.primeFactors, b p) := by
    apply Nat.coprime_two_left.mp
    exact Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (ho p hp))
  refine ⟨∑ p ∈ N.primeFactors, a p, ∏ p ∈ N.primeFactors, b p, hodd, ?_, ?_⟩
  · rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib,
      isMultiplicative_sigma.multiplicative_factorization _ hn0]
    exact prod_congr N.support_factorization heq
  rw [← prod_pow_eq_pow_sum]
  change 45 * (∏ p ∈ N.primeFactors, u p) ≤ 22*N
  conv_rhs => rhs; rw [← hprod]
  have sp (p : ℕ) (hp : p ∈ N.primeFactors) (hb : b p = 1) :
      p = 3 ∧ v p = 3 ∧ u p = 4 := by
    obtain ⟨he',hj⟩ := hbad p hp hb
    have hpp := h3 p hp
    have le := small_mersenne (by omega : 0 < p) hj (k := k) (m := 1)
      (by rw [mul_one, ← he]; exact dvd_of_mem_primeFactors hp)
    unfold v u
    rw [he', pow_one]
    omega
  by_cases exc : ∃ p ∈ N.primeFactors, b p = 1
  · obtain ⟨p,hp,hb⟩ := exc
    obtain ⟨rfl',hv,hu⟩ := sp p hp hb
    subst p
    have no5 : ¬ 5 ∣ N := by
      have hw : 2^k%15 = 1 ∨ 2^k%15 = 2 ∨ 2^k%15 = 4 ∨ 2^k%15 = 8 := by
        rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^4)]
        norm_num
        have h := Nat.mod_lt k (by decide : 0 < 4)
        interval_cases k%4 <;> decide
      have := dvd_of_mem_primeFactors hp
      omega
    let T := N.primeFactors.erase 3
    have ex : T.Nonempty := by
      by_contra ht
      have hz := not_nonempty_iff_eq_empty.mp ht
      rw [← mul_prod_erase _ v hp, hv, show N.primeFactors.erase 3 = ∅ from hz, prod_empty] at hprod
      omega
    have big (q : ℕ) (hq : q ∈ T) : 30*u q ≤ 11*v q := by
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      have pr := prime_of_mem_primeFactors hq
      have qd := dvd_of_mem_primeFactors hq
      have ne7 : q ≠ 7 := by
        intro h
        subst q
        have := small_mersenne (by decide : 0 < 7) (by decide : 7+1 = 2^3) (k := k) (m := 1)
          (by rw [mul_one, ← he]; exact qd)
        omega
      have large : 11 ≤ q := by
        by_contra! h
        have hlo := h3 q hq
        interval_cases q <;> contradiction
      have ho' := Nat.odd_iff.mp (ho q hq)
      have h1 : b q ≠ 1 := fun h => hne (sp q hq h).1
      have hsc := hscale pr (heq q hq) (f := 10) large
      have := Nat.mul_le_mul_left (2^a q) (show 3 ≤ b q by omega)
      unfold u v
      omega
    have lim := ratio_from_one T u v 30 11 big (by intro q hq; have := big q hq; omega) ex
    rw [← mul_prod_erase _ u hp, ← mul_prod_erase _ v hp, hu, hv]
    unfold T at lim
    omega
  · push Not at exc
    apply ratio_from_one
    · intro p hp
      have pr := prime_of_mem_primeFactors hp
      have ho' := Nat.odd_iff.mp (ho p hp)
      have h1 := exc p hp
      unfold u v
      by_cases small : p = 3
      · subst p
        have hne : b 3 ≠ 3 := by
          intro h
          have hge := heq 3 hp
          rw [sigma_one_apply_prime_pow pr, sum_range_succ', h, pow_zero] at hge
          simp_rw [pow_succ, ← sum_mul] at hge
          omega
        have hsc := hscale pr (heq 3 hp) (f := 2) (by decide)
        have := Nat.mul_le_mul_left (2^a 3) (show 5 ≤ b 3 by omega)
        omega
      have hi := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
      have hsc := hscale pr (heq p hp) (f := 4) (by have := h3 p hp; omega)
      have := Nat.mul_le_mul_left (2^a p) (show 3 ≤ b p by omega)
      omega
    · intro p hp
      have := hgood p hp (exc p hp)
      unfold u v
      omega
    · exact Nat.nonempty_primeFactors.mpr (by omega)

/-- The case of a pure power of two does not need a size restriction on prime factors. -/
theorem power_of_two {n k : ℕ} (hn : 6 ≤ n) (he : n = 2^k)
    (hd : 2*n*Nat.totient n ∣ (∑ d ∈ (2*n-1).divisors, d) * (∑ d ∈ (2*n+1).divisors, d)) :
    (2*n-1).Prime := by
  by_cases small : k < 5
  · subst n
    interval_cases k
    · norm_num at hn
    · norm_num at hn
    · norm_num at hn
    · exact False.elim ((by decide : ¬ (2*8*Nat.totient 8 ∣
        (∑ d ∈ (2*8-1).divisors, d) * (∑ d ∈ (2*8+1).divisors, d))) hd)
    · norm_num
  have large : 32 ≤ n := he.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5 ≤ k by omega))
  by_contra hpr
  have h2 : 2*n = 2^(k+1) := by rw [he,pow_succ']
  obtain ⟨r,s,hs,hminus,_,hbound,_⟩ :=
    two_part (N := 2*n-1) (Nat.odd_iff.mpr (by omega))
  have hr := hbound (k+1) (by omega) (by omega) hpr
  have rle : r ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ r by omega)
    omega
  obtain ⟨a,b,hb,hplus,ha⟩ := plus_strict (N := 2*n+1) (Nat.odd_iff.mpr (by omega))
    (by omega) (congrArg (· + 1) h2)
  have hpow : 2^(2*k) ∣ 2^r*2^a := by
    have hc : (2^(2*k)).Coprime (s*b) := (Nat.coprime_two_left.mpr (hs.mul hb)).pow_left _
    apply hc.dvd_of_dvd_mul_right
    have hv := (totient_twos (k := k) (m := 1) (show n = 2^k*1 by omega)).trans hd
    rw [← sigma_one_apply, ← sigma_one_apply, hminus, hplus, mul_mul_mul_comm] at hv
    exact hv
  rw [← pow_add] at hpow
  have hka : k ≤ a := by
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_dvd (by positivity) hpow)
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hka
  omega

/-- The odd part has a single prime divisor. -/
def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 1 < m → Odd m → IsPrimePow m →
    let n := 2^k*m
    let N := 2*n+1
    let D := N.divisors.card
    6 ≤ n → (∀ p c : ℕ, p.Prime → n = c*p → p < 8*c+4) →
    (∃ a b : ℕ, Odd b ∧ sigma 1 N = 2^a*b ∧ N ≤ 8*m^2*2^a ∧ D*2^a ≤ (4*(m+1))*N) →
    D ≤ 32*m^2*(m+1) →
    N ≤ (2*(8*m^2)*(D+1))^(2^D) →
    (2*n*Nat.totient n ∣ (∑ d ∈ (2*n-1).divisors, d) * (∑ d ∈ N.divisors, d)) →
    (2*n-1).Prime

/-- The odd part has at least two distinct prime divisors. -/
def H2 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 1 < m → Odd m → ¬ IsPrimePow m →
    let n := 2^k*m
    let N := 2*n+1
    let D := N.divisors.card
    6 ≤ n → (∀ p c : ℕ, p.Prime → n = c*p → p < 8*c+4) →
    (∃ a b : ℕ, Odd b ∧ sigma 1 N = 2^a*b ∧ N ≤ 8*m^2*2^a ∧ D*2^a ≤ (4*(m+1))*N) →
    D ≤ 32*m^2*(m+1) →
    N ≤ (2*(8*m^2)*(D+1))^(2^D) →
    (2*n*Nat.totient n ∣ (∑ d ∈ (2*n-1).divisors, d) * (∑ d ∈ N.divisors, d)) →
    (2*n-1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn h4 hbalanced hd
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have ho := Nat.odd_iff.mp hm
  by_cases h : m = 1
  · rw [h, mul_one] at he
    exact power_of_two hn he hd
  have hk : 2 ≤ k := by
    by_contra! hsmall
    interval_cases k <;> norm_num at he <;> omega
  obtain ⟨a,b,hb,hs,hv,hcost,hD,hbound⟩ := effective_bound hn (by omega : 0 < m) he hd
  subst n
  by_cases hh : IsPrimePow m
  · exact h1 k m hk (by omega) hm hh hn hbalanced ⟨a,b,hb,hs,hv,hcost⟩ hD hbound hd
  · exact h2 k m hk (by omega) hm hh hn hbalanced ⟨a,b,hb,hs,hv,hcost⟩ hD hbound hd

end OMA.R_mo_461219_R1_H1_R1_H2_R1_H1_R1
