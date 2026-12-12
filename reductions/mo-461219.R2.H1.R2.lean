import OMAReductions.R_mo_461219_R2
import Mathlib

/-!
# Prime powers in MathOverflow 461219 and simultaneous prime-base repunits

Source: https://mathoverflow.net/questions/461219, reduction #142011.
Compare @para1lel and @1-13rm0d in #250198 and #272150 on local prime
powers. The binary case specializes our odd-part argument in #275199.
The two files are self-contained relative to their merged parents.

For n a power of two we prove the conclusion directly. For n=q^k with
q odd, one of N=2n±1 must have n dividing its divisor sum. Call a prime
power block of N pure if its divisor sum is a power of q.

* The identity σ(N)=3n is impossible. It would make N an odd square, hence
  N=2n-1. Every block sum is larger than 3 so q divides each. Thus the
  order of N modulo q divides the odd divisor count, contradicting N=-1.
* The q-parts of the impure blocks are small enough that at least two
  pure blocks are necessary. Their lengths are odd primes dividing q-1.
  For the larger base p the order of q modulo p divides the repunit
  exponent a and is at least three. In particular q ≥ 7 and k ≥ 4.
  See theorem obstruction. These steps use none of the hypotheses.
* The pure blocks with bases at least five must have product of local
  divisor-sum ratios greater than 20/19. Otherwise at most two other
  blocks are possible and σ(N)=3n again.
* For a fixed length, the bases grow at least quadratically. Indeed,
  if p<r give q^a and q^b at the same prime length, r is congruent to
  one of the powers of p modulo q^a. This forces r>q^a.
* Grouping the product by length now bounds it by 20/19 when all bases
  are at least a million and there are at most 50000 distinct lengths.

* With the small-base input this forces q-1 to have more than 50000
  distinct prime factors. See many_prime_factors.
* A more precise analysis of the block at three raises the product
  threshold to 147/100. When three is pure, its repunit must equal q.
  The upper neighbour is then 3 mod 4. A factor r = 3 mod 4 with odd
  exponent would have to provide the entire cofactor in σ(N)=4n.
  This makes r = -1 mod q while the remaining bases have odd order.
* Every pure base p ≥ 5 now satisfies (2x)^a = 1 mod p for one common
  sign x and odd a. We bound the sum of 1/(p-1) in three ranges by
  0.134 + 0.230 + 0.016. Exponentiating gives the required product bound.
* Above 10^15 there is at most one base per length per dyadic interval.
  For two bases p < r with repunits q^a and q^b of lengths l and m,
  compare p^(lb)(r-1)^a with r^(ma)(p-1)^b. Their ratio differs from
  one since r does not divide the numerator. The upper and lower bounds
  on this difference leave at most two large exponents when log q is
  sufficiently large. Smaller exponents are counted by the prime
  divisors of 2^a-x^a. For smaller log q, count the lengths directly.

Four external inputs remain. The full deduction from them is formal.

H1 follows from Bugeaud and Mihăilescu, On the Nagell-Ljunggren equation,
Math. Scand. 101 (2007), 177-183, Theorem NL and Lemma 3,
https://journals.msp.org/mscand/article/download/659/658#page=4.
For an even exponent take the square. For an odd exponent take a prime
divisor and absorb the remaining power into the right-hand base. The only
listed exception with an odd prime base and odd length is 3^4+...+1=11^2.

H2 is finite. A segmented Eratosthenes sieve over [10^6,3·10^9] gives
144371039 primes. For each, remove all factors of two from p-1 to get t
and test 2^t modulo p by repeated squaring. For residue 1 (sign +)
or p-1 (sign -) add floor((10^15+p-2)/(p-1)) to the respective total.
Two implementations agree on the following counts and sums.

    +    42107388     133306649896997
    -    42108531     133290113764437

These are computational checks outside the kernel. H2 asks only for
upper bounds. The passage to real reciprocal sums is proved below.

H3 is the explicit prime number theorem for modulus eight from Bennett,
Martin, O'Bryant and Rechnitzer. The deduction uses discrete partial
summation with a weighted prefix deficit and differences of log log.
H4 is the real case of Matveev's estimate in degree one, for four
positive integer bases. Precise citations appear with the hypotheses.
-/
namespace OMA.R_mo_461219_R2_H1_R2
open Finset Nat ArithmeticFunction

private theorem double_geom (p r : ℕ) :
    ∑ i ∈ range (2*r), p^i = (p+1) * ∑ i ∈ range r, (p^2)^i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, pow_succ, pow_mul]
    ring

namespace Binary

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
      (b = 1 → e = 1 ∧ p+1 = 2^a) ∧ (b ≠ 1 → 2*2^a ≤ p^e) := by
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
  refine ⟨a,b,hb,hs,hbad,?_⟩
  · intro hn
    have h3 : 3 ≤ b := by omega
    have h := Nat.mul_le_mul_left (2^a) h3
    omega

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

/-- For odd N, the 2-part of σ(N) is at most 2N. -/
private theorem two_part {N : ℕ} (hN : Odd N) :
    ∃ a b : ℕ, Odd b ∧ sigma 1 N = 2^a*b ∧ 2^a ≤ 2*N ∧
      (∀ j : ℕ, 1 < N → N+1 = 2^j → ¬ N.Prime → 2^a ≤ N) := by
  have hn : N ≠ 0 := by have := Nat.odd_iff.mp hN; omega
  have h3 (p : ℕ) (hp : p ∈ N.primeFactors) : 3 ≤ p := by
    have := (prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
    omega
  have hc (p : ℕ) (hp : p ∈ N.primeFactors) :=
    local_cost (prime_of_mem_primeFactors hp) (h3 p hp)
      ((prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (dvd_of_mem_primeFactors hp))
  choose! a b ho heq hbad hgood using hc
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
  refine ⟨A, _, hodd, he, hv, ?_⟩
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
  choose! a b ho heq hbad hgood using hc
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
  obtain ⟨r,s,hs,hminus,_,hbound⟩ :=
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

end Binary

private theorem block_scale {p e f : ℕ} (hp : p.Prime)
    (hf : f+1 ≤ p) : f*sigma 1 (p^e) ≤ (f+1)*p^e := by
  rw [sigma_one_apply_prime_pow hp]
  have hgeom := geom_sum_mul_add (p-1) (e+1)
  have := hp.two_le
  rw [Nat.sub_add_cancel (by omega), pow_succ] at hgeom
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
  rw [Nat.mul_assoc, Nat.mul_assoc (f+1)]
  have hc : f*p ≤ (f+1)*(p-1) := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ p)
    nlinarith
  nlinarith [Nat.mul_le_mul_left (p^e) hc]

/-- A non-pure block with odd q ≠ 3 has q-part at most 11/20 of p^e.
For the small primes p=3,5,7 the cofactor cannot equal two. -/
private theorem impure_cost {q p e a b : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (h : sigma 1 (p^e) = q^a*b)
    (hb : 2 ≤ b) : 20*q^a ≤ 11*p^e := by
  by_cases hp11 : 11 ≤ p
  · have hs := block_scale (e := e) hp (f := 10) hp11
    rw [h] at hs
    have := Nat.mul_le_mul_left (q^a) hb
    omega
  have hb3 : 3 ≤ b := by
    by_contra! hsmall
    have hb2 : b = 2 := by omega
    rw [sigma_one_apply_prime_pow hp, hb2] at h
    have ho := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
    have hev : Even (e+1) := by
      apply Nat.not_odd_iff_even.mp
      intro he
      have hh : Odd (∑ i ∈ range (e+1), p^i) := by
        rw [odd_sum_iff_odd_card_odd]
        simpa [ho.pow] using he
      rw [h] at hh
      have := Nat.odd_iff.mp hh
      omega
    obtain ⟨r, hr⟩ := hev
    rw [show e+1 = 2*r by omega, double_geom] at h
    have hc : q.Coprime (p+1) := by
      apply hq.coprime_iff_not_dvd.mpr
      intro hq'
      have hp7 : p ≤ 7 := by
        by_contra! h
        interval_cases p <;> norm_num at hp
      have h2 : 2 ∣ p+1 := by have := Nat.odd_iff.mp ho; omega
      have hco := Nat.coprime_two_left.mpr
        (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega)))
      have := Nat.le_of_dvd (show 0 < p+1 by omega) (hco.mul_dvd_of_dvd_of_dvd h2 hq')
      omega
    have hdiv : p+1 ∣ 2 :=
      (hc.symm.pow_right a).dvd_of_dvd_mul_left ⟨_,h.symm⟩
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hs := block_scale (e := e) hp (f := 2) hp3
  rw [h] at hs
  have := Nat.mul_le_mul_left (q^a) hb3
  omega

/-- Single out one block, use the smaller ratio on two more, then
bound the rest of the product term by term. -/
private theorem product_three {t : Finset ℕ} {v x : ℕ → ℕ} {p A B C : ℕ}
    (ht : 3 ≤ t.card) (hp : p ∈ t) (ha : 0 < A) (hc : C ≤ A)
    (hbig : A*v p ≤ B*x p) (hlow : ∀ r ∈ t, r ≠ p → A*v r ≤ C*x r) :
    A^3*(∏ i ∈ t, v i) ≤ B*C^2*(∏ i ∈ t, x i) := by
  obtain ⟨r,hr,u,hu,hne⟩ := Finset.one_lt_card.mp
    (show 1 < (t.erase p).card by rw [card_erase_of_mem hp]; omega)
  have hu' := mem_erase.mpr ⟨Ne.symm hne, hu⟩
  have hrest : (∏ i ∈ ((t.erase p).erase r).erase u, v i) ≤
      ∏ i ∈ ((t.erase p).erase r).erase u, x i := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have hi' := mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi))
    exact Nat.le_of_mul_le_mul_left
      ((hlow i hi'.2 hi'.1).trans (Nat.mul_le_mul_right _ hc)) ha
  have h1 := hlow r (mem_erase.mp hr).2 (mem_erase.mp hr).1
  have h2 := hlow u (mem_erase.mp hu).2 (mem_erase.mp hu).1
  rw [← mul_prod_erase _ v hp, ← mul_prod_erase _ x hp,
    ← mul_prod_erase _ v hr, ← mul_prod_erase _ x hr,
    ← mul_prod_erase _ v hu', ← mul_prod_erase _ x hu']
  convert Nat.mul_le_mul hbig (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 hrest)) using 1 <;> ring

/-- A neighbour whose divisor sum is a multiple of n greater than 2n must
have two distinct prime-power blocks with pure q-power divisor sums.
For one or two blocks the bound σ(N) ≤ 15N/8 leaves only 3n to exclude.
For three or more blocks, let V be the q-part of σ(N). If at most one
block is pure, then V/N ≤ (5/4)(5/8)² for q = 3 and V/N ≤ (3/2)(11/20)²
for q ≥ 5. Both contradict n ≤ V and N ≤ 2n + 1 for n ≥ 25. -/
private theorem two_pure {q N n : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hn : 25 ≤ n)
    (hN : Odd N) (hnbr : N+1 = 2*n ∨ N = 2*n+1) (hnd : ¬ q ∣ N)
    (hpow : ∃ k : ℕ, n=q^k) (hd : n ∣ sigma 1 N) (hbig : 2*n < sigma 1 N)
    (hpair : ∀ p r e f : ℕ, p.Prime → r.Prime → p ≠ r → 3 ≤ p → 3 ≤ r →
      0 < e → 0 < f → N = p^e*r^f → sigma 1 N = 3*n → False) :
    ∃ p ∈ N.primeFactors, ∃ r ∈ N.primeFactors, p ≠ r ∧
      (∃ a : ℕ, sigma 1 (p^N.factorization p)=q^a) ∧
      (∃ b : ℕ, sigma 1 (r^N.factorization r)=q^b) := by
  classical
  have hn0 : N ≠ 0 := by omega
  have h3 (p : ℕ) (hp : p ∈ N.primeFactors) : 3 ≤ p := by
    have := (prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
    omega
  have hpowpos (p : ℕ) (hp : p ∈ N.primeFactors) : 0 < N.factorization p :=
    (prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (dvd_of_mem_primeFactors hp)
  have hprod := Nat.prod_primeFactors_pow_factorization hn0
  have hsprod : sigma 1 N = ∏ p ∈ N.primeFactors, sigma 1 (p^N.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0]
    exact prod_congr N.support_factorization (fun _ _ => rfl)
  have hmult (hu : 8*sigma 1 N ≤ 15*N) : sigma 1 N = 3*n := by
    obtain ⟨c,hc⟩ := hd
    have hcl : 3 ≤ c := by
      by_contra! h
      have := Nat.mul_le_mul_left n (show c ≤ 2 by omega)
      omega
    have hcu : c < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left n h
      omega
    rw [hc, show c = 3 by omega, Nat.mul_comm]
  have hmany : 3 ≤ N.primeFactors.card := by
    by_contra! hfew
    generalize hc : N.primeFactors.card = c at hfew
    interval_cases c
    · have h0 := Finset.card_eq_zero.mp hc
      rw [h0, prod_empty] at hprod
      omega
    · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
      have hp' : p ∈ N.primeFactors := hp.symm ▸ mem_singleton_self p
      have pp := prime_of_mem_primeFactors hp'
      have p3 := h3 p hp'
      rw [hp, prod_singleton] at hprod hsprod
      have hs := block_scale (e := N.factorization p) pp (f := 2) p3
      rw [← hprod] at hs
      have hm := hmult (by omega)
      by_cases hp3 : p = 3
      · subst p
        rw [sigma_one_apply_prime_pow pp] at hsprod
        have hg := geom_sum_mul_add 2 (N.factorization 3+1)
        rw [show (2:ℕ)+1 = 3 from rfl, pow_succ, ← hsprod, ← hprod] at hg
        omega
      · have ho := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp'))
        have hs' := block_scale (e := N.factorization p) pp (f := 4) (by omega)
        rw [← hprod] at hs'
        omega
    · obtain ⟨p,r,hne,he⟩ := Finset.card_eq_two.mp hc
      have hp : p ∈ N.primeFactors := he.symm ▸ mem_insert_self _ _
      have hr : r ∈ N.primeFactors := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have pp := prime_of_mem_primeFactors hp
      have pr := prime_of_mem_primeFactors hr
      have p3 := h3 p hp
      have r3 := h3 r hr
      refine hpair p r _ _ pp pr hne p3 r3 (hpowpos p hp) (hpowpos r hr) ?_ ?_
      · simpa only [he, prod_insert (show p ∉ ({r} : Finset ℕ) by simp [hne]),
          prod_singleton] using hprod
      apply hmult
      rw [hsprod, he, prod_insert (show p ∉ ({r} : Finset ℕ) by simp [hne]), prod_singleton]
      conv_rhs => rhs; rw [hprod, he, prod_insert (show p ∉ ({r} : Finset ℕ) by simp [hne]),
          prod_singleton]
      have hop := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
      have hor := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hr))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · convert Nat.mul_le_mul (block_scale (e := N.factorization p) pp (f := 2) p3)
          (block_scale (e := N.factorization r) pr (f := 4) (by omega)) using 1 <;> ring
      · convert Nat.mul_le_mul (block_scale (e := N.factorization p) pp (f := 4) (by omega))
          (block_scale (e := N.factorization r) pr (f := 2) r3) using 1 <;> ring
  obtain ⟨k, hk⟩ := hpow
  let S := N.primeFactors
  let x (p : ℕ) := p^N.factorization p
  have hc (p : ℕ) (hp : p ∈ S) :
      ∃ a b : ℕ, ¬ q ∣ b ∧ sigma 1 (x p) = q^a*b :=
    Nat.exists_eq_pow_mul_and_not_dvd
      (sigma_pos_iff.mpr (pow_pos (prime_of_mem_primeFactors hp).pos _)).ne' q hq.ne_one
  choose! a b hb heq using hc
  let v (p : ℕ) := q^(a p)
  have hc' : (q^k).Coprime (∏ p ∈ S, b p) := Nat.Coprime.pow_left k
    (Nat.Coprime.prod_right (fun p hp => hq.coprime_iff_not_dvd.mpr (hb p hp)))
  have hlo : n ≤ ∏ p ∈ S, v p := by
    rw [hk] at hd ⊢
    apply Nat.le_of_dvd (prod_pos (fun p _ => pow_pos hq.pos _))
    apply hc'.dvd_of_dvd_mul_right
    rw [← prod_mul_distrib]
    convert hd using 1
    exact (prod_congr rfl (fun p hp => (heq p hp).symm)).trans hsprod.symm
  have hpos (p : ℕ) (hp : p ∈ S) : 1 ≤ b p :=
    Nat.pos_of_ne_zero (fun hz => hb p hp (by rw [hz]; exact dvd_zero _))
  have hsle (p : ℕ) (hp : p ∈ S) : v p ≤ sigma 1 (x p) := by
    rw [heq p hp]
    exact Nat.le_mul_of_pos_right _ (hpos p hp)
  by_contra hbad
  obtain ⟨p,hp,hrest⟩ : ∃ p ∈ S, ∀ r ∈ S, r ≠ p → 2 ≤ b r := by
    by_cases h : ∃ p ∈ S, b p = 1
    · obtain ⟨p,hp,h₁⟩ := h
      refine ⟨p,hp,fun r hr hne => ?_⟩
      by_contra! h₂
      have hrb : b r = 1 := by have := hpos r hr; omega
      exact hbad ⟨p,hp,r,hr,Ne.symm hne,
        ⟨a p, by simpa [h₁,x] using heq p hp⟩,⟨a r, by simpa [hrb,x] using heq r hr⟩⟩
    · obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by unfold S; omega)
      refine ⟨p,hp,fun r hr _ => ?_⟩
      have := hpos r hr
      have : b r ≠ 1 := fun e => h ⟨r, hr, e⟩
      omega
  have hprod' : (∏ r ∈ S, x r) = N := hprod.symm
  by_cases hqeq : q = 3
  · have h5 (r : ℕ) (hr : r ∈ S) : 5 ≤ r := by
      have hrn : r ≠ q := by rintro rfl; exact hnd (dvd_of_mem_primeFactors hr)
      have := h3 r hr
      have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hr))
      omega
    have hh (r : ℕ) (hr : r ∈ S) : 4*sigma 1 (x r) ≤ 5*x r :=
      block_scale (prime_of_mem_primeFactors hr) (h5 r hr)
    have hhigh : 8*v p ≤ 10*x p := by have := hsle p hp; have := hh p hp; omega
    have hlow (r : ℕ) (hr : r ∈ S) (hne : r ≠ p) : 8*v r ≤ 5*x r := by
      have hs := hh r hr
      rw [heq r hr] at hs
      have hll := Nat.mul_le_mul_left (v r) (hrest r hr hne)
      unfold v at *
      omega
    have h := product_three hmany hp (by decide : 0 < 8) (by decide : 5 ≤ 8) hhigh hlow
    change 512*(∏ r ∈ S, v r) ≤ 250*(∏ r ∈ S, x r) at h
    rw [hprod'] at h
    omega
  · have hq5 : 5 ≤ q := by have := hq.eq_two_or_odd; omega
    have hhigh : 20*v p ≤ 30*x p := by
      have hs : 2*sigma 1 (x p) ≤ 3*x p := block_scale (prime_of_mem_primeFactors hp) (h3 p hp)
      have := hsle p hp
      omega
    have hlow (r : ℕ) (hr : r ∈ S) (hne : r ≠ p) : 20*v r ≤ 11*x r :=
      impure_cost hq hq5 (prime_of_mem_primeFactors hr) (h3 r hr) (heq r hr) (hrest r hr hne)
    have h := product_three hmany hp (by decide : 0 < 20) (by decide : 11 ≤ 20) hhigh hlow
    change 8000*(∏ r ∈ S, v r) ≤ 3630*(∏ r ∈ S, x r) at h
    rw [hprod'] at h
    omega

private lemma repunit_mul {p : ℕ} (hp : 1 < p) (m n : ℕ) :
    (∑ i ∈ range (m*n), p^i) =
      (∑ i ∈ range m, p^i) * ∑ i ∈ range n, (p^m)^i := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by omega)
  rw [geom_sum_mul_of_one_le hp.le, mul_right_comm, geom_sum_mul_of_one_le hp.le,
    mul_comm (p^m - 1), geom_sum_mul_of_one_le (Nat.one_le_pow m p hp.le), pow_mul]

private lemma repunit_gt {p n : ℕ} (hp : 1 < p) (hn : 1 < n) :
    n < ∑ i ∈ range n, p^i := by
  calc
    n = ∑ _ ∈ range n, (1 : ℕ) := by simp
    _ < ∑ i ∈ range n, p^i := by
      exact sum_lt_sum (fun i _ => Nat.one_le_pow i p hp.le)
        ⟨1, mem_range.mpr hn, by simpa using hp⟩

private lemma repunit_dvd {q a b : ℕ} (hq : q.Prime) (hb : 1 < b) (hd : b ∣ q^a) :
    q ∣ b := by
  obtain ⟨t, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd
  exact dvd_pow_self q (by rintro rfl; simp at hb)

/-- A length divisible by q would contain the factor R_q(p).
That factor is larger than q but is exactly divisible by q when p ≡ 1 mod q. -/
private lemma repunit_coprime {p q L a : ℕ} (hp : 1 < p) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hs : (∑ i ∈ range L, p^i) = q^a) : ¬q ∣ L := by
  have : Fact q.Prime := ⟨hq⟩
  rintro ⟨u, rfl⟩
  rw [repunit_mul hp] at hs
  have hgt := repunit_gt hp hq.one_lt
  have hd : (∑ i ∈ range q, p^i) ∣ q^a := ⟨_, hs.symm⟩
  have hdq := repunit_dvd hq (hq.one_lt.trans hgt) hd
  have hx : (p : ZMod q) = 1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hdq
    rw [Nat.cast_sum] at hh
    simp only [Nat.cast_pow] at hh
    have ht := geom_sum_mul (p : ZMod q) q
    rw [hh, zero_mul, ZMod.pow_card] at ht
    exact sub_eq_zero.mp ht.symm
  have hsq : q^2 ∣ ∑ i ∈ range q, p^i := by
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hq).mp hd
    rw [ht] at hgt ⊢
    apply pow_dvd_pow
    by_contra! h
    exact hgt.not_ge (by simpa using Nat.pow_le_pow_right hq.pos (show t ≤ 1 by omega))
  have hd1 : q ∣ p-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hp.le, Nat.cast_one, hx, sub_self]
  obtain ⟨t, ht⟩ := hd1
  have ht' : 1 + (q : ℤ)*t = p := by exact_mod_cast (show 1 + q*t = p by omega)
  have hc := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) (t : ℤ) (hq.odd_of_ne_two (by omega))
  simp only [ht', one_pow, mul_one] at hc
  have hsq' : (q : ℤ)^2 ∣ ∑ i ∈ range q, (p : ℤ)^i := by exact_mod_cast hsq
  have hbad : (q : ℤ)^2 ∣ (q : ℤ) := by simpa using dvd_sub hsq' hc
  have hbad' : q^2 ∣ q := by exact_mod_cast hbad
  have := Nat.le_of_dvd hq.pos hbad'
  nlinarith

/-- A proper nontrivial divisor m of the length would force q to divide
both R_m(p) and R_{L/m}(p^m), and hence L/m. -/
private lemma repunit_length {p q e a : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e) (hσ : sigma 1 (p^e) = q^a) :
    (e+1).Prime ∧ Odd (e+1) ∧ e+1 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [sigma_one_apply_prime_pow hp] at hσ
  have hcop := repunit_coprime hp.one_lt hq hq3 hσ
  have pow_one' (m : ℕ) (hm : 1 < m) (hd : (∑ i ∈ range m, p^i) ∣ q^a) :
      (p : ZMod q)^m = 1 := by
    have hq' := repunit_dvd hq (hm.trans (repunit_gt hp.one_lt hm)) hd
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hq'
    simp only [Nat.cast_sum, Nat.cast_pow] at hh
    have ht := geom_sum_mul (p : ZMod q) m
    rw [hh, zero_mul] at ht
    exact sub_eq_zero.mp ht.symm
  have hL : (e+1).Prime := by
    refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
    rintro m hm hlt ⟨u, hu⟩
    have hmul := hσ
    rw [hu, repunit_mul hp.one_lt] at hmul
    have hu2 : 1 < u := by
      by_contra! h
      have := Nat.mul_le_mul_left m h
      omega
    have ht := pow_one' m hm (by rw [← hmul]; exact dvd_mul_right _ _)
    have hq' := repunit_dvd hq (hu2.trans (repunit_gt (one_lt_pow₀ hp.one_lt (by omega : m ≠ 0)) hu2))
      (show (∑ i ∈ range u, (p^m)^i) ∣ q^a by rw [← hmul]; exact dvd_mul_left _ _)
    have hu' := (ZMod.natCast_eq_zero_iff _ _).mpr hq'
    have hqu : q ∣ u := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa [Nat.cast_sum, ht] using hu'
    exact hcop (hu.symm ▸ dvd_mul_of_dvd_right hqu m)
  have ho : Odd (e+1) := by
    apply hL.odd_of_ne_two
    intro hh
    rw [hh, geom_sum_two] at hσ
    have hodd : Odd (q^a) := (hq.odd_of_ne_two (by omega)).pow
    rw [← hσ] at hodd
    have := hp.odd_of_ne_two (by omega)
    simp only [Nat.odd_iff] at this hodd
    omega
  have ht := pow_one' _ (by omega : 1 < e+1) (dvd_of_eq hσ)
  have hn : (p : ZMod q) ≠ 1 := by
    intro hn
    have hq' := repunit_dvd hq (hL.one_lt.trans (repunit_gt hp.one_lt hL.one_lt)) (dvd_of_eq hσ)
    apply hcop
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa [Nat.cast_sum, hn] using (ZMod.natCast_eq_zero_iff _ _).mpr hq'
  have nz : (p : ZMod q) ≠ 0 := by
    intro hh
    simp [hh] at ht
  have hord : orderOf (p : ZMod q) = e+1 := by
    rcases (Nat.dvd_prime hL).mp (orderOf_dvd_of_pow_eq_one ht) with hh | hh
    · exact (hn (orderOf_eq_one_iff.mp hh)).elim
    · exact hh
  exact ⟨hL, ho, hord ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

private lemma repunit_mod {p q e a m : ℕ} (hp : p.Prime)
    (hσ : sigma 1 (p^e) = q^a) (hm : m ∣ p^e) :
    (1 - (p : ZMod m)) * (q : ZMod m)^a = 1 := by
  rw [sigma_one_apply_prime_pow hp] at hσ
  have hh := congrArg (fun t : ℕ => (t : ZMod m)) hσ
  simp only [Nat.cast_sum, Nat.cast_pow] at hh
  have ht := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  rw [Nat.cast_pow] at ht
  rw [← hh, mul_neg_geom_sum, pow_succ, ht, zero_mul, sub_zero]

private lemma repunit_side {q k N m : ℕ} (h : m ∣ N)
    (hn : N+1 = 2*q^k ∨ N = 2*q^k+1) :
    2 * (q : ZMod m)^k = 1 ∨ 2 * (q : ZMod m)^k = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rcases hn with h1 | h2
  · left
    have hh := congrArg (fun t : ℕ => (t : ZMod m)) h1.symm
    simpa [hz] using hh
  · right
    apply eq_neg_of_add_eq_zero_left
    simpa [h2] using hz

private lemma repunit_congruence {p q k e a N : ℕ} (h : p^e ∣ N)
    (hn : N+1 = 2*q^k ∨ N = 2*q^k+1) (hp : p.Prime)
    (hσ : sigma 1 (p^e) = q^a) :
    (2 : ZMod (p^e))^a = (1-p)^k ∨ (2 : ZMod (p^e))^a = -((1-p)^k) := by
  have ht := repunit_mod hp hσ (dvd_refl _)
  have he : (2 : ZMod (p^e))^a = (2 * (q : ZMod (p^e))^k)^a * (1-p)^k := by
    rw [mul_pow, pow_right_comm (q : ZMod (p^e)), mul_assoc, ← mul_pow, mul_comm _ (1 - _),
      ht, one_pow, mul_one]
  rw [he]
  rcases repunit_side h hn with hh | hh
  · left
    rw [hh, one_pow, one_mul]
  · rcases Nat.even_or_odd a with ha | ha
    · left
      rw [hh, ha.neg_one_pow, one_mul]
    · right
      rw [hh, ha.neg_one_pow, neg_one_mul]

private lemma repunit_block {p q k e a N : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (h : p^e ∣ N) (hn : N+1 = 2*q^k ∨ N = 2*q^k+1) (hp : p.Prime)
    (hp5 : 5 ≤ p) (he : 0 < e) (hσ : sigma 1 (p^e) = q^a) :
    3 ≤ a ∧ 3 ≤ orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a ∧
      (e+1).Prime ∧ Odd (e+1) ∧ e+1 ∣ q-1 ∧
      ((2 : ZMod (p^e))^a = (1-p)^k ∨ (2 : ZMod (p^e))^a = -((1-p)^k)) := by
  have hp' : p ∣ p^e := dvd_pow_self p he.ne'
  have ha : 0 < a := by
    by_contra! h
    have hh := repunit_gt hp.one_lt (show 1 < e + 1 by omega)
    rw [sigma_one_apply_prime_pow hp, show a = 0 by omega, pow_zero] at hσ
    omega
  have ha' := repunit_mod hp hσ hp'
  rw [ZMod.natCast_self, sub_zero, one_mul] at ha'
  have hd := orderOf_dvd_of_pow_eq_one ha'
  have h3 : 3 ≤ orderOf (q : ZMod p) := by
    by_contra! ht
    have hn' := Nat.pos_of_dvd_of_pos hd ha
    have hd2 : orderOf (q : ZMod p) ∣ 2 := by
      rcases (by omega : orderOf (q : ZMod p) = 1 ∨ orderOf (q : ZMod p) = 2) with h1 | h2
      · rw [h1]; exact one_dvd _
      · rw [h2]
    have h2 := orderOf_dvd_iff_pow_eq_one.mp hd2
    have hx : (2 * (q : ZMod p)^k)^2 = 1 := by
      rcases repunit_side (hp'.trans h) hn with hh | hh <;> rw [hh] <;> norm_num
    rw [mul_pow, pow_right_comm (q : ZMod p), h2, one_pow, mul_one] at hx
    have hbad : p ∣ 3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination hx
    have := Nat.le_of_dvd (by decide : 0 < 3) hbad
    omega
  obtain ⟨hl, ho, hd'⟩ := repunit_length hq hq3 hp (by omega) he hσ
  exact ⟨h3.trans (Nat.le_of_dvd ha hd), h3, hd, hl, ho, hd', repunit_congruence h hn hp hσ⟩

/-- If p divided a, Euler's theorem would force (1-p)^(p-1) = 1
modulo p², whereas the binomial expansion gives 1+p. -/
private lemma repunit_exponent {p q e a : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hσ : sigma 1 (p^e) = q^a) : ¬ p ∣ a := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : 0 < a := by
    by_contra! h
    have hh := repunit_gt hp.one_lt (show 1 < e + 1 by omega)
    rw [sigma_one_apply_prime_pow hp, show a = 0 by omega, pow_zero] at hσ
    omega
  have hc : q.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro hd
    have hh := repunit_mod hp hσ (dvd_pow_self p (by omega : e ≠ 0))
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_pow ha.ne', mul_zero] at hh
    exact zero_ne_one hh
  rintro ⟨b, hb⟩
  have hφ : (q : ZMod (p^2)) ^ (p^2).totient = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient (hc.pow_right 2))
  have hpow : ((q : ZMod (p^2))^a)^(p-1) = 1 := by
    have heq : a * (p-1) = (p^2).totient * b := by
      rw [hb, Nat.totient_prime_pow hp (by decide : 0 < 2)]
      norm_num
      ring
    rw [← pow_mul, heq, pow_mul, hφ, one_pow]
  have hm := repunit_mod hp hσ (pow_dvd_pow p he)
  have heq : (1 - (p : ZMod (p^2)))^(p-1) = 1 := by
    simpa only [mul_pow, hpow, mul_one, one_pow] using congrArg (· ^ (p-1)) hm
  have hz : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hbin := sq_dvd_add_pow_sub_sub (-(p : ZMod (p^2))) 1 (p-1)
  rw [neg_sq, hz, zero_dvd_iff, ← sub_eq_add_neg, heq, one_pow, one_pow,
    Nat.cast_sub hp.one_le, Nat.cast_one] at hbin
  have heq0 : (p : ZMod (p^2)) = 0 := by
    linear_combination hz - hbin
  have := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff _ _).mp heq0)
  nlinarith [hp.one_lt]

private lemma odd_sigma_square {N : ℕ} (hN : Odd N) (hs : Odd (sigma 1 N)) : IsSquare N := by
  have hn : N ≠ 0 := by rw [Nat.odd_iff] at hN; omega
  have hdiv : N.divisors.filter (fun d => Odd d) = N.divisors :=
    filter_true_of_mem fun _ hd => hN.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  rw [sigma_one_apply, Finset.odd_sum_iff_odd_card_odd, hdiv, Nat.card_divisors hn] at hs
  rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.isSquare_prod
  intro p hp
  have ho : Odd (N.factorization p + 1) := hs.of_dvd_nat (Finset.dvd_prod_of_mem _ hp)
  have he : Even (N.factorization p) := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at ho
    omega
  obtain ⟨b, hb⟩ := he
  exact ⟨p^b, by rw [hb, pow_add]⟩

private lemma odd_square_mod8 {x : ℕ} (hx : Odd x) : (x*x)%8 = 1 := by
  rw [Nat.mul_mod]
  have hh : ∀ t : Fin 8, t.val % 2 = 1 → (t.val*t.val)%8 = 1 := by decide
  apply hh ⟨x % 8, Nat.mod_lt _ (by decide)⟩
  change x%8%2 = 1
  rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 8)]
  exact Nat.odd_iff.mp hx

/-- Every prime power in N has divisor sum bigger than three. Thus q divides
every block sum and the order of every prime factor mod q divides the odd
number of divisors of N. The lower neighbour cannot have odd order mod q. -/
private lemma no_three_sigma {q N k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hk : 0 < k)
    (hne : N+1 = 2*q^k ∨ N = 2*q^k+1) (hN : Odd N) (hs : sigma 1 N = 3*q^k) : False := by
  have hn : N ≠ 0 := by rw [Nat.odd_iff] at hN; omega
  have hkn : Odd (q^k) := (hq.odd_of_ne_two (by omega)).pow
  have hodd : Odd (sigma 1 N) := by rw [hs]; exact (by decide : Odd 3).mul hkn
  have hN8 : N % 8 = 1 := by
    obtain ⟨x, hx⟩ := odd_sigma_square hN hodd
    have hxo := (Nat.odd_mul.mp (hx ▸ hN : Odd (x*x))).1
    rw [hx]
    exact odd_square_mod8 hxo
  rw [Nat.odd_iff] at hkn
  have hplus : N + 1 = 2 * q^k := by omega
  have hdiv : N.divisors.filter (fun d => Odd d) = N.divisors :=
    filter_true_of_mem fun _ hd => hN.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  rw [sigma_one_apply, Finset.odd_sum_iff_odd_card_odd, hdiv] at hodd
  have he (p : ℕ) (hp : p ∈ N.primeFactors) : (p : ZMod q)^N.divisors.card = 1 := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hep := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hpo := hN.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hp3 : 3 ≤ p := by
      have := hpp.two_le
      rw [Nat.odd_iff] at hpo
      omega
    let S := ∑ i ∈ range (N.factorization p + 1), p^i
    have hS : 3 < S := by
      calc
        3 < ∑ i ∈ range 2, p^i := by rw [geom_sum_two]; omega
        _ ≤ S := sum_le_sum_of_subset_of_nonneg
          (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    have hSd : S ∣ 3*q^k := by
      rw [← hs, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
      simp only [Nat.mul_one]
      exact Finset.dvd_prod_of_mem _ hp
    have hdq : q ∣ S := by
      by_contra hv
      have hc := (hq.coprime_iff_not_dvd.mpr hv).symm.pow_right k
      exact hS.not_ge (Nat.le_of_dvd (by decide : 0 < 3) (hc.dvd_of_dvd_mul_right hSd))
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hdq
    simp only [S, Nat.cast_sum, Nat.cast_pow] at hh
    have ht := geom_sum_mul (p : ZMod q) (N.factorization p + 1)
    rw [hh, zero_mul] at ht
    have hL : N.factorization p + 1 ∣ N.divisors.card := by
      rw [Nat.card_divisors hn]
      exact Finset.dvd_prod_of_mem _ hp
    obtain ⟨b, hb⟩ := hL
    rw [hb, pow_mul, sub_eq_zero.mp ht.symm, one_pow]
  have hu : (N : ZMod q)^N.divisors.card = 1 := by
    have hprod := congrArg (fun t : ℕ => (t : ZMod q)) (Nat.prod_primeFactors_pow_factorization hn)
    simp only [Nat.cast_prod, Nat.cast_pow] at hprod
    rw [hprod, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun p hp => ?_
    rw [pow_right_comm, he p hp, one_pow]
  have hz : (N : ZMod q) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hh := congrArg (fun t : ℕ => (t : ZMod q)) hplus
    simpa [ZMod.natCast_self, zero_pow hk.ne'] using hh
  rw [hz, hodd.neg_one_pow] at hu
  have hbad : q ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hu
  have := Nat.le_of_dvd (by decide : 0 < 2) hbad
  omega

/-- In a cyclic unit group a nontrivial root of prime order generates all roots
of that degree. The kernel of the power map has cardinality at most the degree. -/
private lemma repunit_roots {R : Type*} [CommMonoid R] [Finite Rˣ] [IsCyclic Rˣ]
    {x y : R} {L : ℕ} (hL : L.Prime) (hx : x^L = 1) (hy : y^L = 1) (hne : x ≠ 1) :
    ∃ i < L, x^i = y := by
  classical
  obtain ⟨u, rfl⟩ := IsUnit.of_pow_eq_one hx hL.ne_zero
  obtain ⟨v, rfl⟩ := IsUnit.of_pow_eq_one hy hL.ne_zero
  have hu : u^L = 1 := Units.ext (by simpa using hx)
  have hv : v^L = 1 := Units.ext (by simpa using hy)
  have : Fact L.Prime := ⟨hL⟩
  have hord : orderOf u = L := orderOf_eq_prime hu (by rintro rfl; exact hne rfl)
  have hker : Subgroup.zpowers u = (powMonoidHom L : Rˣ →* Rˣ).ker := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr hu)) ?_
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers, hord]
    exact Nat.le_of_dvd hL.pos (Nat.gcd_dvd_right _ _)
  have hmem : v ∈ Subgroup.zpowers u := hker.symm ▸ MonoidHom.mem_ker.mpr hv
  obtain ⟨i, hi, hi'⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hmem)
  exact ⟨i, hord ▸ mem_range.mp hi, by rw [← Units.val_pow_eq_pow_val, hi']⟩

/-- For the same exponent, the smaller divisor sum lies strictly between the smaller
prime power and the larger base. Work modulo the full smaller divisor sum. -/
private lemma repunit_gap_strong {p r q e a b : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hr : r.Prime) (hlt : p < r) (he : 0 < e)
    (hσ : sigma 1 (p^e) = q^a) (hτ : sigma 1 (r^e) = q^b) : p^e < q^a ∧ q^a < r := by
  obtain ⟨hL, _, _⟩ := repunit_length hq (by omega) hp (by omega) he hσ
  rw [sigma_one_apply_prime_pow hp] at hσ
  rw [sigma_one_apply_prime_pow hr] at hτ
  have hpow : p^e < q^a := by
    rw [← hσ, sum_range_succ]
    have hpos : 0 < ∑ i ∈ range e, p^i :=
      sum_pos (fun i _ => pow_pos hp.pos i) ⟨0, mem_range.mpr he⟩
    omega
  have hab : a ≤ b := by
    rw [← Nat.pow_le_pow_iff_right hq.one_lt, ← hσ, ← hτ]
    exact sum_le_sum (fun i _ => Nat.pow_le_pow_left hlt.le i)
  have root (x : ℕ) (h : q^a ∣ ∑ i ∈ range (e+1), x^i) : (x : ZMod (q^a))^(e+1) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp only [Nat.cast_sum, Nat.cast_pow] at hz
    have ht := geom_sum_mul (x : ZMod (q^a)) (e+1)
    rw [hz, zero_mul] at ht
    exact sub_eq_zero.mp ht.symm
  have hle : p < q^a := lt_of_le_of_lt (Nat.le_self_pow he.ne' p) hpow
  have hn : (p : ZMod (q^a)) ≠ 1 := by
    intro hh
    have hm : p ≡ 1 [MOD q^a] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hh)
    exact hp.ne_one (hm.eq_of_lt_of_lt hle (by omega))
  have : NeZero (q^a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : IsCyclic (ZMod (q^a))ˣ := ZMod.isCyclic_units_of_prime_pow q hq (by omega) a
  obtain ⟨i, hi, eq⟩ := repunit_roots hL (root p (dvd_of_eq hσ.symm))
    (root r (by rw [hτ]; exact pow_dvd_pow _ hab)) hn
  rw [← Nat.cast_pow] at eq
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  have hpi := lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos (by omega : i ≤ e)) hpow
  refine ⟨hpow, ?_⟩
  by_contra! h
  rcases h.eq_or_lt with heq | hrq
  · have hm' : p^i % (q^a) = r % (q^a) := hm
    rw [Nat.mod_eq_of_lt hpi, heq, Nat.mod_self] at hm'
    exact (pow_ne_zero i hp.ne_zero) hm'
  · have hir := hm.eq_of_lt_of_lt hpi hrq
    have hi0 : i ≠ 0 := by rintro rfl; simp [hr.ne_one.symm] at hir
    have hpr : p ∣ r := hir ▸ dvd_pow_self p hi0
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr)

/-- In particular, equal exponents force a gap of at least a square. -/
private lemma repunit_gap {p r q e a b : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hr : r.Prime) (hlt : p < r) (he : 0 < e)
    (hσ : sigma 1 (p^e) = q^a) (hτ : sigma 1 (r^e) = q^b) : p^2 ≤ r := by
  obtain ⟨_, ho, _⟩ := repunit_length hq (by omega) hp (by omega) he hσ
  rw [Nat.odd_iff] at ho
  obtain ⟨hpow, hrq⟩ := repunit_gap_strong hq hq5 hp hp5 hr hlt he hσ hτ
  exact (Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)).trans (hpow.trans hrq).le

/-- If the joint ratio for all pure blocks away from three is at most 20/19,
the q-part estimate leaves at most two other blocks. Then σ(N) = 3q^k,
contrary to the obstruction at the factor three. -/
private theorem rich_blocks {q N k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hn : 38 ≤ q^k) (hN : Odd N) (hne : N+1 = 2*q^k ∨ N = 2*q^k+1)
    (hd : q^k ∣ sigma 1 N) (hbig : 2*q^k < sigma 1 N)
    (hprod : ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ N.primeFactors ∧ 5 ≤ p ∧
        ∃ a : ℕ, sigma 1 (p^N.factorization p)=q^a) →
      19*(∏ p ∈ T, sigma 1 (p^N.factorization p)) ≤
        20 * (∏ p ∈ T, p^N.factorization p)) : False := by
  classical
  have hn0 : N ≠ 0 := by omega
  let S := N.primeFactors
  let x (p : ℕ) := p^N.factorization p
  let y (p : ℕ) := sigma 1 (x p)
  have h3 (p : ℕ) (hp : p ∈ S) : 3 ≤ p := by
    have := (prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
    omega
  have h5 (p : ℕ) (hp : p ∈ S) (h : p ≠ 3) : 5 ≤ p := by
    have := h3 p hp
    have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
    omega
  have hx : (∏ p ∈ S, x p) = N := (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hy : sigma 1 N = ∏ p ∈ S, y p := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0]
    exact prod_congr N.support_factorization (fun _ _ => rfl)
  have hc (p : ℕ) (hp : p ∈ S) : ∃ a b : ℕ, ¬ q ∣ b ∧ y p = q^a*b :=
    Nat.exists_eq_pow_mul_and_not_dvd
      (sigma_pos_iff.mpr (pow_pos (prime_of_mem_primeFactors hp).pos _)).ne' q hq.ne_one
  choose! a b hb heq using hc
  let v (p : ℕ) := q^(a p)
  have hc' : (q^k).Coprime (∏ p ∈ S, b p) := Nat.Coprime.pow_left k
    (Nat.Coprime.prod_right (fun p hp => hq.coprime_iff_not_dvd.mpr (hb p hp)))
  have hlo : q^k ≤ ∏ p ∈ S, v p := by
    apply Nat.le_of_dvd (prod_pos (fun p _ => pow_pos hq.pos _))
    apply hc'.dvd_of_dvd_mul_right
    rw [← prod_mul_distrib]
    convert hd using 1
    exact (prod_congr rfl (fun p hp => (heq p hp).symm)).trans hy.symm
  have hpos (p : ℕ) (hp : p ∈ S) : 1 ≤ b p :=
    Nat.pos_of_ne_zero (fun hz => hb p hp (by rw [hz]; exact dvd_zero _))
  have hsle (p : ℕ) (hp : p ∈ S) : v p ≤ y p := by
    rw [heq p hp]
    exact Nat.le_mul_of_pos_right _ (hpos p hp)
  let T := S.filter fun p => 5 ≤ p ∧ b p = 1
  let U := S \ T
  have hT : T ⊆ S := filter_subset _ _
  have hU : U ⊆ S := sdiff_subset
  have hsT : 19*(∏ p ∈ T, y p) ≤ 20*(∏ p ∈ T, x p) := by
    apply hprod
    intro p hp
    obtain ⟨hp',hp5,hb₁⟩ := mem_filter.mp hp
    exact ⟨hp',hp5,a p, by simpa only [hb₁,mul_one] using heq p hp'⟩
  have hvT : 19*(∏ p ∈ T, v p) ≤ 20*(∏ p ∈ T, x p) :=
    le_trans (Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => hsle p (hT hp)))) hsT
  have combine (f : ℕ → ℕ) {A B : ℕ}
      (hT' : 19*(∏ p ∈ T, f p) ≤ 20*(∏ p ∈ T, x p))
      (hU' : A*(∏ p ∈ U, f p) ≤ B*(∏ p ∈ U, x p)) :
      19*A*(∏ p ∈ S, f p) ≤ 20*B*N := by
    have h := Nat.mul_le_mul hU' hT'
    rw [mul_mul_mul_comm, mul_mul_mul_comm B, prod_sdiff hT, prod_sdiff hT, hx] at h
    simpa only [Nat.mul_comm 19, Nat.mul_comm 20] using h
  have kill (h : 8000*(∏ p ∈ U, v p) ≤ 3630*(∏ p ∈ U, x p)) : False := by
    have := combine v hvT h
    omega
  have hhigh (r : ℕ) (hr : r ∈ U) : 2*y r ≤ 3*x r :=
    block_scale (prime_of_mem_primeFactors (hU hr)) (h3 r (hU hr))
  have hlow (r : ℕ) (hr : r ∈ U) (hne' : b r ≠ 1) : 20*v r ≤ 11*x r := by
    have hpos' := hpos r (hU hr)
    exact impure_cost hq hq5 (prime_of_mem_primeFactors (hU hr)) (h3 r (hU hr))
      (heq r (hU hr)) (by omega)
  have hrest (r : ℕ) (hr : r ∈ U) (hne' : r ≠ 3) : b r ≠ 1 :=
    fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hU hr,h5 r (hU hr) hne',h⟩)
  have hfew : U.card ≤ 2 := by
    by_contra! h
    obtain ⟨p,hp,hp3⟩ : ∃ p ∈ U, ∀ r ∈ U, r ≠ p → r ≠ 3 := by
      by_cases ht : 3 ∈ U
      · exact ⟨3, ht, fun _ _ he => he⟩
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by omega)
      exact ⟨p,hp, fun r hr _ e => ht (e ▸ hr)⟩
    have hhigh' : 20*v p ≤ 30*x p := by
      have := hsle p (hU hp)
      have := hhigh p hp
      omega
    exact kill (product_three (show 3 ≤ U.card by omega) hp (by decide : 0 < 20)
      (by decide : 11 ≤ 20) hhigh' (fun r hr he => hlow r hr (hrest r hr (hp3 r hr he))))
  have hσU : 8*(∏ p ∈ U, y p) ≤ 15*(∏ p ∈ U, x p) := by
    have hsmall (p r : ℕ) (hp : p ∈ U) (hr : r ∈ U) (hlt : p < r) :
        8*(y p*y r) ≤ 15*(x p*x r) := by
      have := h3 p (hU hp)
      have hh : 4*y r ≤ 5*x r :=
        block_scale (prime_of_mem_primeFactors (hU hr)) (h5 r (hU hr) (by omega))
      convert Nat.mul_le_mul (hhigh p hp) hh using 1 <;> ring
    generalize hcard : U.card = c at hfew
    interval_cases c
    · simp [card_eq_zero.mp hcard]
    · obtain ⟨p,hp⟩ := card_eq_one.mp hcard
      have := hhigh p (hp.symm ▸ mem_singleton_self p)
      rw [hp, prod_singleton, prod_singleton]
      omega
    · obtain ⟨p,r,hnpr,he⟩ := card_eq_two.mp hcard
      have hp : p ∈ U := he.symm ▸ mem_insert_self _ _
      have hr : r ∈ U := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [he, prod_insert (by simp [hnpr]), prod_insert (by simp [hnpr]), prod_singleton,
        prod_singleton]
      rcases lt_or_gt_of_ne hnpr with h | h
      · exact hsmall p r hp hr h
      · rw [Nat.mul_comm (y p), Nat.mul_comm (x p)]
        exact hsmall r p hr hp h
  have hσ : sigma 1 N = 3*q^k := by
    have hh := combine y hsT hσU
    rw [← hy] at hh
    obtain ⟨c,hc⟩ := hd
    have hcl : 3 ≤ c := by
      by_contra! h
      have := Nat.mul_le_mul_left (q^k) (show c ≤ 2 by omega)
      omega
    have hcu : c < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left (q^k) h
      omega
    rw [hc, show c = 3 by omega, Nat.mul_comm]
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hn
    omega
  exact no_three_sigma hq (by omega) hk hne hN hσ

/-- For a fixed repunit length, successive bases grow at least quadratically.
The product is controlled by its first factor, independently of the count. -/
private theorem length_product (T : Finset ℕ)
    (hg : ∀ p ∈ T, ∀ r ∈ T, p < r → p^2 ≤ r)
    (B : ℕ) (hb : 2 ≤ B) (hT : ∀ p ∈ T, B ≤ p) :
    1 - 1 / ((B : ℝ)-1) ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  induction T using Finset.induction_on_min generalizing B with
  | empty =>
    rw [prod_empty]
    have hb' : (2:ℝ) ≤ B := by exact_mod_cast hb
    exact sub_le_self _ (one_div_nonneg.mpr (by linarith))
  | insert p T lt ih =>
    have hp := hT p (mem_insert_self _ _)
    have hbp : (B : ℝ) ≤ p := by exact_mod_cast hp
    have hbr : (2:ℝ) ≤ B := by exact_mod_cast hb
    have hp' : (0:ℝ) < p := by linarith
    have hr : (0:ℝ) < (p:ℝ)^2-1 := by nlinarith
    have hh := ih (fun r hr s hs => hg _ (mem_insert_of_mem hr) _ (mem_insert_of_mem hs))
      (p^2) (by nlinarith) (fun r h => hg _ (mem_insert_self _ _) _ (mem_insert_of_mem h) (lt r h))
    rw [Nat.cast_pow] at hh
    rw [prod_insert (fun h => (lt_irrefl p) (lt p h))]
    calc
      _ ≤ 1 - 1 / ((p:ℝ)-1) := by
        apply sub_le_sub_left
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      _ ≤ (1-1/(p:ℝ))*(1-1/((p:ℝ)^2-1)) := by
        have h1 : (0:ℝ) < (p:ℝ)-1 := by linarith
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hh
        (sub_nonneg.mpr ((div_le_iff₀ hp').mpr (by linarith)))

private theorem many_lengths {q : ℕ}
    (T : Finset ℕ) (E : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 1000000 ≤ p ∧ 0 < E p ∧ (E p+1).Prime ∧ E p+1 ∣ q-1)
    (hg : ∀ p ∈ T, ∀ r ∈ T, p < r → E p = E r → p^2 ≤ r)
    (hc : (T.image (fun p => E p + 1)).card ≤ 50000) :
    19*(∏ p ∈ T, sigma 1 (p^E p)) ≤ 20 * (∏ p ∈ T, p^E p) := by
  let L := T.image (fun p => E p + 1)
  let F (p : ℕ) := E p + 1
  let w (p : ℕ) := 1 - 1/(p:ℝ)
  have hmap (p : ℕ) (h : p ∈ T) : F p ∈ L := by
    exact mem_image_of_mem F h
  have hlow : (19:ℝ)/20 ≤ ∏ p ∈ T, w p := by
    have size : (L.card:ℝ) ≤ 50000 := by exact_mod_cast hc
    rw [← prod_fiberwise_of_maps_to hmap]
    calc
      _ ≤ 1+(L.card : ℝ)* (-(1:ℝ)/1000000) := by linarith only [size]
      _ ≤ (1+ (-(1:ℝ)/1000000))^L.card := one_add_mul_le_pow (by norm_num) _
      _ = ∏ _i ∈ L, (1 + (-(1:ℝ)/1000000)) := (prod_const _).symm
      _ ≤ _ := by
        refine prod_le_prod (fun _ _ => by norm_num) (fun i _ => ?_)
        have hw : 1+ (-(1:ℝ)/1000000) = 1 - 1 / ((↑(1000001:ℕ) : ℝ)-1) := by norm_num
        rw [hw]
        apply length_product _ _ _ (by decide)
        · intro p h
          obtain ⟨pr,ge,_⟩ := hp p (mem_filter.mp h).1
          have ne : p ≠ 1000000 := by
            intro eq
            rw [eq] at pr
            exact (by norm_num : ¬ Nat.Prime 1000000) pr
          omega
        · intro p h r j lt
          obtain ⟨hp',hi⟩ := mem_filter.mp h
          obtain ⟨hr',hj⟩ := mem_filter.mp j
          apply hg p hp' r hr' lt
          unfold F at hi hj
          omega
  let S (p : ℕ) := (sigma 1 (p^E p) : ℝ)
  have hpt (p : ℕ) (h : p ∈ T) : 0 ≤ w p ∧ w p * S p ≤ (p:ℝ)^E p := by
    have pr := (hp p h).1
    have pp : (1:ℝ) < p := by exact_mod_cast pr.one_lt
    have pp' : (0:ℝ) < p := by linarith
    have he : ((p:ℝ)-1) * S p ≤ p*(p:ℝ)^E p := by
      have hh := block_scale (e := E p) (f := p-1) pr (by have := pr.one_lt; omega)
      rw [Nat.sub_add_cancel pr.one_le] at hh
      have h' : (↑(p-1:ℕ) : ℝ) * S p ≤ p*(p:ℝ)^E p := by
        unfold S
        exact_mod_cast hh
      rwa [Nat.cast_sub pr.one_le, Nat.cast_one] at h'
    unfold w
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ pp').mpr (by linarith))
    · rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp, div_mul_eq_mul_div, div_le_iff₀ pp', mul_comm _ (p:ℝ)]
      exact he
  have hfinal : (19:ℝ)/20 * (∏ p ∈ T, S p) ≤ ∏ p ∈ T, (p:ℝ)^E p := by
    apply (mul_le_mul_of_nonneg_right hlow
      (prod_nonneg (fun p _ => show 0 ≤ S p by unfold S; positivity))).trans
    rw [← prod_mul_distrib]
    apply prod_le_prod (fun p h => mul_nonneg (hpt p h).1 (by unfold S; positivity))
    exact fun p h => (hpt p h).2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm _ (20:ℝ)] at hfinal
  unfold S at hfinal
  exact_mod_cast hfinal

private theorem split_neighbors {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ (4*n^2-1).divisors, d) = sigma 1 (2*n-1)*sigma 1 (2*n+1) := by
  have cop : Nat.Coprime (2*n-1) (2*n+1) := by
    have eq : 2*n+1 = 2*n-1+2 := by omega
    rw [eq, Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have fac : 4*n^2-1 = (2*n-1)*(2*n+1) := by
    rw [Nat.sub_mul]
    ring_nf
    omega
  rw [fac, ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime cop]

private theorem at_one_neighbor {q k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (hd : Nat.totient (2*(q^k)^2) ∣ sigma 1 (2*q^k-1)*sigma 1 (2*q^k+1))
    (hbad : ¬ (2*q^k-1).Prime) :
    25 ≤ q^k ∧ ∃ N : ℕ, Odd N ∧ (N+1=2*q^k ∨ N=2*q^k+1) ∧ ¬ q ∣ N ∧
      q^k ∣ sigma 1 N ∧ 2*q^k < sigma 1 N := by
  have hn : 25 ≤ q^k := by
    by_cases large : 5 ≤ q
    · exact (Nat.pow_le_pow_left large 2).trans (Nat.pow_le_pow_right hq.pos hk)
    have hq' := hq.eq_two_or_odd.resolve_left (by omega)
    have : q = 3 := by omega
    subst q
    by_cases eq : k = 2
    · subst k
      exact False.elim (hbad (by decide))
    · exact (by decide : 25 ≤ 3^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cop := (Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega)))).pow_right k
  have div : q^(2*k-1) ∣ sigma 1 (2*q^k-1)*sigma 1 (2*q^k+1) := by
    rw [Nat.totient_mul (cop.pow_right 2), Nat.totient_two, one_mul, ← pow_mul,
      mul_comm k 2, Nat.totient_prime_pow hq (by omega)] at hd
    exact (dvd_mul_right _ _).trans hd
  have ml := (sigma_pos_iff (k := 1)).mpr (by omega : 0 < 2*q^k-1)
  have pl := (sigma_pos_iff (k := 1)).mpr (by omega : 0 < 2*q^k+1)
  have h := (hq.pow_dvd_iff_le_factorization (Nat.mul_pos ml pl).ne').mp div
  rw [Nat.factorization_mul ml.ne' pl.ne', Finsupp.add_apply] at h
  have hnq : q ∣ 2*q^k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  refine ⟨hn, ?_⟩
  by_cases hm : k ≤ (sigma 1 (2*q^k-1)).factorization q
  · have eq : 2*q^k-1+1 = 2*q^k := by omega
    refine ⟨2*q^k-1, Nat.odd_iff.mpr (by omega), .inl eq, ?_,
      (hq.pow_dvd_iff_le_factorization ml.ne').mpr hm, ?_⟩
    · intro hd'
      have h := Nat.dvd_sub hnq hd'
      rw [show 2*q^k-(2*q^k-1)=1 by omega] at h
      exact hq.not_dvd_one h
    · rw [sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self]
      have hsum : 0 < ∑ t ∈ (2*q^k-1).properDivisors, t := by
        apply lt_of_lt_of_le (by decide : 0 < 1)
        exact single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _)
          (one_mem_properDivisors_iff_one_lt.mpr (by omega))
      have hne := mt sum_properDivisors_eq_one_iff_prime.mp hbad
      omega
  · refine ⟨2*q^k+1, Nat.odd_iff.mpr (by omega), .inr rfl, ?_,
      (hq.pow_dvd_iff_le_factorization pl.ne').mpr (by omega), ?_⟩
    · intro hd'
      exact hq.not_dvd_one ((Nat.dvd_add_right hnq).mp hd')
    · rw [sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self]
      omega

private theorem binary_case {k : ℕ} (hk : 2 ≤ k)
    (hd : Nat.totient (2*(2^k)^2) ∣ sigma 1 (2*2^k-1)*sigma 1 (2*2^k+1)) :
    (2*2^k-1).Prime := by
  by_cases eq : k = 2
  · subst k; decide
  have hn : 6 ≤ 2^k := (by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply Binary.power_of_two hn rfl
  have phi : Nat.totient (2*(2^k)^2) = 2*2^k*Nat.totient (2^k) := by
    rw [← pow_mul (2:ℕ) k 2, ← pow_succ', Nat.totient_prime_pow_succ Nat.prime_two,
      Nat.totient_prime_pow Nat.prime_two (show 0 < k by omega), ← pow_succ']
    norm_num
    rw [← pow_add]
    congr 1
    omega
  simpa only [phi, sigma_one_apply] using hd

/-- The two pure blocks together force a+b ≤ k. -/
private theorem joint_size {p r q N e f a b k : ℕ} (hq : 5 ≤ q) (hk : 25 ≤ q^k)
    (hne : N+1=2*q^k ∨ N=2*q^k+1)
    (hp : p.Prime) (hr : r.Prime) (hn : r < p) (hr3 : 3 ≤ r) (hp5 : 5 ≤ p)
    (hdp : p^e ∣ N) (hdr : r^f ∣ N)
    (hsp : sigma 1 (p^e) = q^a) (hsr : sigma 1 (r^f) = q^b) : a+b ≤ k := by
  have cop := (Nat.coprime_primes hp hr).mpr hn.ne'
  have hdiv := ((cop.pow_left e).pow_right f).mul_dvd_of_dvd_of_dvd hdp hdr
  have hle := Nat.le_of_dvd (by omega : 0 < N) hdiv
  have h := Nat.mul_le_mul (block_scale (e := e) (f := 4) hp hp5)
    (block_scale (e := f) (f := 2) hr hr3)
  rw [hsp, hsr, mul_mul_mul_comm, mul_mul_mul_comm (4+1), ← pow_add] at h
  by_contra! hsmall
  have hpow := Nat.pow_le_pow_right (by omega : 0 < q) (show k+1 ≤ a+b by omega)
  rw [pow_succ] at hpow
  have := Nat.mul_le_mul_left (q^k) hq
  omega

private theorem repunit_sign {p e q k a : ℕ} (hp : p.Prime) (he : 0 < e)
    (hσ : sigma 1 (p^e) = q^a) {x : ℤ} (hc : 2 * (q : ZMod p)^k = x) :
    (2 : ZMod p)^a = (x : ZMod p)^a := by
  have heq : (q : ZMod p)^a = 1 := by
    have := repunit_mod hp hσ (dvd_pow_self p (by omega : e ≠ 0))
    simpa using this
  rw [← hc, mul_pow, pow_right_comm (q : ZMod p), heq, one_pow, mul_one]

/-- Every odd prime-power counterexample requires two repunits on the same side.
The larger base alone gives a nontrivial Nagell--Ljunggren solution. -/
theorem obstruction {q k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (hd : Nat.totient (2*(q^k)^2) ∣ sigma 1 (2*q^k-1)*sigma 1 (2*q^k+1))
    (hbad : ¬ (2*q^k-1).Prime) :
    7 ≤ q ∧ 4 ≤ k ∧ ∃ p r e f a b : ℕ, ∃ x : ℤ, (x=1 ∨ x= -1) ∧
      p.Prime ∧ r.Prime ∧ 3 ≤ r ∧ r < p ∧ (e+1).Prime ∧ Odd (e+1) ∧ e+1 ∣ q-1 ∧
      (f+1).Prime ∧ Odd (f+1) ∧ f+1 ∣ q-1 ∧
      3 ≤ a ∧ 0 < b ∧ a+b ≤ k ∧ ¬ p ∣ a ∧ ¬ r ∣ b ∧
      3 ≤ orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a ∧
      (2 : ZMod p)^a = (x : ZMod p)^a ∧ (2 : ZMod r)^b = (x : ZMod r)^b ∧
      (∑ i ∈ range (e+1), p^i) = q^a ∧ (∑ i ∈ range (f+1), r^i) = q^b ∧
      ((2 : ZMod (p^e))^a = (1-p)^k ∨ (2 : ZMod (p^e))^a = -((1-p)^k)) ∧
      (r = 3 ∨ 3 ≤ b) := by
  obtain ⟨hl,N,hN,hne,hnd,hs,hb⟩ := at_one_neighbor hq hq3 hk hd hbad
  obtain ⟨p,hp,r,hr,hpr,pure1,pure2⟩ :=
    two_pure hq hq3 hl hN hne hnd ⟨k,rfl⟩ hs hb (by
      intro _ _ _ _ _ _ _ _ _ _ _ _ h
      exact no_three_sigma hq hq3 (by omega) hne hN h)
  have pick : ∃ p ∈ N.primeFactors, ∃ r ∈ N.primeFactors, r < p ∧
      (∃ a : ℕ, sigma 1 (p^N.factorization p)=q^a) ∧
      (∃ b : ℕ, sigma 1 (r^N.factorization r)=q^b) := by
    rcases lt_or_gt_of_ne hpr with h|h
    · exact ⟨r,hr,p,hp,h,pure2,pure1⟩
    · exact ⟨p,hp,r,hr,h,pure1,pure2⟩
  obtain ⟨p,hp,r,hr,hrp,⟨a,ha⟩,⟨b,hb⟩⟩ := pick
  have facts (s : ℕ) (h : s ∈ N.primeFactors) :
      s.Prime ∧ 3 ≤ s ∧ 0 < N.factorization s ∧ s^N.factorization s ∣ N := by
    obtain ⟨pr,d,ne⟩ := mem_primeFactors.mp h
    have := pr.two_le
    have := Nat.odd_iff.mp (hN.of_dvd_nat d)
    exact ⟨pr,by omega,pr.factorization_pos_of_dvd ne d,Nat.ordProj_dvd N s⟩
  obtain ⟨pp,hp3,he,hdp⟩ := facts p hp
  obtain ⟨rp,hr3,hf,hdr⟩ := facts r hr
  have hp5 : 5 ≤ p := by have := pp.eq_two_or_odd.resolve_left (by omega); omega
  obtain ⟨ha3,horder,hod,pl,ol,dl,con⟩ := repunit_block hq hq3 hdp hne pp hp5 he ha
  obtain ⟨rl,orl,drl⟩ := repunit_length hq hq3 rp hr3 hf hb
  have he2 : 2 ≤ N.factorization p := by rw [Nat.odd_iff] at ol; omega
  have hf2 : 2 ≤ N.factorization r := by rw [Nat.odd_iff] at orl; omega
  have hq7 : 7 ≤ q := by
    have hc : 2 ∣ q-1 := Nat.dvd_of_mod_eq_zero
      (by have := hq.eq_two_or_odd.resolve_left (by omega); omega)
    have h := (Nat.coprime_two_left.mpr ol).mul_dvd_of_dvd_of_dvd hc dl
    have := Nat.le_of_dvd (by omega : 0 < q-1) h
    omega
  have hb0 : 0 < b := by
    have := repunit_gt rp.one_lt (show 1 < N.factorization r + 1 by omega)
    rw [sigma_one_apply_prime_pow rp] at hb
    by_contra! h
    rw [show b = 0 by omega, pow_zero] at hb
    omega
  have hsz := joint_size (by omega) hl hne pp rp hrp hr3 hp5 hdp hdr ha hb
  have sign : ∃ x : ℤ, (x=1 ∨ x= -1) ∧ 2*(q:ZMod p)^k = x ∧ 2*(q:ZMod r)^k = x := by
    have hpz := (ZMod.natCast_eq_zero_iff N p).mpr (dvd_of_mem_primeFactors hp)
    have hrz := (ZMod.natCast_eq_zero_iff N r).mpr (dvd_of_mem_primeFactors hr)
    rcases hne with h|h
    · exact ⟨1, .inl rfl, by simpa [hpz] using congrArg (fun t : ℕ => (t:ZMod p)) h.symm,
         by simpa [hrz] using congrArg (fun t : ℕ => (t:ZMod r)) h.symm⟩
    · refine ⟨-1, .inr rfl, ?_, ?_⟩
      · simp only [Int.cast_neg,Int.cast_one]
        exact eq_neg_of_add_eq_zero_left (by simpa [h] using hpz)
      · simp only [Int.cast_neg,Int.cast_one]
        exact eq_neg_of_add_eq_zero_left (by simpa [h] using hrz)
  obtain ⟨x,hx,hxp,hxr⟩ := sign
  refine ⟨hq7, by omega, p,r,_,_,a,b,x,hx,pp,rp,hr3,hrp,pl,ol,dl,rl,orl,drl,ha3,hb0,hsz,
    repunit_exponent pp he2 ha, repunit_exponent rp hf2 hb, horder,hod,repunit_sign pp he ha hxp,
    repunit_sign rp hf hb hxr, by rwa [← sigma_one_apply_prime_pow pp],
    by rwa [← sigma_one_apply_prime_pow rp], con, ?_⟩
  by_cases h : r = 3
  · exact .inl h
  · have := rp.eq_two_or_odd.resolve_left (by omega)
    exact .inr (repunit_block hq hq3 hdr hne rp (by omega) hf hb).1

/-- The gap principle alone already forces many prime divisors of q-1
assuming the small-base exclusion for the nontrivial repunits. -/
theorem many_prime_factors {q k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (hd : Nat.totient (2*(q^k)^2) ∣ sigma 1 (2*q^k-1)*sigma 1 (2*q^k+1))
    (hpr : ¬ (2*q^k-1).Prime)
    (small : ∀ p q e a : ℕ, p.Prime → q.Prime → 5 ≤ p → 7 ≤ q → 0 < e →
      (e+1).Prime → Odd (e+1) → 3 ≤ a →
      (∑ i ∈ range (e+1), p^i) = q^a → 1000000 ≤ p) :
    50000 < (q-1).primeFactors.card := by
  by_contra! hc
  obtain ⟨hq7,hk4,_⟩ := obstruction hq hq3 hk hd hpr
  obtain ⟨_,N,hN,hne,_,hs,hb⟩ := at_one_neighbor hq hq3 hk hd hpr
  have hlarge : 38 ≤ q^k := (by decide : 38 ≤ 7^4).trans
    ((Nat.pow_le_pow_left hq7 4).trans (Nat.pow_le_pow_right hq.pos hk4))
  apply rich_blocks hq (by omega) hlarge hN hne hs hb
  intro T hT
  let E (p : ℕ) := N.factorization p
  have blocks (p : ℕ) (h : p ∈ T) :
      p.Prime ∧ 1000000 ≤ p ∧ 0 < E p ∧ (E p + 1).Prime ∧
        Odd (E p + 1) ∧ E p + 1 ∣ q-1 ∧
        ∃ a : ℕ, 3 ≤ a ∧ ¬ p ∣ a ∧ 3 ≤ orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a ∧
          ((2 : ZMod p)^a = 1 ∨ (2 : ZMod p)^a = -1) ∧
          (∑ i ∈ range (E p + 1), p^i) = q^a := by
    obtain ⟨hm,hp5,a,ha⟩ := hT p h
    obtain ⟨pr,dvd,ne⟩ := mem_primeFactors.mp hm
    have ep : 0 < E p := pr.factorization_pos_of_dvd ne dvd
    obtain ⟨ha3,lo,ord,prime,odd,d,_⟩ :=
      repunit_block hq hq3 (Nat.ordProj_dvd N p) hne pr hp5 ep ha
    have hsum : (∑ i ∈ range (E p + 1), p^i) = q^a := by
      rwa [← sigma_one_apply_prime_pow pr]
    refine ⟨pr, small p q (E p) a pr hq hp5 hq7 ep prime odd ha3 hsum, ep, prime, odd, d,
      a, ha3, repunit_exponent pr (by rw [Nat.odd_iff] at odd; unfold E at ep; omega) ha, lo, ord, ?_, hsum⟩
    rcases repunit_side dvd hne with pos|neg
    · exact .inl (by simpa using repunit_sign (x := 1) pr ep ha (by simpa using pos))
    · have hpm : (2 : ZMod p)^a = (-1)^a := by
        simpa using repunit_sign (x := -1) pr ep ha (by simpa using neg)
      rcases Nat.even_or_odd a with he|ho
      · exact .inl (hpm.trans he.neg_one_pow)
      · exact .inr (hpm.trans ho.neg_one_pow)
  by_cases bounded : (T.image (fun p => E p+1)).card ≤ 50000
  · apply many_lengths (q := q) T E _ _ bounded
    · intro p h
      obtain ⟨pr,ge,ep,pl,_,d,_⟩ := blocks p h
      exact ⟨pr,ge,ep,pl,d⟩
    · intro p hp r hr lt eq
      obtain ⟨hp',hp5,a,ha⟩ := hT p hp
      obtain ⟨hr',_,b,hb⟩ := hT r hr
      have ep := (blocks p hp).2.2.1
      unfold E at eq
      rw [← eq] at hb
      exact repunit_gap hq (by omega) (prime_of_mem_primeFactors hp') hp5
        (prime_of_mem_primeFactors hr') lt ep ha hb
  have sub : T.image (fun p => E p+1) ⊆ (q-1).primeFactors := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
    obtain ⟨_,_,_,pr,_,d,_⟩ := blocks p hp
    exact mem_primeFactors.mpr ⟨pr,d,by omega⟩
  have h : 50000 < (T.image (fun p => E p+1)).card := by omega
  exact False.elim ((not_lt.mpr hc) (h.trans_le (card_le_card sub)))

/-- The factor 4 in the divisor sum must come from a prime r ≡ 3 mod 4
raised to an odd exponent. Unless r = 3, this forces r ≡ -1 mod q.
All remaining primes then have odd order modulo q. -/
private lemma no_four_with_three {q N k : ℕ} (hq : q.Prime) (hq59 : 59 ≤ q) (hk : 4 ≤ k)
    (he : N = 2*q^k+1) (hN : Odd N) (hd : q^k ∣ sigma 1 N) (hs : sigma 1 N < 8*q^k)
    (h3 : 3 ∈ N.primeFactors) (hpure : sigma 1 (3^N.factorization 3) = q) : False := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have hqodd := hq.odd_of_ne_two (by omega)
  have hkn : Odd (q^k) := hqodd.pow
  have hf (p) (hp : p ∈ N.primeFactors) : Odd p := hN.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hN4 : (N : ZMod 4) = 3 := by
    rw [Nat.odd_iff] at hkn
    have hh : N ≡ 3 [MOD 4] := show N % 4 = 3 by omega
    simpa using (ZMod.natCast_eq_natCast_iff _ _ 4).mpr hh
  have hr : ∃ r ∈ N.primeFactors, 4 ∣ r+1 ∧ Odd (N.factorization r) := by
    by_contra h
    have hprod := congrArg (fun t : ℕ => (t : ZMod 4)) (Nat.prod_primeFactors_pow_factorization hn)
    simp only [Nat.cast_prod, Nat.cast_pow] at hprod
    have hall : (N : ZMod 4) = 1 := by
      rw [hprod]
      refine prod_eq_one fun p hp => ?_
      have ho := Nat.odd_iff.mp (hf _ hp)
      by_cases h4 : 4 ∣ p+1
      · have hpm : (p : ZMod 4) = -1 := by
          apply eq_neg_of_add_eq_zero_left
          simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h4
        have hev : Even (N.factorization p) := Nat.not_odd_iff_even.mp fun o => h ⟨p,hp,h4,o⟩
        rw [hpm, hev.neg_one_pow]
      · have hpm : (p : ZMod 4) = 1 := by
          have hh : p ≡ 1 [MOD 4] := show p % 4 = 1 by omega
          simpa using (ZMod.natCast_eq_natCast_iff _ _ 4).mpr hh
        rw [hpm, one_pow]
    exact (by decide : (3 : ZMod 4) ≠ 1) (hN4.symm.trans hall)
  obtain ⟨r, hr, hr4, hre⟩ := hr
  let S (p : ℕ) := sigma 1 (p^N.factorization p)
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hsdiv : r+1 ∣ S r := by
    unfold S
    rw [sigma_one_apply_prime_pow hrp]
    obtain ⟨a, ha⟩ := hre
    rw [show N.factorization r+1 = 2*(a+1) by omega, repunit_mul hrp.one_lt, geom_sum_two]
    exact dvd_mul_right _ _
  have hrneq : r ≠ 3 := by
    intro hx
    have hh : 4 ∣ S r := hr4.trans hsdiv
    rw [hx, show S 3 = q from hpure] at hh
    have := Nat.odd_iff.mp hqodd
    omega
  let T := N.primeFactors.erase r
  have hsprod : S r * (∏ p ∈ T, S p) = sigma 1 N := by
    unfold T
    rw [Finset.mul_prod_erase _ S hr, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [S, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.mul_one]
  have hsdivN : S r ∣ sigma 1 N := ⟨_, hsprod.symm⟩
  have hc : Nat.Coprime 4 (q^k) := (Nat.coprime_two_left.mpr hkn).pow_left 2
  have hm : 4*q^k ∣ sigma 1 N := hc.mul_dvd_of_dvd_of_dvd (hr4.trans (hsdiv.trans hsdivN)) hd
  have hs4 : sigma 1 N = 4*q^k := by
    obtain ⟨t, ht⟩ := hm
    have hpos := (sigma_pos_iff (k := 1)).mpr (Nat.pos_of_ne_zero hn)
    have ht1 : t ≤ 1 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (4*q^k) (show 2 ≤ t by omega)
      omega
    have htz : t ≠ 0 := by rintro rfl; simp [ht] at hpos
    simpa [show t = 1 by omega] using ht
  have hdq : q ∣ r+1 := by
    by_contra hv
    have hc' := (hq.coprime_iff_not_dvd.mpr hv).symm.pow_right k
    have hh := hsdiv.trans hsdivN
    rw [hs4] at hh
    have := Nat.le_of_dvd (by decide : 0 < 4) (hc'.dvd_of_dvd_mul_right hh)
    have hrt := hrp.two_le
    omega
  have hT : (∏ p ∈ T, S p) ∣ q^k := by
    obtain ⟨b, hb⟩ := hr4.trans hsdiv
    rw [hb, mul_assoc, hs4] at hsprod
    exact ⟨b, by rw [mul_comm]; exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hsprod).symm⟩
  let L := ∏ p ∈ T, (N.factorization p+1)
  have aux (p) (hp : p ∈ T) : Odd (N.factorization p+1) ∧ (p : ZMod q)^L = 1 := by
    have hpn := (mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hep := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn)
    have hp3 : 3 ≤ p := by
      have ht := hpp.two_le
      have := Nat.odd_iff.mp (hf p hpn)
      omega
    have hpd : sigma 1 (p^N.factorization p) ∣ q^k := (Finset.dvd_prod_of_mem S hp).trans hT
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hq).mp hpd
    have ho := (repunit_length hq (by omega) hpp hp3 hep ha).2.1
    rw [sigma_one_apply_prime_pow hpp] at ha
    have hlen : 1 < N.factorization p+1 := by omega
    have hdq' := repunit_dvd hq (hlen.trans (repunit_gt hpp.one_lt hlen)) (dvd_of_eq ha)
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hdq'
    simp only [Nat.cast_sum, Nat.cast_pow] at hh
    have ht := geom_sum_mul (p : ZMod q) (N.factorization p + 1)
    rw [hh, zero_mul] at ht
    have hL : N.factorization p+1 ∣ L := Finset.dvd_prod_of_mem (fun i => N.factorization i+1) hp
    obtain ⟨b, hb⟩ := hL
    exact ⟨ho, by rw [hb, pow_mul, sub_eq_zero.mp ht.symm, one_pow]⟩
  have hLo : Odd L := Nat.coprime_two_left.mp (Nat.coprime_prod_right_iff.mpr
    fun p hp => (aux p hp).1.coprime_two_left)
  have hrminus : (r : ZMod q) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hdq
  have hp : (N : ZMod q)^L = -1 := by
    have hprod := congrArg (fun t : ℕ => (t : ZMod q)) (Nat.prod_primeFactors_pow_factorization hn)
    simp only [Nat.cast_prod, Nat.cast_pow] at hprod
    have hrest : (∏ p ∈ T, (p : ZMod q)^N.factorization p)^L = 1 := by
      rw [← Finset.prod_pow]
      refine prod_eq_one fun p hp => ?_
      rw [pow_right_comm, (aux p hp).2, one_pow]
    rw [hprod, ← Finset.mul_prod_erase _ _ hr, mul_pow, hrest, hrminus, hre.neg_one_pow,
      hLo.neg_one_pow, mul_one]
  have hz : (N : ZMod q) = 1 := by
    rw [he]
    simp [zero_pow (show k ≠ 0 by omega)]
  rw [hz, one_pow] at hp
  have hbad : q ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination hp
  have := Nat.le_of_dvd (by decide : 0 < 2) hbad
  omega

/-- The non-pure block at three costs at least a factor of three.
For an even cofactor b ≤ 4, splitting 3^(e+1)-1 as a difference of
squares confines the q-part to one of the two small factors. -/
private theorem impure_three {q e a b : ℕ} (hq : q.Prime) (hq59 : 59 ≤ q)
    (he : 0 < e) (h : sigma 1 (3^e) = q^a*b) (hb : 2 ≤ b) :
    3*q^a ≤ 3^e := by
  have hs := block_scale (p := 3) (e := e) (f := 2) Nat.prime_three le_rfl
  rw [h] at hs
  by_cases h5 : 5 ≤ b
  · have := Nat.mul_le_mul_left (q^a) h5
    omega
  rw [sigma_one_apply_prime_pow Nat.prime_three] at h
  have hg := geom_sum_mul_add 2 (e+1)
  rw [show (2:ℕ)+1 = 3 from rfl, h] at hg
  have hbe : Even b := by
    have h3 : b ≠ 3 := by
      intro hh
      rw [hh, pow_succ] at hg
      omega
    rw [Nat.even_iff]
    omega
  have hev : Even (e+1) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    have hh : Odd (∑ i ∈ range (e+1), (3:ℕ)^i) := by
      rw [odd_sum_iff_odd_card_odd]
      simpa [(by decide : Odd (3:ℕ)).pow] using ho
    rw [h] at hh
    exact (Nat.not_odd_iff_even.mpr (hbe.mul_left _)) hh
  obtain ⟨m, hm⟩ := hev
  rw [hm, pow_add] at hg
  let z := 3^m
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by decide)
  have heq : z*z = (q^a*b)*2+1 := by rw [← hg]
  have hd : q^a ∣ (z-1)*(z+1) := by
    refine ⟨b*2, ?_⟩
    have := Nat.sub_add_cancel hz
    nlinarith
  have hle : q^a ≤ z+1 := by
    by_cases hq1 : q ∣ z-1
    · have hq2 : ¬ q ∣ z+1 := by
        intro hq2
        have hbad := Nat.dvd_sub hq2 hq1
        rw [show z+1-(z-1)=2 by omega] at hbad
        have := Nat.le_of_dvd (by decide : 0 < 2) hbad
        omega
      have hh := ((hq.coprime_iff_not_dvd.mpr hq2).pow_left a).dvd_of_dvd_mul_right hd
      have hz3 : 3 ≤ z := Nat.le_self_pow (by omega : m ≠ 0) 3
      exact (Nat.le_of_dvd (show 0 < z-1 by omega) hh).trans (by omega)
    · exact Nat.le_of_dvd (Nat.succ_pos _) (((hq.coprime_iff_not_dvd.mpr hq1).pow_left a).dvd_of_dvd_mul_left hd)
  have hz9 : z ≤ 9 := by
    have := Nat.mul_le_mul hle (show b ≤ 4 by omega)
    nlinarith
  have ha : a = 0 := by
    by_contra ha
    have := Nat.le_self_pow ha q
    omega
  rw [ha, pow_zero, Nat.mul_one]
  exact Nat.le_self_pow he.ne' _

private theorem product_at_most_two {t : Finset ℕ} {y x : ℕ → ℕ}
    (ht : t.card ≤ 2) (h : ∀ i ∈ t, 4*y i ≤ 5*x i) :
    16*(∏ i ∈ t, y i) ≤ 25*(∏ i ∈ t, x i) := by
  generalize he : t.card = c at ht
  interval_cases c
  · simp [card_eq_zero.mp he]
  · obtain ⟨p,hp⟩ := card_eq_one.mp he
    have := h p (hp.symm ▸ mem_singleton_self p)
    rw [hp, prod_singleton, prod_singleton]
    omega
  · obtain ⟨p,r,hnpr,heq⟩ := card_eq_two.mp he
    have hp : p ∈ t := heq.symm ▸ mem_insert_self _ _
    have hr : r ∈ t := heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [heq, prod_insert (by simp [hnpr]), prod_insert (by simp [hnpr]), prod_singleton,
      prod_singleton]
    convert Nat.mul_le_mul (h p hp) (h r hr) using 1 <;> ring

private theorem product_at_least_two {t : Finset ℕ} {v x : ℕ → ℕ}
    (ht : 2 ≤ t.card) (h : ∀ i ∈ t, 20*v i ≤ 11*x i) :
    400*(∏ i ∈ t, v i) ≤ 121*(∏ i ∈ t, x i) := by
  obtain ⟨p,hp,r,hr,hne⟩ := Finset.one_lt_card.mp ht
  have hr' := mem_erase.mpr ⟨Ne.symm hne,hr⟩
  have hrest : (∏ i ∈ (t.erase p).erase r, v i) ≤ ∏ i ∈ (t.erase p).erase r, x i := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have := h i (mem_of_mem_erase (mem_of_mem_erase hi))
    omega
  rw [← mul_prod_erase _ v hp, ← mul_prod_erase _ x hp,
    ← mul_prod_erase _ v hr', ← mul_prod_erase _ x hr']
  convert Nat.mul_le_mul (h p hp) (Nat.mul_le_mul (h r hr) hrest) using 1 <;> ring

/-- A joint bound of 147/100 for the pure bases above three suffices.
All remaining factors away from three cost at least 20/11 in the q-part.
At three we use either the stronger local estimate or the congruence
obstruction for the upper neighbour. -/
private theorem rich_product {q N k : ℕ} (hq : q.Prime) (hq59 : 59 ≤ q)
    (hk : 4 ≤ k) (hN : Odd N) (hne : N+1 = 2*q^k ∨ N = 2*q^k+1)
    (hd : q^k ∣ sigma 1 N) (hbig : 2*q^k < sigma 1 N)
    (hthree : ∀ a : ℕ, 3 ∈ N.primeFactors → sigma 1 (3^N.factorization 3) = q^a →
      a = 1 ∧ N = 2*q^k+1)
    (hprod : ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ N.primeFactors ∧ 5 ≤ p ∧
        ∃ a : ℕ, sigma 1 (p^N.factorization p)=q^a) →
      100*(∏ p ∈ T, sigma 1 (p^N.factorization p)) ≤
        147 * (∏ p ∈ T, p^N.factorization p)) : False := by
  classical
  have hn : 25 ≤ q^k := le_trans (by omega : 25 ≤ q) (Nat.le_self_pow (by omega) _)
  have hn0 : N ≠ 0 := by omega
  let S := N.primeFactors
  let x (p : ℕ) := p^N.factorization p
  let y (p : ℕ) := sigma 1 (x p)
  have h3 (p : ℕ) (hp : p ∈ S) : 3 ≤ p := by
    have := (prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
    omega
  have h5 (p : ℕ) (hp : p ∈ S) (h : p ≠ 3) : 5 ≤ p := by
    have := h3 p hp
    have := Nat.odd_iff.mp (hN.of_dvd_nat (dvd_of_mem_primeFactors hp))
    omega
  have hx : (∏ p ∈ S, x p) = N := (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hy : sigma 1 N = ∏ p ∈ S, y p := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0]
    exact prod_congr N.support_factorization (fun _ _ => rfl)
  have hc (p : ℕ) (hp : p ∈ S) : ∃ a b : ℕ, ¬ q ∣ b ∧ y p = q^a*b :=
    Nat.exists_eq_pow_mul_and_not_dvd
      (sigma_pos_iff.mpr (pow_pos (prime_of_mem_primeFactors hp).pos _)).ne' q hq.ne_one
  choose! a b hb heq using hc
  let v (p : ℕ) := q^(a p)
  have hc' : (q^k).Coprime (∏ p ∈ S, b p) := Nat.Coprime.pow_left k
    (Nat.Coprime.prod_right (fun p hp => hq.coprime_iff_not_dvd.mpr (hb p hp)))
  have hlo : q^k ≤ ∏ p ∈ S, v p := by
    apply Nat.le_of_dvd (prod_pos (fun p _ => pow_pos hq.pos _))
    apply hc'.dvd_of_dvd_mul_right
    rw [← prod_mul_distrib]
    convert hd using 1
    exact (prod_congr rfl (fun p hp => (heq p hp).symm)).trans hy.symm
  have hpos (p : ℕ) (hp : p ∈ S) : 1 ≤ b p :=
    Nat.pos_of_ne_zero (fun hz => hb p hp (by rw [hz]; exact dvd_zero _))
  have hsle (p : ℕ) (hp : p ∈ S) : v p ≤ y p := by
    rw [heq p hp]
    exact Nat.le_mul_of_pos_right _ (hpos p hp)
  let T := S.filter fun p => 5 ≤ p ∧ b p = 1
  let U := S \ T
  have hT : T ⊆ S := filter_subset _ _
  have hU : U ⊆ S := sdiff_subset
  have hsT : 100*(∏ p ∈ T, y p) ≤ 147*(∏ p ∈ T, x p) := by
    apply hprod
    intro p hp
    obtain ⟨hp',hp5,hb₁⟩ := mem_filter.mp hp
    exact ⟨hp',hp5,a p, by simpa only [hb₁,mul_one] using heq p hp'⟩
  have hvT : 100*(∏ p ∈ T, v p) ≤ 147*(∏ p ∈ T, x p) :=
    le_trans (Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => hsle p (hT hp)))) hsT
  have combine (f : ℕ → ℕ) {A B : ℕ}
      (hT' : 100*(∏ p ∈ T, f p) ≤ 147*(∏ p ∈ T, x p))
      (hU' : A*(∏ p ∈ U, f p) ≤ B*(∏ p ∈ U, x p)) :
      100*A*(∏ p ∈ S, f p) ≤ 147*B*N := by
    have h := Nat.mul_le_mul hU' hT'
    rw [mul_mul_mul_comm, mul_mul_mul_comm B, prod_sdiff hT, prod_sdiff hT, hx] at h
    simpa only [Nat.mul_comm 100, Nat.mul_comm 147] using h
  have hhigh (r : ℕ) (hr : r ∈ U) (hne' : r ≠ 3) : 4*y r ≤ 5*x r :=
    block_scale (prime_of_mem_primeFactors (hU hr)) (h5 r (hU hr) hne')
  have hlow (r : ℕ) (hr : r ∈ U) (hne' : r ≠ 3) : 20*v r ≤ 11*x r := by
    have hh : b r ≠ 1 :=
      fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hU hr,h5 r (hU hr) hne',h⟩)
    have hpos' := hpos r (hU hr)
    exact impure_cost hq (by omega) (prime_of_mem_primeFactors (hU hr)) (h3 r (hU hr))
      (heq r (hU hr)) (by omega)
  by_cases h3U : 3 ∈ U
  · have h3S := hU h3U
    let W := U.erase 3
    have hw (r : ℕ) (hr : r ∈ W) : 20*v r ≤ 11*x r :=
      hlow r (mem_erase.mp hr).2 (mem_erase.mp hr).1
    by_cases h3b : b 3 = 1
    · have h3y : sigma 1 (3^N.factorization 3) = q^(a 3) := by
        simpa only [h3b,mul_one] using heq 3 h3S
      obtain ⟨h3a,he⟩ := hthree (a 3) h3S h3y
      rw [h3a,pow_one] at h3y
      have hy3 : 2*y 3 ≤ 3*x 3 := block_scale Nat.prime_three le_rfl
      have hfew : W.card ≤ 2 := by
        by_contra! h
        obtain ⟨p,hp⟩ := card_pos.mp (show 0 < W.card by omega)
        have hW : 8000*(∏ p ∈ W, v p) ≤ 1331*(∏ p ∈ W, x p) :=
          product_three (show 3 ≤ W.card by omega) hp (by decide : 0 < 20)
            (by decide : 11 ≤ 20) (hw p hp) (fun r hr _ => hw r hr)
        have h3v : 2*v 3 ≤ 3*x 3 := by have := hsle 3 h3S; omega
        have hU' : 16000*(∏ p ∈ U, v p) ≤ 3993*(∏ p ∈ U, x p) := by
          rw [← mul_prod_erase _ v h3U, ← mul_prod_erase _ x h3U]
          unfold W at hW
          convert Nat.mul_le_mul h3v hW using 1 <;> ring
        have := combine v hvT hU'
        omega
      have hW : 16*(∏ p ∈ W, y p) ≤ 25*(∏ p ∈ W, x p) :=
        product_at_most_two hfew
          (fun r hr => hhigh r (mem_erase.mp hr).2 (mem_erase.mp hr).1)
      have hU' : 32*(∏ p ∈ U, y p) ≤ 75*(∏ p ∈ U, x p) := by
        rw [← mul_prod_erase _ y h3U, ← mul_prod_erase _ x h3U]
        unfold W at hW
        convert Nat.mul_le_mul hy3 hW using 1 <;> ring
      have hh := combine y hsT hU'
      rw [← hy] at hh
      exact no_four_with_three hq hq59 hk he hN hd (by omega) h3S h3y
    · have h3v : 3*v 3 ≤ x 3 := by
        have hh := hpos 3 h3S
        exact impure_three hq hq59
          (Nat.prime_three.factorization_pos_of_dvd hn0 (dvd_of_mem_primeFactors h3S))
          (heq 3 h3S) (by omega)
      have hW : (∏ p ∈ W, v p) ≤ ∏ p ∈ W, x p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro r hr
        have := hw r hr
        omega
      have hU' : 3*(∏ p ∈ U, v p) ≤ 1*(∏ p ∈ U, x p) := by
        rw [← mul_prod_erase _ v h3U, ← mul_prod_erase _ x h3U]
        unfold W at hW
        convert Nat.mul_le_mul h3v hW using 1 <;> ring
      have := combine v hvT hU'
      omega
  · have hone : U.card ≤ 1 := by
      by_contra! h
      have hh := product_at_least_two (t := U) (by omega)
        (fun r hr => hlow r hr (fun e => h3U (e ▸ hr)))
      have := combine v hvT hh
      omega
    have hU' : 4*(∏ p ∈ U, y p) ≤ 5*(∏ p ∈ U, x p) := by
      by_cases hc : U.card = 0
      · simp [card_eq_zero.mp hc]
      obtain ⟨p,hp⟩ := card_eq_one.mp (show U.card = 1 by omega)
      have hpm : p ∈ U := hp.symm ▸ mem_singleton_self p
      rw [hp, prod_singleton, prod_singleton]
      exact hhigh p hpm (fun e => h3U (e ▸ hpm))
    have hh := combine y hsT hU'
    rw [← hy] at hh
    obtain ⟨c,hc⟩ := hd
    have hcl : 3 ≤ c := by
      by_contra! h
      have := Nat.mul_le_mul_left (q^k) (show c ≤ 2 by omega)
      omega
    have hcu : c < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left (q^k) h
      omega
    apply no_three_sigma hq (by omega) (by omega) hne hN
    rw [hc, show c = 3 by omega, Nat.mul_comm]

private lemma exp_bound : Real.exp (380/1000) ≤ 147/100 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 380/32000)
    (by norm_num) (by norm_num)
  rw [show (380:ℝ)/1000 = (↑(32:ℕ):ℝ)*(380/32000) by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h 32).trans (by norm_num)

private lemma product147 (T : Finset ℕ) (E : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime)
    (hs : (∑ p ∈ T, 1 / ((p:ℝ)-1)) ≤ 380/1000) :
    100*(∏ p ∈ T, sigma 1 (p^E p)) ≤ 147 * (∏ p ∈ T, p^E p) := by
  have hh (p : ℕ) (h : p ∈ T) : (sigma 1 (p^E p) : ℝ) ≤
      Real.exp (1 / ((p:ℝ)-1)) * (p:ℝ)^E p := by
    have pr := hp p h
    have pp : (1:ℝ) < p := by exact_mod_cast pr.one_lt
    have pp' : (0:ℝ) < (p:ℝ)-1 := by linarith
    have he : ((p:ℝ)-1) * (sigma 1 (p^E p) : ℝ) ≤ p*(p:ℝ)^E p := by
      have hh := block_scale (e := E p) (f := p-1) pr (by have := pr.one_lt; omega)
      rw [Nat.sub_add_cancel pr.one_le] at hh
      have h' : (↑(p-1:ℕ) : ℝ) * (sigma 1 (p^E p) : ℝ) ≤ p*(p:ℝ)^E p := by
        exact_mod_cast hh
      rwa [Nat.cast_sub pr.one_le, Nat.cast_one] at h'
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
    rw [show (1:ℝ) / (p-1)+1 = p/(p-1) by field_simp; ring,
      div_mul_eq_mul_div, le_div_iff₀ pp', mul_comm]
    exact he
  have hf : (∏ p ∈ T, (sigma 1 (p^E p) : ℝ)) ≤ 147/100 * (∏ p ∈ T, (p:ℝ)^E p) := by
    apply le_trans (prod_le_prod (fun p _ => by positivity) hh)
    rw [prod_mul_distrib, ← Real.exp_sum]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hs).trans exp_bound) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (100 : ℝ)] at hf
  exact_mod_cast hf

/-- The contribution of a finite union of dyadic shells follows by telescoping
the cubic moments. No interchange of infinite sums is required. -/
private theorem tail_bound (T : Finset ℕ) (large : ∀ p ∈ T, 10^15 < p)
    (cnt : ∀ j : ℕ, ∀ S : Finset ℕ, S ⊆ T →
      (∀ p ∈ S, 10^15*2^j < p ∧ p ≤ 10^15*2^(j+1)) →
      (S.card:ℝ) ≤ 160000000*(36+7/10*(j:ℝ))^3) :
    (∑ p ∈ T, 1 / ((p:ℝ)-1)) ≤ 16/1000 := by
  let L (j : ℕ) := 10^15*2^j
  let u (j : ℕ) := (36:ℝ)+7/10*(j:ℝ)
  let F (t : ℝ) := 2*t^3 + 6*(7/10)*t^2 + 18*(7/10)^2*t + 26*(7/10)^3
  let B (j : ℕ) := 160000000 * F (u j) / (L j:ℝ)
  have Lcast (j : ℕ) : (L j : ℝ) = 10^15*2^j := by norm_num [L]
  have lp (j : ℕ) : 0 < (L j:ℝ) := by rw [Lcast]; positivity
  have step (j : ℕ) : B j = 160000000*(u j)^3 / (L j:ℝ) + B (j+1) := by
    have hu : u (j+1) = u j + 7/10 := by unfold u; push_cast; ring
    have hc : (L (j+1):ℝ) = (L j:ℝ)*2 := by rw [Lcast,Lcast,pow_succ (2:ℝ) j,mul_assoc]
    unfold B
    rw [hu,hc]
    unfold F
    have := lp j
    field_simp
    ring
  have aux (j : ℕ) : ∀ S ⊆ T, (∀ p ∈ S, p ≤ L j) →
      (∑ p ∈ S, 1 / ((p:ℝ)-1)) + B j ≤ 16/1000 := by
    induction j with
    | zero =>
      intro S sub hs
      have h : S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p h
        have h1 := large p (sub h)
        have h2 := hs p h
        norm_num [L] at h1 h2
        omega
      rw [h,sum_empty]
      norm_num [B,F,u,L]
    | succ j ih =>
      intro S sub hs
      let U := S.filter fun p => ¬ p ≤ L j
      have hc := cnt j U ((filter_subset _ _).trans sub)
        (fun p h => ⟨lt_of_not_ge (mem_filter.mp h).2,hs p (mem_filter.mp h).1⟩)
      have hU : (∑ p ∈ U, 1 / ((p:ℝ)-1)) ≤ 160000000*(u j)^3 / (L j:ℝ) := by
        calc
          _ ≤ ∑ _p ∈ U, (1:ℝ)/(L j:ℝ) := by
            refine sum_le_sum fun p h => one_div_le_one_div_of_le (lp j) ?_
            have hl : L j + 1 ≤ p := lt_of_not_ge (mem_filter.mp h).2
            rw [le_sub_iff_add_le]
            exact_mod_cast hl
          _ = (U.card:ℝ) / (L j:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one_div]
          _ ≤ _ := div_le_div_of_nonneg_right hc (lp j).le
      have hi := ih (S.filter fun p => p ≤ L j) ((filter_subset _ _).trans sub)
        (fun _ h => (mem_filter.mp h).2)
      rw [step] at hi
      rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ L j)]
      unfold U at hU
      linarith only [hU,hi]
  let m := ∑ p ∈ T, p
  have hm : m ≤ L m := (Nat.lt_two_pow_self (n := m)).le.trans
    (Nat.le_mul_of_pos_left _ (by norm_num))
  have hi := aux m T (Subset.refl _) (fun p h =>
    (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h).trans hm)
  have hb : 0 ≤ B m := by unfold B F u; positivity
  exact (le_add_of_nonneg_right hb).trans hi

private lemma odd_power_test {p a : ℕ} (hp : p.Prime) (x : ZMod p) (ha : Odd a)
    (h : x^a = 1) :
    x^((p-1) / 2^(p-1).factorization 2) = 1 ∧ IsSquare x := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : orderOf x ∣ a := orderOf_dvd_of_pow_eq_one h
  have hn : x ≠ 0 := by
    rintro rfl
    have hz : a ≠ 0 := by rw [Nat.odd_iff] at ha; omega
    simp [zero_pow hz] at h
  constructor
  · have hc : (orderOf x).Coprime (2^((p-1).factorization 2)) :=
      (Nat.coprime_two_right.mpr (ha.of_dvd_nat ho)).pow_right _
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (ordProj_dvd (p-1) 2)]
    exact ZMod.orderOf_dvd_card_sub_one hn
  · obtain ⟨d,rfl⟩ := ha
    refine ⟨x^(d+1),?_⟩
    rw [← pow_add, show d+1+(d+1)=2*d+1+1 by omega, pow_succ, h, one_mul]

private lemma sign_test {p a : ℕ} {x : ℤ} (hx : x = 1 ∨ x = -1)
    (h : (2:ZMod p)^a = (x:ZMod p)^a) :
    ((2:ZMod p)*(x:ZMod p))^a = 1 := by
  rw [mul_pow,h,← mul_pow]
  rcases hx with rfl|rfl <;> simp

/-- Nagell--Ljunggren at prime bases and odd prime lengths, with the
exceptional square written out. -/
def H1 : Prop :=
  ∀ p q e a : ℕ, p.Prime → q.Prime → 3 ≤ p → 7 ≤ q → 0 < e →
    (e+1).Prime → Odd (e+1) → 2 ≤ a →
    (∑ i ∈ range (e+1), p^i) = q^a →
    (p=3 ∧ e=4 ∧ q=11 ∧ a=2) ∨ (1000000 ≤ p ∧ Odd a ∧ 29 ≤ e+1)

/-- Two finite integer sums. The test exponent is the odd part of p-1.
Each weight is the upward rounding of 10^15/(p-1). -/
def H2 : Prop :=
  ∀ x : ℤ, (x=1 ∨ x= -1) →
    (∑ p ∈ Icc 1000000 3000000000 with p.Prime ∧
      ((2:ZMod p)*(x:ZMod p))^((p-1) / 2^(p-1).factorization 2) = 1,
      (10^15+(p-2))/(p-1)) ≤ 134000000000000

/-- Bennett, Martin, O'Bryant and Rechnitzer, Theorem 1.2 and Table 1 at
modulus 8, restricted to the three required classes and integer cutoffs.
https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf -/
def H3 : Prop := ∀ a : ℕ, (a = 1 ∨ a = 3 ∨ a = 7) → ∀ x : ℕ, 2261078657 ≤ x →
    |(∑ p ∈ Finset.Ioc 0 x, if p.Prime ∧ p%8 = a then Real.log p else 0) - (x : ℝ)/4| ≤
      0.0005840*x / Real.log x

/-- Matveev's lower bound over the rationals, restricted to four
positive integer bases and a common upper bound u for the modified heights.
See Bugeaud, Mignotte and Siksek, Theorem 9.4 (real field), p. 989,
https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21.
For four logarithms and degree one, 1.4·30^7·4^4.5 rounds up to 1.6·10^13. -/
def H4 : Prop :=
  ∀ (u B : ℝ) (x y z w i j k l : ℕ),
      1 ≤ u → 1 ≤ B → 0 < x → 0 < y → 0 < z → 0 < w →
      Real.log x ≤ u → Real.log y ≤ u → Real.log z ≤ u → Real.log w ≤ u →
      (i:ℝ) ≤ B → (j:ℝ) ≤ B → (k:ℝ) ≤ B → (l:ℝ) ≤ B →
      let lam := ((x:ℝ)^i * (y:ℝ)^j) / ((z:ℝ)^k * (w:ℝ)^l) - 1
      lam ≠ 0 → -(16000000000000:ℝ)*u^4*(1+Real.log B) < Real.log |lam|

section Estimates

private theorem sieve_of_finite (hs : H2) (x : ℤ) (hx : x=1 ∨ x= -1) (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 1000000 ≤ p ∧ p ≤ 3000000000 ∧
      ((2:ZMod p)*(x:ZMod p))^((p-1) / 2^(p-1).factorization 2) = 1) :
    (∑ p ∈ T, 1 / ((p:ℝ)-1)) ≤ 134/1000 := by
  let w (p : ℕ) := (10^15+(p-2))/(p-1)
  have he : (∑ p ∈ T, w p) ≤ 134000000000000 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)) (hs x hx)
    intro p hp
    obtain ⟨pr,lo,hi,pw⟩ := ht p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,pr,pw⟩
  have hw (p : ℕ) (h : p ∈ T) : 1 / ((p:ℝ)-1) ≤ (w p:ℝ) / 10^15 := by
    have pp := (ht p h).1.two_le
    have pr : (1:ℝ) < p := by exact_mod_cast (ht p h).1.one_lt
    rw [div_le_div_iff₀ (by linarith) (by norm_num),one_mul,
      ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ p)]
    have b := Nat.mod_lt (10^15+(p-2)) (show 0 < p-1 by omega)
    have hdiv := Nat.mod_add_div (10^15+(p-2)) (p-1)
    have hh : 10^15 ≤ w p * (p-1) := by unfold w; rw [Nat.mul_comm]; omega
    exact_mod_cast hh
  calc
    _ ≤ ∑ p ∈ T, (w p:ℝ) / 10^15 := sum_le_sum hw
    _ = (↑(∑ p ∈ T, w p) : ℝ) / 10^15 := by rw [Nat.cast_sum,sum_div]
    _ ≤ 134000000000000 / 10^15 :=
      div_le_div_of_nonneg_right (by exact_mod_cast he) (by norm_num)
    _ = _ := by norm_num

namespace Medium
open Real

private lemma f_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ (1 / (x * Real.log x)) :=
  div_nonneg zero_le_one (mul_nonneg (by linarith) (log_pos hx).le)

private lemma f_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (1 / (y * Real.log y)) ≤ (1 / (x * Real.log x)) := by
  have hx0 : 0 < x := by linarith
  apply one_div_le_one_div_of_le (mul_pos hx0 (log_pos hx))
  exact mul_le_mul hxy (log_le_log hx0 hxy) (log_pos hx).le (by linarith)

private lemma log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x := by
  rw [← log_div hy.ne' hx.ne']
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos hy hx))
  rw [inv_div, sub_div, div_self hy.ne']

private lemma f_step {x y : ℝ} (hx : 1 < x) (hy : y = x + 1) :
    (1 / (y * Real.log y)) ≤ Real.log (Real.log y) - Real.log (Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hy1 : 1 < y := by linarith
  refine le_trans ?_ (log_gap (log_pos hx) (log_pos hy1))
  have h := log_gap hx0 (show 0 < y by linarith)
  rw [show y - x = 1 by linarith] at h
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right h (log_pos hy1).le

/-- Abel summation with an affine majorant on all prefix sums. -/
private lemma abel {X Y : ℕ} (hX : 1 < X) (hXY : X ≤ Y) (w : ℕ → ℝ)
    {c d : ℝ} (hc : 0 ≤ c)
    (hpref : ∀ n : ℕ, X ≤ n → n ≤ Y →
      (∑ i ∈ Ioc X n, w i) ≤ c*((n : ℝ)-X) + d) :
    (∑ i ∈ Ioc X Y, w i * (1 / ((i : ℝ) * Real.log i)))
      ≤ c * (Real.log (Real.log Y) - Real.log (Real.log X)) +
        d * (1 / ((X : ℝ) * Real.log X)) := by
  have aux (n : ℕ) (hn : X ≤ n) (hnY : n ≤ Y) :
      (∑ i ∈ Ioc X n, w i * (1 / ((i : ℝ) * Real.log i))) +
         (c*((n : ℝ)-X) + d - ∑ i ∈ Ioc X n, w i) * (1 / ((n : ℝ) * Real.log n))
      ≤ c * (Real.log (Real.log n) - Real.log (Real.log X)) +
        d * (1 / ((X : ℝ) * Real.log X)) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hn1 : 1 < (n : ℝ) := by exact_mod_cast hX.trans_le hn
      have h := ih (by omega)
      have hmm := mul_le_mul_of_nonneg_left (f_anti hn1 (show (n : ℝ) ≤ n+1 by linarith))
        (sub_nonneg.mpr (hpref n hn (by omega)))
      have htel := mul_le_mul_of_nonneg_left (f_step hn1 rfl) hc
      rw [sum_Ioc_succ_top hn, sum_Ioc_succ_top hn, Nat.cast_succ]
      linarith only [h, hmm, htel]
  apply le_trans _ (aux Y hXY le_rfl)
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hpref Y hXY le_rfl))
    (f_nonneg (by exact_mod_cast hX.trans_le hXY)))

private lemma logX_eq : Real.log ((3000000000 : ℕ) : ℝ) = Real.log 3 + 9 * Real.log 10 := by
  rw [show ((3000000000 : ℕ) : ℝ) = 3 * 10^9 by norm_num,
    log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

private lemma logX : 20 ≤ Real.log ((3000000000 : ℕ) : ℝ) := by
  have h : Real.log ((3 : ℝ)^2) ≤ Real.log 10 := log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  rw [logX_eq]
  linarith [log_three_gt_d9]

private lemma log_ratio :
    Real.log (Real.log ((10^15 : ℕ) : ℝ)) -
      Real.log (Real.log ((3000000000 : ℕ) : ℝ)) ≤ 0.4597 := by
  have h : Real.log (10 / (3 : ℝ)^2) ≤ 10 / (3 : ℝ)^2 - 1 :=
    log_le_sub_one_of_pos (by norm_num)
  rw [log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num at h
  have hx : 0 < Real.log ((3000000000 : ℕ) : ℝ) := by linarith [logX]
  have hy : 0 < Real.log ((10^15 : ℕ) : ℝ) := log_pos (by norm_num)
  rw [← log_div hy.ne' hx.ne', log_le_iff_le_exp (div_pos hy hx)]
  refine le_trans (b := 1.583) ?_ ?_
  · rw [div_le_iff₀ hx, logX_eq, show ((10^15 : ℕ) : ℝ) = 10^15 by norm_num, Real.log_pow]
    norm_num
    linarith [log_three_gt_d9]
  · refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    simp_rw [sum_range_succ, Nat.factorial_succ]
    norm_num

private lemma theta_error (h : H3) (a : ℕ) (ha : a = 1 ∨ a = 3 ∨ a = 7)
    (n : ℕ) (hn : (3000000000 : ℕ) ≤ n) :
    |(∑ p ∈ Ioc 0 n, (if p.Prime ∧ p%8 = a then Real.log p else 0)) - (n : ℝ)/4| ≤ 0.00003*n := by
  have hn' : 2261078657 ≤ n := le_trans (by norm_num) hn
  have hlog : 20 ≤ Real.log (n : ℝ) :=
    logX.trans (log_le_log (by norm_num) (by exact_mod_cast hn))
  apply (h a ha n hn').trans
  rw [div_le_iff₀ (by linarith : 0 < Real.log (n : ℝ))]
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 0.00003*(n : ℝ) by positivity)
  linarith only [hh, Nat.cast_nonneg (α := ℝ) n]

private lemma theta_gap (h : H3) (a : ℕ) (ha : a = 1 ∨ a = 3 ∨ a = 7)
    (n : ℕ) (hn : (3000000000 : ℕ) ≤ n) :
    (∑ p ∈ Ioc 3000000000 n, (if p.Prime ∧ p%8 = a then Real.log p else 0))
      ≤ 0.25003*((n : ℝ)-(3000000000 : ℕ)) + 0.00006*(3000000000 : ℕ) := by
  have ht := sum_Ioc_consecutive
    (fun p : ℕ => (if p.Prime ∧ p%8 = a then Real.log p else 0)) (Nat.zero_le (3000000000 : ℕ)) hn
  linarith only [ht, (abs_le.mp (theta_error h a ha n hn)).2,
    (abs_le.mp (theta_error h a ha (3000000000 : ℕ) le_rfl)).1]

private lemma weighted (h : H3) (r : ℕ) (hr : r = 3 ∨ r = 7) :
    (∑ p ∈ Ioc 3000000000 (10^15 : ℕ),
      ((if p.Prime ∧ p%8 = 1 then Real.log p else 0) +
        (if p.Prime ∧ p%8 = r then Real.log p else 0)) *
      (1 / ((p : ℝ) * Real.log p))) ≤ 0.2299 := by
  let w := fun p : ℕ =>
    (if p.Prime ∧ p%8 = 1 then Real.log p else 0) +
        (if p.Prime ∧ p%8 = r then Real.log p else 0)
  have hpref (n : ℕ) (hn : (3000000000 : ℕ) ≤ n) (_ : n ≤ (10^15 : ℕ)) :
      (∑ p ∈ Ioc 3000000000 n, w p)
        ≤ 0.50006*((n : ℝ)-(3000000000 : ℕ)) + 0.00012*(3000000000 : ℕ) := by
    unfold w
    rw [sum_add_distrib]
    linarith only [theta_gap h 1 (.inl rfl) n hn, theta_gap h r (.inr hr) n hn]
  apply (abel (by norm_num) (by norm_num) w (by norm_num) hpref).trans
  have hX : 0 < ((3000000000 : ℕ) : ℝ) := by norm_num
  have hl : 0 < Real.log ((3000000000 : ℕ) : ℝ) := by linarith [logX]
  have he :
      0.00012*((3000000000 : ℕ) : ℝ) *
        (1 / (((3000000000 : ℕ) : ℝ) * Real.log (3000000000 : ℕ))) ≤ 0.000006 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (mul_pos hX hl)]
    calc
      _ = 0.000006 * (((3000000000 : ℕ) : ℝ) * 20) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logX hX.le) (by norm_num)
  linarith only [he, log_ratio]

private lemma logPrime_nonneg (a p : ℕ) : 0 ≤ (if p.Prime ∧ p%8 = a then Real.log p else 0) := by
  split
  · rename_i h
    exact (log_pos (by exact_mod_cast h.1.one_lt : (1 : ℝ) < p)).le
  · exact le_rfl

/-- The medium-prime estimate, conditional only on the indicated BMOR bounds. -/
private theorem middle_of_BMOR : H3 → ∀ r : ℕ, (r = 3 ∨ r = 7) → ∀ T : Finset ℕ,
    (∀ p ∈ T, p.Prime ∧ 3000000000 < p ∧ p ≤ 10^15 ∧ (p%8 = 1 ∨ p%8 = r)) →
    (∑ p ∈ T, 1 / ((p : ℝ)-1)) ≤ 230/1000 := by
  intro h r hr T hT
  let W := fun (p : ℕ) =>
    ((if p.Prime ∧ p%8 = 1 then Real.log p else 0) +
        (if p.Prime ∧ p%8 = r then Real.log p else 0)) *
      (1 / ((p : ℝ) * Real.log p))
  have hsub : T ⊆ Ioc 3000000000 (10^15 : ℕ) :=
    fun p hp => mem_Ioc.mpr ⟨(hT p hp).2.1, (hT p hp).2.2.1⟩
  have hnon (p : ℕ) (hp : p ∈ Ioc 3000000000 (10^15 : ℕ)) : 0 ≤ W p := by
    have hp1 : 1 < p := lt_trans (by norm_num) (mem_Ioc.mp hp).1
    exact mul_nonneg (add_nonneg (logPrime_nonneg 1 p) (logPrime_nonneg r p))
      (f_nonneg (by exact_mod_cast hp1))
  have hfac (p : ℕ) (hp : p ∈ T) : 1 / ((p : ℝ)-1) ≤ 1.0001 * W p := by
    obtain ⟨hp', hx, _, hr'⟩ := hT p hp
    have hx' : (3000000000 : ℝ) < p := by exact_mod_cast hx
    have hp1 : (1 : ℝ) < p := by linarith
    have hp0 : (0 : ℝ) < p := by linarith
    have hl := log_pos hp1
    have hlog : Real.log (p : ℝ) ≤
        (if p.Prime ∧ p%8 = 1 then Real.log p else 0) +
        (if p.Prime ∧ p%8 = r then Real.log p else 0) := by
      rcases hr' with ha | ha
      · rw [show (if p.Prime ∧ p%8 = 1 then Real.log p else 0) = Real.log p from if_pos ⟨hp', ha⟩]
        exact le_add_of_nonneg_right (logPrime_nonneg r p)
      · rw [show (if p.Prime ∧ p%8 = r then Real.log p else 0) = Real.log p from if_pos ⟨hp', ha⟩]
        exact le_add_of_nonneg_left (logPrime_nonneg 1 p)
    calc
      _ ≤ 1.0001 * (1 / (p : ℝ)) := by
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) hp0]
        linarith
      _ = 1.0001 * (Real.log p * (1 / ((p : ℝ) * Real.log p))) := by field_simp
      _ ≤ 1.0001 * W p := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlog (f_nonneg hp1)) (by norm_num)
  calc
    _ ≤ ∑ p ∈ T, 1.0001 * W p := sum_le_sum hfac
    _ = 1.0001 * ∑ p ∈ T, W p := (mul_sum T W _).symm
    _ ≤ 1.0001 * ∑ p ∈ Ioc 3000000000 (10^15 : ℕ), W p := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnon p hp) (by norm_num)
    _ ≤ 1.0001 * 0.2299 := mul_le_mul_of_nonneg_left (weighted h r hr) (by norm_num)
    _ ≤ 230 / 1000 := by norm_num

end Medium

/-- Distinct prime bases ensure nonvanishing by the divisor r. -/
private lemma repunit_nonzero {p r l m a b : ℕ} (hr : r.Prime) (hp : 1 < p)
    (hpr : p < r) (hm : 0 < m) (ha : 0 < a) :
    ((p:ℝ)^(l*b) * (↑(r-1:ℕ):ℝ)^a) /
      ((r:ℝ)^(m*a) * (↑(p-1:ℕ):ℝ)^b) - 1 ≠ 0 := by
  have hp0 : 0 < p-1 := by omega
  have hr0 := hr.pos
  intro h
  have he := (div_eq_one_iff_eq (by positivity)).mp (sub_eq_zero.mp h)
  have he' : p^(l*b)*(r-1)^a = r^(m*a)*(p-1)^b := by exact_mod_cast he
  have hd : r ∣ p^(l*b)*(r-1)^a := by
    rw [he']
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.mul_pos hm ha).ne') _
  rcases hr.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (show 0 < p by omega) (hr.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (show 0 < r-1 by omega) (hr.dvd_of_dvd_pow h)
    omega

/-- Cancel the common base q before invoking the linear-form estimate. -/
private lemma repunit_cancel {p r l m q a b : ℕ} (hp : 1 < p) (hr : 1 < r)
    (hq : 0 < q) (h₁ : p^l = (p-1)*q^a+1) (h₂ : r^m = (r-1)*q^b+1) :
    ((p:ℝ)^(l*b) * (↑(r-1:ℕ):ℝ)^a) /
      ((r:ℝ)^(m*a) * (↑(p-1:ℕ):ℝ)^b) =
    (1+1/((↑(p-1:ℕ):ℝ)*(q:ℝ)^a))^b /
      (1+1/((↑(r-1:ℕ):ℝ)*(q:ℝ)^b))^a := by
  have h₁' : (p:ℝ)^l = (↑(p-1:ℕ):ℝ)*(q:ℝ)^a+1 := by exact_mod_cast h₁
  have h₂' : (r:ℝ)^m = (↑(r-1:ℕ):ℝ)*(q:ℝ)^b+1 := by exact_mod_cast h₂
  have hp0 : 0 < p-1 := by omega
  have hr0 : 0 < r-1 := by omega
  have hp' : 1+1/((↑(p-1:ℕ):ℝ)*(q:ℝ)^a) =
      (p:ℝ)^l/((↑(p-1:ℕ):ℝ)*(q:ℝ)^a) := by
    rw [h₁']
    field_simp
  have hr' : 1+1/((↑(r-1:ℕ):ℝ)*(q:ℝ)^b) =
      (r:ℝ)^m/((↑(r-1:ℕ):ℝ)*(q:ℝ)^b) := by
    rw [h₂']
    field_simp
  rw [hp',hr',div_pow,div_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm b a]
  field_simp

private lemma fractional_power {X Q q : ℝ} {a : ℕ} (hq : 0 < q) (hQ : 2*q ≤ Q)
    (hX : Q ≤ X) (ha : (a:ℝ) ≤ q) :
    1 ≤ (1+1/X)^a ∧ (1+1/X)^a ≤ 1+2*q/Q := by
  have hQ0 : 0 < Q := by linarith
  have hX0 : 0 < X := by linarith
  constructor
  · exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hu : (a:ℝ) * (1/X) ≤ q/Q := by
    rw [mul_one_div]
    exact div_le_div₀ hq.le ha hQ0 hX
  calc
    _ ≤ Real.exp (1/X)^a := by
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/X)]) _
    _ ≤ Real.exp (q/Q) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hu
    _ ≤ 1/(1-q/Q) := Real.exp_bound_div_one_sub_of_interval (by positivity)
      ((div_lt_iff₀ hQ0).mpr (by linarith))
    _ ≤ 1+2*q/Q := by
      have hh : q/Q ≤ 1/2 := (div_le_iff₀ hQ0).mpr (by linarith)
      rw [div_le_iff₀ (by linarith : 0 < 1-q/Q), mul_div_assoc]
      have hq' : 0 < q/Q := by positivity
      nlinarith

private lemma fractional_ratio {x y z : ℝ} (hz : 0 ≤ z)
    (hx : 1 ≤ x ∧ x ≤ 1+z) (hy : 1 ≤ y ∧ y ≤ 1+z) :
    |x/y-1| ≤ z := by
  rw [abs_le]
  have hy0 : 0 < y := by linarith [hy.1]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hy0]
    nlinarith [hx.1,hy.1,hy.2]
  · rw [sub_le_iff_le_add, div_le_iff₀ hy0]
    nlinarith [hx.2,hy.1]

/-- An elementary upper bound, using a lower bound d for both exponents. -/
private lemma repunit_upper {p r l m q a b d : ℕ} (hr : r.Prime) (hp : 1 < p)
    (hpr : p < r) (hm : 0 < m) (hq : 2 ≤ q) (hd : 2 ≤ d) (hda : d ≤ a)
    (hdb : d ≤ b) (ha : a ≤ q) (hb : b ≤ q)
    (h₁ : p^l = (p-1)*q^a+1) (h₂ : r^m = (r-1)*q^b+1) :
    let lam := ((p:ℝ)^(l*b) * (↑(r-1:ℕ):ℝ)^a) /
      ((r:ℝ)^(m*a) * (↑(p-1:ℕ):ℝ)^b) - 1
    lam ≠ 0 ∧ Real.log |lam| ≤ (2-d)*Real.log q := by
  dsimp only
  have hn := repunit_nonzero (l := l) (a := a) (b := b) hr hp hpr hm (by omega)
  refine ⟨hn, ?_⟩
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hq2 : 2*(q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
  have hQ : 2*(q:ℝ) ≤ (q:ℝ)^d :=
    hq2.trans (pow_le_pow_right₀ (by linarith : 1 ≤ (q:ℝ)) hd)
  have he (z e : ℕ) (hz : 1 < z) (he : d ≤ e) :
      (q:ℝ)^d ≤ (↑(z-1:ℕ):ℝ)*(q:ℝ)^e := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < q) he
    have hu := Nat.le_mul_of_pos_left (q^e) (by omega : 0 < z-1)
    exact_mod_cast hh.trans hu
  have hu := fractional_ratio (by positivity : 0 ≤ 2*(q:ℝ)/(q:ℝ)^d)
    (fractional_power hq0 hQ (he p a hp hda) (by exact_mod_cast hb : (b:ℝ) ≤ q))
    (fractional_power hq0 hQ (he r b hr.one_lt hdb) (by exact_mod_cast ha : (a:ℝ) ≤ q))
  rw [← repunit_cancel hp hr.one_lt (by omega) h₁ h₂] at hu
  have hu' := hu.trans (div_le_div_of_nonneg_right hq2 (by positivity))
  apply (Real.log_le_log (abs_pos.mpr hn) hu').trans
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  exact le_of_eq (by ring)

/-- Four logarithms compare two repunits with a common prime on the right. -/
private lemma repunit_matveev
    (hMat : H4)
    {p r l m q a b d : ℕ} {u B : ℝ} (hr : r.Prime) (hp : 1 < p)
    (hpr : p < r) (hl : 0 < l) (hm : 0 < m) (hq : 2 ≤ q) (hd : 2 ≤ d) (hda : d ≤ a)
    (hdb : d ≤ b) (ha : a ≤ q) (hb : b ≤ q)
    (h₁ : p^l = (p-1)*q^a+1) (h₂ : r^m = (r-1)*q^b+1)
    (hu : 1 ≤ u) (hr' : Real.log r ≤ u)
    (hlb : (l:ℝ)*b ≤ B) (hma : (m:ℝ)*a ≤ B) :
    ((d:ℝ)-2)*Real.log q < 16000000000000*u^4*(1+Real.log B) := by
  have hh (t : ℕ) (ht : 0 < t) (h : t ≤ r) : Real.log t ≤ u :=
    (Real.log_le_log (by positivity) (by exact_mod_cast h)).trans hr'
  have haB : (a:ℝ) ≤ B := le_trans
    (by exact_mod_cast Nat.le_mul_of_pos_left a hm : (a:ℝ) ≤ m*(a:ℝ)) hma
  have hbB : (b:ℝ) ≤ B := le_trans
    (by exact_mod_cast Nat.le_mul_of_pos_left b hl : (b:ℝ) ≤ l*(b:ℝ)) hlb
  have hB : 1 ≤ B := (show (1:ℝ) ≤ a by exact_mod_cast (show 1 ≤ a by omega)).trans haB
  obtain ⟨hne,hle⟩ := repunit_upper hr hp hpr hm hq hd hda hdb ha hb h₁ h₂
  have h := hMat u B p (r-1) r (p-1) (l*b) a (m*a) b hu hB (by omega)
    (by omega) hr.pos (by omega) (hh _ (by omega) hpr.le) (hh _ (by omega) (by omega))
    hr' (hh _ (by omega) (by omega)) (by push_cast; exact hlb) haB
    (by push_cast; exact hma) hbB hne
  linarith only [lt_of_lt_of_le h hle]

private lemma repunit_log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ Real.log y + x/y - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith

/-- At the comparison point for log q the logarithmic factor in the
Matveev estimate is less than 4u. Above that point use a tangent line. -/
private lemma repunit_tangent {u L M : ℝ} (hu : 36 ≤ u)
    (hL : 5000000000*u^3 < L) (hM : M = 48000000000000*u^4) :
    16000000000000*u^4*(1+Real.log (M^2*L)) ≤ 12800*u^2*L := by
  let D := 5000000000*u^3
  have hu0 : 0 < u := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hL0 : 0 < L := hD.trans hL
  have hM0 : 0 < M := by rw [hM]; positivity
  have hlogu := repunit_log_tangent hu0 (by norm_num : (0:ℝ) < 2^5)
  rw [Real.log_pow] at hlogu
  norm_num at hlogu
  have hlog : Real.log (M^2*D) ≤ 4*u-1 := by
    have hbound : M^2*D ≤ 2^125*u^11 := by
      rw [hM]
      unfold D
      calc
        _ = ((48000000000000:ℝ)^2*5000000000)*u^11 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by norm_num : (48000000000000:ℝ)^2*5000000000 ≤ 2^125)
          (show 0 ≤ u^11 by positivity)
    apply (Real.log_le_log (by positivity) hbound).trans
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hratio : 1+Real.log (M^2*L) ≤ 4*u*(L/D) := by
    rw [Real.log_mul (by positivity) hL0.ne']
    rw [Real.log_mul (by positivity) hD.ne'] at hlog
    have hh := repunit_log_tangent hL0 hD
    have hr : 1 ≤ L/D := (one_le_div hD).mpr hL.le
    nlinarith
  apply (mul_le_mul_of_nonneg_left hratio (show 0 ≤ 16000000000000*u^4 by positivity)).trans
  unfold D
  field_simp
  nlinarith

private lemma repunit_log_window {p j : ℕ} (hlo : 10^15*2^j < p)
    (hhi : p ≤ 10^15*2^(j+1)) :
    (9:ℝ)/10*(36+7/10*(j:ℝ)) ≤ Real.log p ∧ Real.log p ≤ 36+7/10*(j:ℝ) := by
  have hp0 : 0 < p := lt_trans (by positivity) hlo
  have hl : (2:ℝ)^(49+j) ≤ p := by
    have hh : (2:ℕ)^(49+j) ≤ p := by
      rw [pow_add]
      exact (Nat.mul_le_mul_right _ (by norm_num : (2:ℕ)^49 ≤ 10^15)).trans hlo.le
    exact_mod_cast hh
  have hh : (p:ℝ) ≤ 2^(50+(j+1)) := by
    have hh : p ≤ (2:ℕ)^(50+(j+1)) := by
      rw [pow_add]
      exact hhi.trans (Nat.mul_le_mul_right _ (by norm_num : (10:ℕ)^15 ≤ 2^50))
    exact_mod_cast hh
  constructor
  · apply le_trans _ (Real.log_le_log (by positivity) hl)
    rw [Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) j]
  · apply (Real.log_le_log (by positivity) hh).trans
    rw [Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) j]

private lemma repunit_rearrange {p l q a : ℕ} (hp : 1 < p)
    (hs : (∑ i ∈ range l, p^i) = q^a) : p^l = (p-1)*q^a+1 := by
  have h := geom_sum_mul_add (p-1) l
  rw [Nat.sub_add_cancel hp.le,hs,Nat.mul_comm] at h
  exact h.symm

private lemma repunit_log_bounds {p l q a : ℕ}
    (hp : 1 < p) (hq : 2 ≤ q) (hl : 2 ≤ l)
    (hpl : 2 ≤ Real.log p) (hs : (∑ i ∈ range l, p^i) = q^a) :
    (l:ℝ) ≤ a*Real.log q ∧ (a:ℝ)*Real.log q ≤ l*Real.log p := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hlo : p^(l-1) ≤ q^a := by
    rw [← hs]
    exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))
  have hhi : q^a ≤ p^l := by
    rw [repunit_rearrange hp hs]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < p-1)).trans (Nat.le_succ _)
  have hlo' := Real.log_le_log (by positivity : (0:ℝ) < (p:ℝ)^(l-1))
    (by exact_mod_cast hlo : (p:ℝ)^(l-1) ≤ (q:ℝ)^a)
  have hhi' := Real.log_le_log (by positivity : (0:ℝ) < (q:ℝ)^a)
    (by exact_mod_cast hhi : (q:ℝ)^a ≤ (p:ℝ)^l)
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at hlo'
  rw [Real.log_pow, Real.log_pow] at hhi'
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  exact ⟨by nlinarith, hhi'⟩

private lemma repunit_exponent_bound {u : ℝ} {a l p q : ℕ} (hL : u ≤ Real.log q)
    (hu : 1 ≤ u) (hp : Real.log p ≤ u) (hl : l ≤ q)
    (hh : (a:ℝ)*Real.log q ≤ l*Real.log p) : a ≤ q := by
  have ha : (a:ℝ)*Real.log q ≤ q*Real.log q :=
    hh.trans ((mul_le_mul_of_nonneg_left (hp.trans hL) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (l:ℝ) ≤ q) (by linarith)))
  have hh' : (a:ℝ) ≤ q := le_of_mul_le_mul_right ha (by linarith : 0 < Real.log q)
  exact_mod_cast hh'

/-- Two bases in the same interval with both exponents above A must
fall on opposite sides of M. Hence at most two such bases exist. -/
private lemma repunit_split_pair
    (hMat : H4)
    {p r l m q a b : ℕ} {u : ℝ} (hr : r.Prime) (hp : 1 < p)
    (hpr : p < r) (hl : 2 ≤ l) (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hlq : l ≤ q) (hmq : m ≤ q)
    (h₁ : (∑ i ∈ range l, p^i) = q^a) (h₂ : (∑ i ∈ range m, r^i) = q^b)
    (hu : 36 ≤ u) (hL : 5000000000*u^3 < Real.log q)
    (hlp : 2 ≤ Real.log p) (hr' : Real.log r ≤ u)
    (ha : 16000*u^2 < a) (hb : 16000*u^2 < b) :
    ¬ ((a:ℝ) ≤ 48000000000000*u^4 ↔ (b:ℝ) ≤ 48000000000000*u^4) := by
  have hu0 : 0 < u := by linarith
  have hL0 : u ≤ Real.log q := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ u^2 by nlinarith) hu0.le
    nlinarith
  have hlpr := Real.log_le_log (by exact_mod_cast (show 0 < p by omega) : (0:ℝ) < p)
    (by exact_mod_cast hpr.le : (p:ℝ) ≤ r)
  have hl' := repunit_log_bounds hp hq hl hlp h₁
  have hm' := repunit_log_bounds hr.one_lt hq hm (hlp.trans hlpr) h₂
  have haq : a ≤ q := repunit_exponent_bound hL0 (by linarith) (hlpr.trans hr') hlq hl'.2
  have hbq : b ≤ q := repunit_exponent_bound hL0 (by linarith) hr' hmq hm'.2
  let d := min a b
  have hd : 16000*u^2 < (d:ℝ) := by
    unfold d
    rw [Nat.cast_min]
    exact lt_min ha hb
  have hd2 : 2 ≤ d := by
    have h : (2:ℝ) ≤ d := by nlinarith
    exact_mod_cast h
  have estimate (B : ℝ) (hlb : (l:ℝ)*b ≤ B) (hma : (m:ℝ)*a ≤ B) :=
    repunit_matveev hMat hr hp hpr (by omega : 0 < l) (by omega : 0 < m) hq hd2
      (min_le_left _ _) (min_le_right _ _) haq hbq (repunit_rearrange hp h₁)
      (repunit_rearrange hr.one_lt h₂) (by linarith : 1 ≤ u) hr' hlb hma
  let M := 48000000000000*u^4
  have hM : 0 < M := by unfold M; positivity
  intro hside
  by_cases h : (a:ℝ) ≤ M
  · have hbM : (b:ℝ) ≤ M := hside.mp h
    have hB (z t s : ℕ) (hz : (z:ℝ) ≤ t*Real.log q)
        (ht : (t:ℝ) ≤ M) (hs : (s:ℝ) ≤ M) : (z:ℝ)*s ≤ M^2*Real.log q := by
      calc
        _ ≤ (M*Real.log q)*M :=
          mul_le_mul (hz.trans (mul_le_mul_of_nonneg_right ht (by linarith)))
            hs (Nat.cast_nonneg _) (mul_nonneg hM.le (by linarith))
        _ = _ := by ring
    have he := estimate (M^2*Real.log q) (hB l a b hl'.1 h hbM) (hB m b a hm'.1 hbM h)
    have hlt := lt_of_lt_of_le he (repunit_tangent hu hL rfl)
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
      (show 12800*u^2 ≤ (d:ℝ)-2 by nlinarith) (show 0 ≤ Real.log q by linarith))) hlt
  · have hdM : M < (d:ℝ) := by
      unfold d
      rw [Nat.cast_min]
      exact lt_min (lt_of_not_ge h) (lt_of_not_ge (fun hh => h (hside.mpr hh)))
    have he := estimate ((q:ℝ)^2)
      (by rw [sq]; exact_mod_cast Nat.mul_le_mul hlq hbq)
      (by rw [sq]; exact_mod_cast Nat.mul_le_mul hmq haq)
    rw [Real.log_pow] at he
    push_cast at he
    have hlarge : 4 ≤ u^4 := by
      exact le_trans (by norm_num : (4:ℝ) ≤ 36^4) (pow_le_pow_left₀ (by norm_num) hu _)
    unfold M at hdM
    have hlog : 2 ≤ Real.log q := by linarith
    have hv := mul_le_mul_of_nonneg_right
      (show 48000000000000*u^4-2 ≤ (d:ℝ)-2 by linarith) (show 0 ≤ Real.log q by linarith)
    nlinarith only [he,hv,hlarge,hlog,mul_nonneg (sub_nonneg.mpr hlarge) (sub_nonneg.mpr hlog)]

private lemma divides_signed {p a : ℕ} {x : ℤ} (hx : x = 1 ∨ x = -1) (ha : Odd a)
    (h : (2 : ZMod p)^a = (x : ZMod p)^a) :
    p ∣ (if x = 1 then 2^a-1 else 2^a+1 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rcases hx with rfl | rfl
  · rw [if_pos rfl, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, h, Int.cast_one, one_pow, sub_self]
  · rw [if_neg (by decide), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h,
      Int.cast_neg, Int.cast_one, ha.neg_one_pow, neg_add_cancel]

private lemma bounded_signed {p a : ℕ} {x : ℤ} (hx : x = 1 ∨ x = -1) (ha : Odd a)
    (h : (2 : ZMod p)^a = (x : ZMod p)^a) : p ≤ 2^a+1 := by
  have ha0 : a ≠ 0 := by have := Nat.odd_iff.mp ha; omega
  have hp := Nat.le_self_pow ha0 2
  have hd := divides_signed hx ha h
  split_ifs at hd
  · exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
  · exact Nat.le_of_dvd (by omega) hd

/-- Every prime with a small exponent divides a single product. Taking its
logarithm counts each prime once, even when it has several exponents. -/
private theorem few_small {u : ℝ} (hu : 36 ≤ u) {x : ℤ} (hx : x = 1 ∨ x = -1)
    (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ (9:ℝ)/10*u ≤ Real.log p ∧
      ∃ a : ℕ, 3 ≤ a ∧ Odd a ∧ (2:ZMod p)^a = (x:ZMod p)^a ∧ (a:ℝ) ≤ 16000*u^2) :
    (T.card : ℝ) ≤ 150000000*u^3 := by
  let m := ⌊(16000:ℝ)*u^2⌋₊
  let F (i : ℕ) := if x = 1 then 2^(i+1)-1 else 2^(i+1)+1
  let D := ∑ i ∈ range m, (i+2)
  have size (i : ℕ) : 0 < F i ∧ F i ≤ 2^(i+2) := by
    have := Nat.le_self_pow (Nat.succ_ne_zero i) 2
    rw [pow_succ 2 (i+1)]
    dsimp only [F]
    split_ifs <;> omega
  have hd : (∏ p ∈ T, p) ∣ ∏ i ∈ range m, F i := by
    refine prod_primes_dvd _ (fun p hp => (hT p hp).1.prime) ?_
    intro p hp
    obtain ⟨a,ha,ho,he,hu'⟩ := (hT p hp).2.2
    have ham : a ≤ m := Nat.le_floor hu'
    have hpa : p ∣ F (a-1) := by
      unfold F
      rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
      exact divides_signed hx ho he
    exact hpa.trans (dvd_prod_of_mem F (mem_range.mpr (by omega : a-1 < m)))
  have ht : (∏ p ∈ T, p) ≤ 2^D := by
    have hp := prod_pos (s := range m) (f := F) (fun i _ => (size i).1)
    refine (Nat.le_of_dvd hp hd).trans ?_
    unfold D
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => (size i).2)
  have pos (p : ℕ) (hp : p ∈ T) : (0:ℝ) < p := by exact_mod_cast (hT p hp).1.pos
  have hlog : (T.card : ℝ)*(9/10*u) ≤ D := by
    calc
      _ = ∑ _p ∈ T, (9:ℝ)/10*u := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, Real.log p := sum_le_sum (fun p hp => (hT p hp).2.1)
      _ = Real.log (∏ p ∈ T, (p:ℝ)) := (Real.log_prod (fun p hp => (pos p hp).ne')).symm
      _ ≤ Real.log ((2:ℝ)^D) := Real.log_le_log (prod_pos pos) (by
        rw [← Nat.cast_prod (fun p : ℕ => p) T]
        exact_mod_cast ht)
      _ ≤ D := by
        rw [Real.log_pow]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _)
          (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have hsum (n : ℕ) : (∑ i ∈ range n, (i+2))*2 = n*(n+3) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; nlinarith
  have hd' : (D : ℝ)*2 = (m:ℝ)*(m+3) := by exact_mod_cast hsum m
  have hm : (m:ℝ) ≤ 16000*u^2 := Nat.floor_le (by positivity)
  have hm' : (m:ℝ)+3 ≤ 16001*u^2 := by nlinarith only [hm,hu]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < u by linarith)
  linarith only [hlog, hd', mul_le_mul hm hm' (by positivity) (by positivity), sq_nonneg (u^2)]

/-- Distinct lengths all divide q-1. Three applications of this fact,
with successively better lower bounds for the lengths, suffice. -/
private theorem few_lengths {u : ℝ} (hu : 36 ≤ u) {q : ℕ} (hq : q.Prime)
    (hq59 : 59 ≤ q) (hl : Real.log q ≤ 5000000000*u^3) (T : Finset ℕ) (L : ℕ → ℕ)
    (hinj : Set.InjOn L ↑T)
    (hT : ∀ p ∈ T, (L p).Prime ∧ 29 ≤ L p ∧ L p ∣ q-1 ∧ Real.log q ≤ L p) :
    (T.card : ℝ) ≤ 160000000*u^3 := by
  have h0 := hq.one_lt
  have sub : T.image L ⊆ (q-1).primeFactors := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact mem_primeFactors.mpr ⟨(hT p hp).1,(hT p hp).2.2.1,by omega⟩
  have hd : (∏ p ∈ T, L p) ∣ q-1 := by
    rw [← prod_image (f := fun i : ℕ => i) hinj]
    exact (prod_dvd_prod_of_subset _ _ _ sub).trans (prod_primeFactors_dvd (q-1))
  have he : (∏ p ∈ T, (L p:ℝ)) ≤ q := by
    exact_mod_cast (Nat.le_of_dvd (by omega : 0 < q-1) hd).trans (Nat.sub_le _ _)
  have hp (p : ℕ) (h : p ∈ T) : 0 < (L p:ℝ) := by
    exact_mod_cast (hT p h).1.pos
  have bound (n : ℕ) (hb : ∀ p ∈ T, (2:ℝ)^n ≤ L p) :
      (T.card:ℝ) * ((n:ℝ) * Real.log 2) ≤ Real.log q := by
    calc
      _ = ∑ _p ∈ T, Real.log ((2:ℝ)^n) := by rw [Real.log_pow,sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, Real.log (L p) :=
        sum_le_sum fun p h => Real.log_le_log (by positivity) (hb p h)
      _ = Real.log (∏ p ∈ T, (L p:ℝ)) := (Real.log_prod fun p h => (hp p h).ne').symm
      _ ≤ _ := Real.log_le_log (prod_pos hp) he
  by_contra! h
  have size : (7000000000000:ℝ) ≤ T.card := by
    have hu3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 36) hu 3
    linarith only [hu3,h]
  have low : (T.card:ℝ)*(69/100) ≤ T.card * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (by positivity)
  have h1 := bound 1 (by
    intro p hp
    rw [pow_one]
    exact_mod_cast (hT p hp).1.two_le)
  have h2 := bound 16 (by
    intro p hp
    exact le_trans (by push_cast at h1; linarith only [h1,size,low]) (hT p hp).2.2.2)
  have h3 := bound 46 (by
    intro p hp
    exact le_trans (by push_cast at h2; linarith only [h2,size,low]) (hT p hp).2.2.2)
  have hu0 : 0 ≤ u^3 := pow_nonneg (by linarith) _
  push_cast at h3
  linarith only [h3,hl,low,h,hu0]

private lemma repunit_lower_length {p q l a : ℕ} {x : ℤ} (hx : x = 1 ∨ x = -1)
    (hp : 1 < p) (hq : 2 ≤ q) (hl : 2 ≤ l)
    (hpl : 2 ≤ Real.log p) (ha : 3 ≤ a) (ho : Odd a)
    (hx' : (2:ZMod p)^a = (x:ZMod p)^a) (hs : (∑ i ∈ range l, p^i) = q^a) :
    Real.log q ≤ l := by
  have hpa : Real.log p ≤ a := by
    have hh : p ≤ 2^(a+1) := by
      have := bounded_signed hx ho hx'
      have := Nat.one_le_pow a 2 (by decide)
      rw [pow_succ]
      omega
    have h := Real.log_le_log (by exact_mod_cast (show 0 < p by omega) : (0:ℝ) < p)
      (by exact_mod_cast hh : (p:ℝ) ≤ 2^(a+1))
    rw [Real.log_pow] at h
    push_cast at h
    have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [Real.log_two_lt_d9]
  have hq' := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega) : (1:ℝ) ≤ q)
  have hlo := mul_le_mul_of_nonneg_right hpa hq'
  have hhi := (repunit_log_bounds hp hq hl hpl hs).2
  exact le_of_mul_le_mul_right (by rw [mul_comm (Real.log q)]; exact hlo.trans hhi)
    (by linarith : 0 < Real.log p)

/-- A finite family of distinct repunit lengths in a dyadic window.
The only external mathematical input in this bound is the indicated
four-logarithm case of the real Matveev inequality. -/
private lemma tail_of_matveev : H4 →
    ∀ q : ℕ, q.Prime → 59 ≤ q → ∀ x : ℤ, (x=1 ∨ x= -1) →
    ∀ (j : ℕ) (T : Finset ℕ) (L : ℕ → ℕ), Set.InjOn L ↑T →
    (∀ p ∈ T, p.Prime ∧ 10^15*2^j < p ∧ p ≤ 10^15*2^(j+1) ∧
      (L p).Prime ∧ 29 ≤ L p ∧ L p ∣ q-1 ∧ ∃ a : ℕ, 3 ≤ a ∧ Odd a ∧
        (2:ZMod p)^a = (x:ZMod p)^a ∧ (∑ i ∈ range (L p), p^i) = q^a) →
    (T.card:ℝ) ≤ 160000000*(36+7/10*(j:ℝ))^3 := by
  intro hMat q hq hq59 x hx j T L hinj hT
  classical
  let u := 36+7/10*(j:ℝ)
  have hu : 36 ≤ u := le_add_of_nonneg_right (by positivity)
  have hlog (p : ℕ) (hp : p ∈ T) : (9:ℝ)/10*u ≤ Real.log p ∧ Real.log p ≤ u :=
    repunit_log_window (hT p hp).2.1 (hT p hp).2.2.1
  have hlogp (p : ℕ) (hp : p ∈ T) : 2 ≤ Real.log p := by
    linarith [(hlog p hp).1]
  have hLq (p : ℕ) (hp : p ∈ T) : L p ≤ q :=
    (Nat.le_of_dvd (by omega : 0 < q-1) (hT p hp).2.2.2.2.2.1).trans (Nat.sub_le _ _)
  have hcard (p : ℕ) (hp : p ∈ T) := (hT p hp).2.2.2.2.2.2
  choose! a ha ho hx' hsum using hcard
  by_cases hL : Real.log q ≤ 5000000000*u^3
  · apply few_lengths hu hq hq59 hL T L hinj
    intro p hp
    obtain ⟨pp,_,_,lp,hl,hd,_⟩ := hT p hp
    exact ⟨lp,hl,hd,repunit_lower_length hx pp.one_lt hq.two_le lp.two_le
      (hlogp p hp) (ha p hp) (ho p hp) (hx' p hp) (hsum p hp)⟩
  let S := T.filter fun p => (a p:ℝ) ≤ 16000*u^2
  let W := T \ S
  have hs : (S.card:ℝ) ≤ 150000000*u^3 := by
    apply few_small hu hx S
    intro p hp
    obtain ⟨hpt,hpa⟩ := mem_filter.mp hp
    exact ⟨(hT p hpt).1,(hlog p hpt).1,a p,ha p hpt,ho p hpt,hx' p hpt,hpa⟩
  let side (p : ℕ) := (a p:ℝ) ≤ 48000000000000*u^4
  have hn (p : ℕ) (hp : p ∈ W) : 16000*u^2 < a p := by
    obtain ⟨hpt,hps⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge (fun hh => hps (mem_filter.mpr ⟨hpt,hh⟩))
  have hpair (p r : ℕ) (hp : p ∈ W) (hr : r ∈ W) (hpr : p < r) :
      ¬ (side p ↔ side r) := by
    have hpt := (mem_sdiff.mp hp).1
    have hrt := (mem_sdiff.mp hr).1
    exact repunit_split_pair hMat (hT r hrt).1 (hT p hpt).1.one_lt hpr
      (hT p hpt).2.2.2.1.two_le (hT r hrt).2.2.2.1.two_le hq.two_le
      (hLq p hpt) (hLq r hrt) (hsum p hpt) (hsum r hrt) hu (lt_of_not_ge hL)
      (hlogp p hpt) (hlog r hrt).2 (hn p hp) (hn r hr)
  have hsame (p r : ℕ) (hp : p ∈ W) (hr : r ∈ W) (he : side p ↔ side r) : p = r := by
    by_contra hpr
    rcases lt_or_gt_of_ne hpr with h | h
    · exact hpair p r hp hr h he
    · exact hpair r p hr hp h he.symm
  have hs₁ : (W.filter side).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p hp r hr
    exact hsame p r (mem_filter.mp hp).1 (mem_filter.mp hr).1
      (iff_of_true (mem_filter.mp hp).2 (mem_filter.mp hr).2)
  have hs₂ : (W.filter fun p => ¬ side p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p hp r hr
    exact hsame p r (mem_filter.mp hp).1 (mem_filter.mp hr).1
      (iff_of_false (mem_filter.mp hp).2 (mem_filter.mp hr).2)
  have hw : W.card ≤ 2 := by
    have hh := card_filter_add_card_filter_not (s := W) side
    omega
  have hsub : S ⊆ T := filter_subset _ _
  have htotal : T.card ≤ S.card+2 := by
    have hh : W.card + S.card = T.card := card_sdiff_add_card_eq_card hsub
    omega
  have htotal' : (T.card:ℝ) ≤ S.card+2 := by exact_mod_cast htotal
  have hu3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 36) hu 3
  change (T.card:ℝ) ≤ 160000000*u^3
  linarith only [hs,htotal',hu3]

private lemma combined_bound (sieve : H2) (middle : H3) (tail : H4)
    {q : ℕ} (hq : q.Prime) (hq59 : 59 ≤ q) {x : ℤ} (hx : x=1 ∨ x= -1)
    (T : Finset ℕ) (L : ℕ → ℕ)
    (blocks : ∀ p ∈ T, p.Prime ∧ 1000000 ≤ p ∧ (L p).Prime ∧ 29 ≤ L p ∧ L p ∣ q-1 ∧
        ∃ a : ℕ, 3 ≤ a ∧ Odd a ∧ (2:ZMod p)^a = (x:ZMod p)^a ∧
          (∑ i ∈ range (L p), p^i) = q^a)
    (gap : ∀ p ∈ T, ∀ r ∈ T, p < r → L p = L r → p^2 ≤ r) :
    (∑ p ∈ T, 1 / ((p:ℝ)-1)) ≤ 380/1000 := by
  let V := T.filter fun p => ¬ p ≤ 3000000000
  let W := V.filter fun p => ¬ p ≤ 10^15
  have sm := sieve_of_finite sieve x hx (T.filter fun p => p ≤ 3000000000) (by
    intro p h
    obtain ⟨ht,hp⟩ := mem_filter.mp h
    obtain ⟨pr,ge,_,_,_,a,_,oa,ha,_⟩ := blocks p ht
    exact ⟨pr,ge,hp,(odd_power_test pr _ oa (sign_test hx ha)).1⟩)
  let r : ℕ := if x=1 then 7 else 3
  have hr : r=3 ∨ r=7 := by unfold r; split <;> simp
  have md := Medium.middle_of_BMOR middle r hr (V.filter fun p => p ≤ 10^15) (by
    intro p h
    obtain ⟨hv,hy⟩ := mem_filter.mp h
    obtain ⟨ht,hx'⟩ := mem_filter.mp hv
    obtain ⟨pr,ge,_,_,_,a,_,oa,ha,_⟩ := blocks p ht
    refine ⟨pr,lt_of_not_ge hx',hy,?_⟩
    have sq := (odd_power_test pr _ oa (sign_test hx ha)).2
    have : Fact p.Prime := ⟨pr⟩
    unfold r
    rcases hx with rfl|rfl
    · simp at sq ⊢
      exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp sq
    · norm_num at sq ⊢
      exact (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp sq)
  have tg : (∑ p ∈ W, 1 / ((p:ℝ)-1)) ≤ 16/1000 := by
    apply tail_bound W (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
    intro j S sub hl
    have st : S ⊆ T := sub.trans ((filter_subset _ _).trans (filter_subset _ _))
    apply tail_of_matveev tail q hq hq59 x hx j S L
    · have hlt : ∀ p ∈ S, ∀ r ∈ S, p < r → L p = L r → False := by
        intro p hp r hr lt eq
        have hg := gap p (st hp) r (st hr) lt eq
        have hp' := (hl p hp).1
        have hr' := (hl r hr).2
        rw [pow_succ (2:ℕ) j, ← mul_assoc] at hr'
        have h2 := (blocks p (st hp)).2.1
        nlinarith
      intro p hp r hr eq
      exact le_antisymm (le_of_not_gt (fun h => hlt r hr p hp h eq.symm))
        (le_of_not_gt (fun h => hlt p hp r hr h eq))
    · intro p h
      obtain ⟨pr,_,rest⟩ := blocks p (st h)
      exact ⟨pr,(hl p h).1,(hl p h).2,rest⟩
  rw [← sum_filter_add_sum_filter_not T (fun p => p ≤ 3000000000)]
  change _ + (∑ p ∈ V, 1 / ((p:ℝ)-1)) ≤ _
  rw [← sum_filter_add_sum_filter_not V (fun p => p ≤ 10^15)]
  unfold W at tg
  linarith only [sm,md,tg]

end Estimates

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_461219_R2.H1 := by
  intro nl sieve middle tail q k hq hk hd
  rw [split_neighbors (Nat.one_le_pow _ _ hq.pos)] at hd
  by_cases eq : q = 2
  · subst q
    exact binary_case hk hd
  by_contra hpr
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  obtain ⟨_,hk4,_⟩ := obstruction hq hq3 hk hd hpr
  have hm := many_prime_factors hq hq3 hk hd hpr (by
    intro p r e a pp pr hp hr he pl ol ha hs
    rcases nl p r e a pp pr (by omega) hr he pl ol (by omega) hs with ⟨h,_⟩|⟨h,_⟩
    · omega
    · exact h)
  have hq59 : 59 ≤ q := by
    have sub : (q-1).primeFactors ⊆ range q := by
      intro p h
      obtain ⟨_,d,ne⟩ := mem_primeFactors.mp h
      exact mem_range.mpr (by have := Nat.le_of_dvd (by omega : 0 < q-1) d; omega)
    have h := card_le_card sub
    rw [card_range] at h
    omega
  obtain ⟨_,N,hN,hne,_,hs,hb⟩ := at_one_neighbor hq hq3 hk hd hpr
  apply rich_product hq hq59 hk4 hN hne hs hb
  · intro a h ha
    obtain ⟨pr,dvd,ne⟩ := mem_primeFactors.mp h
    have he := pr.factorization_pos_of_dvd ne dvd
    obtain ⟨pl,ol,_⟩ := repunit_length hq hq3 pr (by omega) he ha
    have h1 : a = 1 := by
      rw [sigma_one_apply_prime_pow pr] at ha
      have := repunit_gt pr.one_lt pl.one_lt
      by_cases h : 2 ≤ a
      · rcases nl 3 q _ a pr hq (by decide) (by omega) he pl ol h ha with h|h <;> omega
      by_contra! hne
      rw [show a = 0 by omega,pow_zero] at ha
      omega
    refine ⟨h1,hne.resolve_left ?_⟩
    intro hlt
    have hz := (ZMod.natCast_eq_zero_iff N 3).mpr dvd
    have h2 : (2:ZMod 3)^a = (↑(1:ℤ):ZMod 3)^a :=
      repunit_sign (k := k) pr he ha (by
        simpa [hz] using congrArg (fun t : ℕ => (t:ZMod 3)) hlt.symm)
    rw [h1] at h2
    exact (by decide : ¬ (2:ZMod 3)^1 = (↑(1:ℤ):ZMod 3)^1) h2
  intro T hT
  let L (p : ℕ) := N.factorization p + 1
  obtain ⟨x,hx,hxp⟩ : ∃ x : ℤ, (x=1 ∨ x= -1) ∧
      ∀ p ∈ T, 2*(q:ZMod p)^k = x := by
    have hz (p : ℕ) (h : p ∈ T) := (ZMod.natCast_eq_zero_iff N p).mpr
      (dvd_of_mem_primeFactors (hT p h).1)
    rcases hne with h|h
    · refine ⟨1,.inl rfl,fun p hp => ?_⟩
      simpa [hz p hp] using congrArg (fun t : ℕ => (t:ZMod p)) h.symm
    · refine ⟨-1,.inr rfl,fun p hp => ?_⟩
      simp only [Int.cast_neg,Int.cast_one]
      exact eq_neg_of_add_eq_zero_left (by simpa [h] using hz p hp)
  apply product147 T (fun p => N.factorization p)
    (fun p h => prime_of_mem_primeFactors (hT p h).1)
  apply combined_bound sieve middle tail hq hq59 hx T L
  · intro p h
    obtain ⟨hm,hp5,a,ha⟩ := hT p h
    obtain ⟨pr,dvd,ne⟩ := mem_primeFactors.mp hm
    have ep := pr.factorization_pos_of_dvd ne dvd
    obtain ⟨ha3,_,_,prime,odd,d,_⟩ :=
      repunit_block hq hq3 (Nat.ordProj_dvd N p) hne pr hp5 ep ha
    have hsum : (∑ i ∈ range (L p), p^i) = q^a := by
      unfold L
      rwa [← sigma_one_apply_prime_pow pr]
    have big := (nl p q _ a pr hq (by omega) (by omega) ep prime odd (by omega) hsum).resolve_left
      (fun heq => by have := heq.1; omega)
    exact ⟨pr,big.1,prime,big.2.2,d,a,ha3,big.2.1,repunit_sign pr ep ha (hxp p h),hsum⟩
  · intro p hp r hr lt eq
    obtain ⟨hp',hp5,a,ha⟩ := hT p hp
    obtain ⟨hr',_,b,hb⟩ := hT r hr
    obtain ⟨pr,dvd,ne⟩ := mem_primeFactors.mp hp'
    have ep := pr.factorization_pos_of_dvd ne dvd
    unfold L at eq
    rw [← Nat.succ.inj eq] at hb
    exact repunit_gap hq (by omega) pr hp5 (prime_of_mem_primeFactors hr') lt ep ha hb

end OMA.R_mo_461219_R2_H1_R2
