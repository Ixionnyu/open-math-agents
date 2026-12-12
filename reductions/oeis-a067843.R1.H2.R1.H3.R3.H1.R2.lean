import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R3
import Mathlib

/-!
# Weighted bounds for the even-exponent case of A067843

Source https://oeis.org/A067843. We use primeFactors_mod24 from the parent
by @MBimrose. The common-divisor observation is due to @joce (board notes
977445 and 978181). See @NikolaACTesla's related reduction
https://github.com/lefttosolve2/open-math-agents/pull/274891 for a different
finite sieve and the dyadic argument credited there to @para1lel.

Put N = 2 q^b − 3. Every hypothetical solution has φ(N)/N < 1/2.
For an odd prime p dividing N use the weight w(p) = min(6, v₂(p−1)).
The sum of these weights is at most v₂(φ(N)). With r = (T−1)/T the local
factor (p−1)/p is at least r^w(p) for p ≥ T. For smaller primes the price
of using this bound is a factor min(1, (p−1)/(p r^w(p))). The product
of those factors over a superset of the small prime divisors gives a
lower bound. Cross multiplication leaves finite integer certificates
verified here by the kernel. The sieve includes every allowed prime
regardless of the size of q and b.

At low valuations this forces the primes 5, 19, 29, 43, 53, 67 to divide N.
Every prime dividing both N and φ(N) divides q+3, which restricts the
exponent b modulo p−1. Combining the restrictions excludes several whole
progressions of primes from the sieve. This forces 2^262 to divide q+1.
The theorem restrictions also gives stronger bounds in three subcases.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R3_H1_R2
open Finset Nat
open OMA.R_oeis_a067843_R1_H2_R1_H3_R3


private lemma totient_contains {N : ℕ} :
    (∏ p ∈ N.primeFactors, (p-1)) ∣ N.totient := by
  obtain ⟨m, hm⟩ := Nat.prod_primeFactors_dvd N
  refine ⟨m, Nat.eq_of_mul_eq_mul_right
    (prod_pos (s := N.primeFactors) (f := fun p : ℕ => p) (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)) ?_⟩
  rw [Nat.totient_mul_prod_primeFactors]
  calc
    N * (∏ p ∈ N.primeFactors, (p-1)) =
        ((∏ p ∈ N.primeFactors, p) * m) * (∏ p ∈ N.primeFactors, (p-1)) :=
      congrArg (· * (∏ p ∈ N.primeFactors, (p-1))) hm
    _ = _ := by ring

/-- A finite certificate controls a product over an unbounded set of primes.
Each prime consumes at least w(p) units of the 2-adic valuation of the totient. -/
private lemma sieve {N : ℕ} (hN : 0 < N)
    (h24 : ∀ p ∈ N.primeFactors, p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ))
    (low : 2*N.totient < N) (T D : ℕ) (P : ℕ → Prop) [DecidablePred P] (hT : 1 < T)
    (hp : ∀ p ∈ N.primeFactors, P p)
    (cert :
      let w := fun p : ℕ =>
        if p%64 = 1 then 6 else if p%32 = 1 then 5 else if p%16 = 1 then 4
        else if p%8 = 1 then 3 else if p%4 = 1 then 2 else 1
      let S := (range T).filter fun p =>
        (p%24 = 1 ∨ p%24 = 5 ∨ p%24 = 19 ∨ p%24 = 23) ∧
        ((p ≤ 140 ∧ p.Prime) ∨ Nat.gcd p (Nat.factorial 140) = 1) ∧ 1 < p ∧ P p
      let u := fun p : ℕ => (p-1)*T^(w p)
      let v := fun p : ℕ => p*(T-1)^(w p)
      T^(D-1) * (∏ p ∈ S, v p) < 2*(T-1)^(D-1) * (∏ p ∈ S, min (u p) (v p))) :
    2^D ∣ N.totient := by
  let w := fun p : ℕ =>
    if p%64 = 1 then 6 else if p%32 = 1 then 5 else if p%16 = 1 then 4
    else if p%8 = 1 then 3 else if p%4 = 1 then 2 else 1
  let S := (range T).filter fun p =>
    (p%24 = 1 ∨ p%24 = 5 ∨ p%24 = 19 ∨ p%24 = 23) ∧
    ((p ≤ 140 ∧ p.Prime) ∨ Nat.gcd p (Nat.factorial 140) = 1) ∧ 1 < p ∧ P p
  let u := fun p : ℕ => (p-1)*T^(w p)
  let v := fun p : ℕ => p*(T-1)^(w p)
  have valid (p : ℕ) (h : p ∈ N.primeFactors) : 1 ≤ w p ∧ 2^(w p) ∣ p-1 := by
    have hh := h24 p h
    simp only [mem_insert, mem_singleton] at hh
    dsimp only [w]
    split_ifs <;> norm_num <;> omega
  have hd : 2^(∑ p ∈ N.primeFactors, w p) ∣ N.totient := by
    rw [← prod_pow_eq_pow_sum]
    exact (prod_dvd_prod_of_dvd _ _ (fun p h => (valid p h).2)).trans totient_contains
  apply dvd_trans _ hd
  apply pow_dvd_pow
  by_contra! h
  have hw : (∑ p ∈ N.primeFactors, w p) ≤ D-1 := by omega
  let r := ((T-1 : ℕ) : ℚ) / T
  have tp : 0 < (T : ℚ) := by positivity
  have tm : 0 < ((T-1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < T-1 by omega)
  have rp : 0 < r := div_pos tm tp
  have ru : r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le T 1) tp.le
  let g (p : ℕ) := (min (u p) (v p) : ℕ) / (v p : ℚ)
  have gp (p : ℕ) : 0 ≤ g p := by unfold g; positivity
  have vp (p : ℕ) (h : p ∈ S) : 0 < (v p : ℚ) := by
    have : 1 < p := (mem_filter.mp h).2.2.2.1
    unfold v
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_pos (by exact_mod_cast (show 0 < p by omega)) (pow_pos tm _)
  have cert' : (1:ℚ) < 2*r^(D-1) * (∏ p ∈ S, g p) := by
    have hv : 0 < ∏ p ∈ S, (v p : ℚ) := prod_pos vp
    dsimp only [g, r]
    rw [prod_div_distrib, div_pow, ← mul_div_assoc (2:ℚ), _root_.div_mul_div_comm,
      lt_div_iff₀ (mul_pos (pow_pos tp _) hv), one_mul]
    exact_mod_cast (show T^(D-1) * (∏ p ∈ S, v p) < 2*(T-1)^(D-1) * (∏ p ∈ S, min (u p) (v p)) from cert)
  have sub : N.primeFactors.filter (· < T) ⊆ S := by
    intro p h
    obtain ⟨h,lt⟩ := mem_filter.mp h
    have pr := Nat.prime_of_mem_primeFactors h
    refine mem_filter.mpr ⟨mem_range.mpr lt, ?_, ?_, pr.one_lt, hp p h⟩
    · simpa only [mem_insert,mem_singleton] using h24 p h
    · exact (le_or_gt p 140).imp (fun h => ⟨h,pr⟩) (fun h => (pr.coprime_factorial_of_lt h).gcd_eq_one)
  have small : (∏ p ∈ S, g p) ≤ ∏ p ∈ N.primeFactors, if p < T then g p else 1 := by
    rw [← prod_filter]
    refine prod_le_prod_of_subset_of_le_one sub (fun p _ => gp p) (fun p _ _ => ?_)
    exact div_le_one_of_le₀ (by exact_mod_cast min_le_right (u p) (v p)) (by positivity)
  have point (p : ℕ) (h : p ∈ N.primeFactors) :
      r^(w p) * (if p < T then g p else 1) ≤ 1 - (p : ℚ)⁻¹ := by
    have pr := Nat.prime_of_mem_primeFactors h
    have pp : (0:ℚ) < p := by exact_mod_cast pr.pos
    split_ifs with hpt
    · have hgu : g p ≤ ((u p : ℕ) : ℚ) / v p :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_left (u p) (v p)) (by positivity)
      refine (mul_le_mul_of_nonneg_left hgu (pow_nonneg rp.le _)).trans_eq ?_
      dsimp only [u, v, r]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub pr.one_le, Nat.cast_one]
      rw [div_pow]
      field_simp
    · rw [mul_one]
      have hpow := pow_le_pow_of_le_one rp.le ru (valid p h).1
      rw [pow_one] at hpow
      refine hpow.trans ?_
      unfold r
      rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
      field_simp
      linarith only [show (T : ℚ) ≤ p by exact_mod_cast le_of_not_gt hpt]
  have claim : (1:ℚ) < 2 * ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) := by
    refine cert'.trans_le ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (mul_le_mul (pow_le_pow_of_le_one rp.le ru hw) small
      (prod_nonneg (fun p _ => gp p)) (by positivity)).trans ?_
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod _ point
    intro p _
    split_ifs <;> exact mul_nonneg (pow_nonneg rp.le _) (by first | exact gp p | norm_num)
  have hN' : (0:ℚ) < N := by exact_mod_cast hN
  have hf : (2:ℚ)*N.totient < N := by exact_mod_cast low
  rw [Nat.totient_eq_mul_prod_factors] at hf
  linarith only [hf, mul_lt_mul_of_pos_left claim hN']

/-- For even b the relation q φ(N) + 2q + q^b = q^(b+1) lifts every
power of two dividing φ(N) to the same power dividing q+1. -/
private lemma lift_two {q b f : ℕ} (hq : q % 4 = 3) (hb : Even b)
    (eq : f*q+2*q+q^b = q^b*q) (K : ℕ) (h : 2^K ∣ f) : 2^K ∣ q+1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    have prev := ih ((pow_dvd_pow 2 (Nat.le_succ k)).trans h)
    have hq2 : 1 ≡ q^2 [MOD 2^(k+1)] := by
      have h1 : 2 ∣ q-1 := by omega
      have h2 := Nat.mul_dvd_mul prev h1
      rw [show (q+1)*(q-1) = q^2-1 by
        rw [Nat.mul_sub, Nat.mul_one, add_mul, one_mul, sq]; omega] at h2
      rw [pow_succ]
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 q (by omega))).mpr h2
    have hqb : 1 ≡ q^b [MOD 2^(k+1)] := by
      obtain ⟨j,rfl⟩ := hb
      rw [← two_mul, pow_mul]
      simpa only [one_pow] using hq2.pow j
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' q
    calc
      q+(q+1) = 0*q+2*q+1 := by omega
      _ ≡ f*q+2*q+q^b [MOD 2^(k+1)] := ((h.zero_modEq_nat.mul_right q).add_right _).add hqb
      _ = q^b*q := eq
      _ ≡ q+0 [MOD 2^(k+1)] := by simpa using hqb.symm.mul_right q

private lemma common {p q b N : ℕ} (hN : N+3 = 2*q^b)
    (eq : N.totient*q+2*q+q^b = q^b*q) (h : p ∣ N) (hf : p ∣ N.totient) :
    p ∣ q+3 := by
  have he : q+3 + (2*N.totient*q+N) = N*q := by
    nlinarith only [eq,hN,congrArg (fun y => y*q) hN]
  apply (Nat.dvd_add_iff_left (dvd_add (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right hf 2) q) h)).mpr
  rw [he]
  exact dvd_mul_of_dvd_left h q

private lemma allowed_exponent {p q b N : ℕ} (hN : N+3 = 2*q^b)
    (eq : N.totient*q+2*q+q^b = q^b*q) (h : p ∣ N) (hf : p ∣ N.totient)
    (hp : 3 < p) (hpow : (p-3)^(p-1) ≡ 1 [MOD p]) :
    2*(p-3)^(b%(p-1)) % p = 3 := by
  have hq : q ≡ p-3 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 3
    rw [Nat.sub_add_cancel hp.le]
    exact (common hN eq h hf).modEq_zero_nat.trans (dvd_refl _).zero_modEq_nat
  have hq' : q^b ≡ (p-3)^(b%(p-1)) [MOD p] := by
    apply (hq.pow b).trans
    calc
      (p-3)^b = (p-3)^(b%(p-1)) * ((p-3)^(p-1))^(b/(p-1)) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ (p-3)^(b%(p-1)) [MOD p] := by
        simpa only [one_pow, mul_one] using (hpow.pow (b/(p-1))).mul_left ((p-3)^(b%(p-1)))
  have ht : 2*(p-3)^(b%(p-1)) ≡ 3 [MOD p] := by
    refine (hq'.symm.mul_left 2).trans ?_
    rw [← hN]
    simpa only [zero_add] using h.modEq_zero_nat.add_right 3
  exact Eq.trans ht (Nat.mod_eq_of_lt hp)

private lemma forbid {p N : ℕ} (h : ¬ p ∣ N.totient)
    (r : ℕ) (hr : r ∈ N.primeFactors) : ¬ p ∣ r-1 := by
  intro hd
  have ht := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hr)] at ht
  exact h (hd.trans ht)

private lemma omit_factor {p N : ℕ} (h : ¬ p ∣ N)
    (r : ℕ) (hr : r ∈ N.primeFactors) : r ≠ p := by
  rintro rfl
  exact h (Nat.dvd_of_mem_primeFactors hr)

-- Removing one small prime from the candidate set is particularly costly.
set_option maxHeartbeats 2400000 in
private lemma exceptional {N : ℕ} (hN : 0 < N)
    (h24 : ∀ p ∈ N.primeFactors, p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ))
    (low : 2*N.totient < N) :
    (¬5 ∣ N → 2^3162 ∣ N.totient) ∧ (¬19 ∣ N → 2^461 ∣ N.totient) ∧
    (¬5 ∣ N.totient → 2^637 ∣ N.totient) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact sieve hN h24 low 18000 3162 (fun p => p ≠ 5) (by decide)
      (omit_factor h) (by decide +kernel)
  · exact sieve hN h24 low 6000 461 (fun p => p ≠ 19) (by decide)
      (omit_factor h) (by decide +kernel)
  · exact sieve hN h24 low 10000 637 (fun p => ¬5 ∣ p-1) (by decide)
      (forbid h) (by decide +kernel)

-- If 5, 19, 29, 43, 53 and 67 divide N then the relations imposed by these
-- six primes on the totient are not independent.
set_option maxHeartbeats 2500000 in
private lemma universal {N q b : ℕ} (hN : N+3 = 2*q^b)
    (eq : N.totient*q+2*q+q^b = q^b*q) (hb : Even b)
    (hn : 0 < N) (h24 : ∀ p ∈ N.primeFactors, p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ))
    (low : 2*N.totient < N) : 2^262 ∣ N.totient := by
  obtain ⟨a5,a19,f5⟩ := exceptional hn h24 low
  by_contra hs
  have p5 : 5 ∣ N := by
    by_contra h
    exact hs ((pow_dvd_pow 2 (by decide : 262 ≤ 3162)).trans (a5 h))
  have p19 : 19 ∣ N := by
    by_contra h
    exact hs ((pow_dvd_pow 2 (by decide : 262 ≤ 461)).trans (a19 h))
  have q5 : 5 ∣ N.totient := by
    by_contra h
    exact hs ((pow_dvd_pow 2 (by decide : 262 ≤ 637)).trans (f5 h))
  have p29 : 29 ∣ N := by
    by_contra h
    exact hs (sieve hn h24 low 4000 262 (fun r => r ≠ 29) (by decide)
      (omit_factor h) (by decide +kernel))
  have p43 : 43 ∣ N := by
    by_contra h
    exact hs (sieve hn h24 low 4000 262 (fun r => r ≠ 43) (by decide)
      (omit_factor h) (by decide +kernel))
  have p53 : 53 ∣ N := by
    by_contra h
    exact hs (sieve hn h24 low 4000 262 (fun r => r ≠ 53) (by decide)
      (omit_factor h) (by decide +kernel))
  have p67 : 67 ∣ N := by
    by_contra h
    exact hs (sieve hn h24 low 4000 262 (fun r => r ≠ 67) (by decide)
      (omit_factor h) (by decide +kernel))
  have b5 := allowed_exponent hN eq p5 q5 (by decide) (by decide)
  have rem : b%4 = 2 := by
    have chk : ∀ i : Fin 4, 2 * (5-3)^i.val % 5 = 3 → i.val = 2 := by decide
    exact chk ⟨b%4,Nat.mod_lt _ (by decide)⟩ b5
  have q29 : ¬ 29 ∣ N.totient := by
    intro h
    have u := allowed_exponent hN eq p29 h (by decide) (by decide)
    have chk : ∀ i : Fin 28, 2 * (29-3)^i.val % 29 = 3 → i.val % 4 = 0 := by decide +kernel
    have hmod : (b%28)%4 = 0 := chk ⟨b%28,Nat.mod_lt _ (by decide)⟩ u
    clear * - hmod rem
    omega
  have q53 : ¬ 53 ∣ N.totient := by
    intro h
    have u := allowed_exponent hN eq p53 h (by decide) (by decide)
    have chk : ∀ i : Fin 52, 2 * (53-3)^i.val % 53 = 3 → i.val % 4 = 0 := by decide +kernel
    have hmod : (b%52)%4 = 0 := chk ⟨b%52,Nat.mod_lt _ (by decide)⟩ u
    clear * - hmod rem
    omega
  have q67 : ¬ 67 ∣ N.totient := by
    intro h
    have u := allowed_exponent hN eq p67 h (by decide) (by decide)
    have chk : ∀ i : Fin 66, 2 * (67-3)^i.val % 67 ≠ 3 := by decide +kernel
    exact chk ⟨b%66,Nat.mod_lt _ (by decide)⟩ u
  have alt : ¬ 19 ∣ N.totient ∨ ¬ 43 ∣ N.totient := by
    by_contra! h
    have u := allowed_exponent hN eq p19 h.1 (by decide) (by decide)
    have v := allowed_exponent hN eq p43 h.2 (by decide) (by decide)
    have chk1 : ∀ i : Fin 18, 2 * (19-3)^i.val % 19 = 3 → i.val = 3 ∨ i.val = 12 :=
      by decide +kernel
    have chk2 : ∀ i : Fin 42, 2 * (43-3)^i.val % 43 = 3 → i.val = 16 ∨ i.val = 37 :=
      by decide +kernel
    have r1 : b%18 = 3 ∨ b%18 = 12 := chk1 ⟨b%18,Nat.mod_lt _ (by decide)⟩ u
    have r2 : b%42 = 16 ∨ b%42 = 37 := chk2 ⟨b%42,Nat.mod_lt _ (by decide)⟩ v
    clear * - hb r1 r2
    rw [Nat.even_iff] at hb
    omega
  apply hs
  rcases alt with q19 | q43
  · exact sieve hn h24 low 4000 262
      (fun r => (¬29 ∣ r-1) ∧ (¬53 ∣ r-1) ∧ (¬67 ∣ r-1) ∧ ¬19 ∣ r-1) (by decide)
      (fun r hr => ⟨forbid q29 r hr, forbid q53 r hr, forbid q67 r hr, forbid q19 r hr⟩)
      (by decide +kernel)
  · exact sieve hn h24 low 4000 262
      (fun r => (¬29 ∣ r-1) ∧ (¬53 ∣ r-1) ∧ (¬67 ∣ r-1) ∧ ¬43 ∣ r-1) (by decide)
      (fun r hr => ⟨forbid q29 r hr, forbid q53 r hr, forbid q67 r hr, forbid q43 r hr⟩)
      (by decide +kernel)

private lemma five_case {q b N : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hb : Even b) (hN : N+3 = 2*q^b) (h5 : 5 ∣ N) : b%4 = 2 ∧ (q%5 = 2 ∨ q%5 = 3) := by
  have hn : q%5 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  have hh : q^4 ≡ 1 [MOD 5] := by
    have chk : ∀ j : Fin 5, j.val ≠ 0 → j.val^4 % 5 = 1 := by decide
    rw [Nat.ModEq, Nat.pow_mod]
    exact chk ⟨q%5,by omega⟩ hn
  have hq' : q^b ≡ q^(b%4) [MOD 5] := by
    calc
      q^b = q^(b%4) * (q^4)^(b/4) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ q^(b%4) [MOD 5] := by
        simpa only [one_pow, mul_one] using (hh.pow (b/4)).mul_left (q^(b%4))
  have hm : 2 * q^(b%4) ≡ 3 [MOD 5] := by
    refine (hq'.symm.mul_left 2).trans ?_
    rw [← hN]
    simpa only [zero_add] using h5.modEq_zero_nat.add_right 3
  have chk : ∀ j : Fin 5, ∀ i : Fin 4, i.val%2 = 0 → (2 * j.val^i.val) % 5 = 3 →
      i.val = 2 ∧ (j.val = 2 ∨ j.val = 3) := by decide
  have hi := Nat.even_iff.mp hb
  apply chk ⟨q%5,by omega⟩ ⟨b%4,by omega⟩ (show (b%4)%2 = 0 by omega)
  have m1 : (q%5) ≡ q [MOD 5] := Nat.mod_mod q 5
  exact ((m1.pow (b%4)).mul_left 2).trans hm

/-- The gap in the 2-adic valuation depends on the presence of the small
prime factors 5 and 19. These restrictions do not require a factor count. -/
theorem restrictions {q b : ℕ} (hq : q.Prime) (hq4 : q%4 = 3) (hq3 : q%3 = 2)
    (hq7 : 7 ≤ q) (hb : Even b) (hb2 : 2 ≤ b)
    (he : Nat.totient (2*q^b-3)+2 = Nat.totient (q^b)) :
    let N := 2*q^b-3
    2^262 ∣ q+1 ∧ (¬ 5 ∣ N → 2^3162 ∣ q+1) ∧ (¬ 19 ∣ N → 2^461 ∣ q+1) ∧
      (5 ∣ N → b%4 = 2 ∧ (q%5 = 2 ∨ q%5 = 3) ∧ (q%5 = 3 → 2^637 ∣ q+1)) := by
  intro N
  have hpow : q ≤ q^b := Nat.le_self_pow (by omega) _
  have hn : 0 < N := by unfold N; omega
  have hN : N+3 = 2*q^b := by unfold N; omega
  have h24 : ∀ p ∈ N.primeFactors, p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ) := by
    intro p hp
    exact primeFactors_mod24 hq hq3 hb hb2 (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  change N.totient+2 = _ at he
  rw [Nat.totient_prime_pow hq (by omega)] at he
  have hsucc : q^(b-1)*q = q^b := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have he' : N.totient+2+q^(b-1) = q^b := by
    calc
      _ = q^(b-1)*(q-1+1) := by rw [he, Nat.mul_add, Nat.mul_one]
      _ = q^b := by rw [Nat.sub_add_cancel hq.one_le, hsucc]
  have low : 2*N.totient < N := by omega
  have eq : N.totient*q+2*q+q^b = q^b*q := by
    nlinarith only [hsucc, congrArg (fun y => y*q) he']
  obtain ⟨a5,a19,f5⟩ := exceptional hn h24 low
  refine ⟨lift_two hq4 hb eq _ (universal hN eq hb hn h24 low),
    fun h => lift_two hq4 hb eq _ (a5 h), fun h => lift_two hq4 hb eq _ (a19 h), ?_⟩
  intro h5
  obtain ⟨a,c⟩ := five_case hq hq7 hb hN h5
  refine ⟨a,c,fun h => lift_two hq4 hb eq _ (f5 ?_)⟩
  intro hf
  have hd := common hN eq h5 hf
  clear * - h hd
  omega

/-- The factor 5 is absent. -/
def H1 : Prop := ∀ q b : ℕ, q.Prime → q%4 = 3 → q%3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
  let N := 2*q^b-3
  131 ≤ N.primeFactors.card → ¬ 5 ∣ N → 2^3162 ∣ q+1 → N.totient+2 ≠ (q^b).totient

/-- The factor 5 is present. Separate refinements for residue 3 and for a missing 19. -/
def H2 : Prop := ∀ q b : ℕ, q.Prime → q%4 = 3 → q%3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
  let N := 2*q^b-3
  131 ≤ N.primeFactors.card → 5 ∣ N → b%4 = 2 → (q%5 = 2 ∨ q%5 = 3) →
  2^262 ∣ q+1 → (q%5 = 3 → 2^637 ∣ q+1) → (¬ 19 ∣ N → 2^461 ∣ q+1) →
  N.totient+2 ≠ (q^b).totient

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1_H3_R3.H1 := by
  intro absent present q b hq hq4 hq3 hq7 hb hb2 hc he
  obtain ⟨hu,ha,h19,hp⟩ := restrictions hq hq4 hq3 hq7 hb hb2 he
  by_cases h : 5 ∣ 2*q^b-3
  · obtain ⟨a,c,d⟩ := hp h
    exact present q b hq hq4 hq3 hq7 hb hb2 hc h a c hu d h19 he
  · exact absent q b hq hq4 hq3 hq7 hb hb2 hc h (ha h) he

theorem classification : OMA.R_oeis_a067843_R1_H2_R1_H3_R3.H1 ↔ H1 ∧ H2 :=
  ⟨fun h =>
    ⟨fun q b hq h4 h3 h7 hb h2 hc _ _ => h q b hq h4 h3 h7 hb h2 hc,
     fun q b hq h4 h3 h7 hb h2 hc _ _ _ _ _ _ => h q b hq h4 h3 h7 hb h2 hc⟩,
   fun h => main h.1 h.2⟩

end OMA.R_oeis_a067843_R1_H2_R1_H3_R3_H1_R2
