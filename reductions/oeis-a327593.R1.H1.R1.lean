import OMAReductions.R_oeis_a327593_R1
import Mathlib

/-!
For k+1 = p^e m, the exponent in the local test modulo p^(2e) can be
replaced by gcd(m−1,p−1). This works in both directions. The original
congruence at k is thus equivalent to a collection of tests on prime powers.

Sources:
* https://oeis.org/A327593 (Felix Fröhlich's repdigit conjectures)
* https://oeis.org/A240719 (Felix Fröhlich, 8 June 2015, for the condition
  on prime factors and the exclusion of composites supported on 1093 and 3511)
* reductions/oeis-a327593.R1.lean (reduction to even k)
-/

namespace OMA.R_oeis_a327593_R1_H1_R1
open OMA.S_oeis_a327593

private lemma multiple {a b d : ℕ} (h : 2^a ≡ 1 [MOD d]) (hab : a ∣ b) :
    2^b ≡ 1 [MOD d] := by
  obtain ⟨c, rfl⟩ := hab
  rw [pow_mul]
  simpa only [one_pow] using h.pow c

-- Reducing the exponent n−1 modulo p−1 replaces n by the cofactor n/p^e.
private lemma cofactor {n p e : ℕ} (hn : 1 < n) (hp : p.Prime) (hd : p^e ∣ n) :
    Nat.gcd (n-1) (p-1) = Nat.gcd (n/p^e-1) (p-1) := by
  have hm : 1 ≤ n/p^e := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (pow_pos hp.pos _)
  have he : p ≡ 1 [MOD p-1] :=
    ((Nat.modEq_iff_dvd' hp.one_le).mpr (dvd_refl _)).symm
  have h := (he.pow e).mul_left (n/p^e)
  rw [Nat.div_mul_cancel hd, one_pow, mul_one] at h
  have h' := h.sub (by omega : 1 ≤ n) hm (Nat.ModEq.refl 1)
  unfold Nat.ModEq at h'
  rw [Nat.gcd_comm, Nat.gcd_rec, h', ← Nat.gcd_rec, Nat.gcd_comm]

private lemma tests {n : ℕ} (hn : 1 < n) (odd : Odd n) :
    2^(n-1) ≡ 1 [MOD n^2] ↔
    ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ n →
      2^Nat.gcd (n/p^e-1) (p-1) ≡ 1 [MOD p^(2*e)] := by
  constructor
  · intro h p e hp he hd
    have d := (dvd_pow_self p he.ne').trans hd
    have cop : p.Coprime (n-1) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro bad
      have := Nat.dvd_sub d bad
      rw [show n-(n-1) = 1 by omega] at this
      exact hp.ne_one (Nat.dvd_one.mp this)
    have hpow : p^(2*e) ∣ n^2 := by rw [Nat.mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hd _
    have c := ((Nat.coprime_two_left.mpr odd).of_dvd_right d).pow_right (2*e)
    have euler := Nat.ModEq.pow_totient c
    rw [Nat.totient_prime_pow hp (by omega)] at euler
    have both := Nat.dvd_gcd
      ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp (Nat.ModEq.of_dvd hpow h).symm)
      ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp euler.symm)
    rw [Nat.pow_sub_one_gcd_pow_sub_one, (cop.pow_left _).gcd_mul_left_cancel_right,
      cofactor hn hp hd] at both
    exact ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr both).symm
  · intro h
    refine ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr ?_).symm
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hd
    have hr := (hp.pow_dvd_iff_le_factorization (by positivity : n^2 ≠ 0)).mp hd
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hr
    by_cases hz : r = 0
    · simp [hz]
    have hpw := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr
      (le_refl (n.factorization p))
    have test := h p (n.factorization p) hp (by omega) hpw
    rw [← cofactor hn hp hpw] at test
    exact (pow_dvd_pow p hr).trans ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (multiple test (Nat.gcd_dvd_left _ _)).symm)

set_option maxHeartbeats 1000000 in
private lemma small {p : ℕ} (hp : p.Prime) (h : 2 ^ (p-1) ≡ 1 [MOD p^2]) :
    p = 1093 ∨ p = 3511 ∨ 65536 ≤ p := by
  have check : ∀ i < 256, ∀ j < 256, let x := 256*i + j
      (decide (2 ≤ x) && decide (x ≤ 31 ∨ Nat.gcd x (Nat.factorial 31) = 1)) = true → 2 ^ (x-1) ≡ 1 [MOD x^2] → x = 1093 ∨ x = 3511 := by
    decide +kernel
  by_cases hl : 65536 ≤ p
  · exact Or.inr (Or.inr hl)
  have hc := check (p/256) (by omega) (p%256) (by omega)
  dsimp only at hc
  rw [Nat.div_add_mod] at hc
  have sieve : p ≤ 31 ∨ Nat.gcd p (Nat.factorial 31) = 1 :=
    or_iff_not_imp_left.mpr fun hlt => (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
  exact (hc (by simp [hp.two_le, sieve]) h).imp_right Or.inl

-- The first two Wieferich primes cannot occur to higher multiplicity.
private lemma simple {n p : ℕ} (ht : ∀ q e : ℕ, q.Prime → 0 < e → q^e ∣ n →
      2^Nat.gcd (n/q^e-1) (q-1) ≡ 1 [MOD q^(2*e)])
    (hp : p = 1093 ∨ p = 3511) : ¬p^2 ∣ n := by
  intro hd
  have pr : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hh : 2^(p-1) ≡ 1 [MOD p^4] :=
    multiple (ht p 2 pr (by decide) hd) (Nat.gcd_dvd_right _ _)
  have no : ¬2^(p-1) ≡ 1 [MOD p^4] := by
    rcases hp with rfl | rfl <;> decide +kernel
  exact no hh

private lemma alternatives {n : ℕ} (ht : ∀ q e : ℕ, q.Prime → 0 < e → q^e ∣ n →
      2^Nat.gcd (n/q^e-1) (q-1) ≡ 1 [MOD q^(2*e)])
    {p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    p = 1093 ∨ p = 3511 ∨ 65536 ≤ p := by
  exact small hp (multiple (ht p 1 hp (by decide) (by rwa [pow_one])) (Nat.gcd_dvd_right _ _))

private lemma large_factor {n : ℕ} (hn : 1 < n) (np : ¬ n.Prime)
    (ht : ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ n →
      2^Nat.gcd (n/p^e-1) (p-1) ≡ 1 [MOD p^(2*e)]) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 65536 ≤ p := by
  by_contra! h
  have hd : n ∣ 1093 * 3511 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp pe
    by_cases hz : e = 0
    · simp [hz]
    have pn := (dvd_pow_self p hz).trans pe
    have old : p = 1093 ∨ p = 3511 := by
      have := alternatives ht hp pn
      have := h p hp pn
      omega
    have he : e = 1 := by
      by_contra ne
      exact simple ht old ((pow_dvd_pow p (by omega : 2 ≤ e)).trans pe)
    rw [he, pow_one]
    rcases old with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have pa : Nat.Prime 1093 := by norm_num
  have pb : Nat.Prime 3511 := by norm_num
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime pa).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime pb).mp hb with rfl | rfl
  · omega
  · exact np (by simpa using pb)
  · exact np (by simpa using pa)
  · have hh := ht 1093 1 pa (by decide) (by decide)
    exact (by decide +kernel : ¬2^Nat.gcd (1093*3511/1093^1-1) (1093-1) ≡ 1 [MOD 1093^(2*1)]) hh

private lemma cofactor_bound {n p e : ℕ} (lt : p^e < n) (hd : p^e ∣ n)
    (test : 2^Nat.gcd (n/p^e-1) (p-1) ≡ 1 [MOD p^(2*e)]) :
    p^(2*e) < 2^(n/p^e-1) := by
  have hdiv : 1 < n/p^e := by
    by_contra! bad
    have := Nat.mul_le_mul_left (p^e) bad
    rw [Nat.mul_div_cancel' hd, mul_one] at this
    omega
  have h := multiple test (Nat.gcd_dvd_left _ _)
  have d := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h.symm
  have pow : 1 < 2^(n/p^e-1) := Nat.one_lt_pow (by omega) (by decide)
  have := Nat.le_of_dvd (by omega) d
  omega

/-- The remaining prime case is the repdigit condition at a new Wieferich prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 65536 ≤ p → 2^(p-1) ≡ 1 [MOD p^2] → InSeq (p-1)

/-- For a composite, each prime power must pass a test involving only its cofactor
and its base prime. Every proper prime power also satisfies a strict size bound. -/
def H2 : Prop := ∀ n : ℕ, 71630848 ≤ n → Odd n → ¬n.Prime →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 65536 ≤ p) →
    ¬1093^2 ∣ n → ¬3511^2 ∣ n →
    (∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ n →
      (2^Nat.gcd (n/p^e-1) (p-1) ≡ 1 [MOD p^(2*e)]) ∧
      (p^e < n → p^(2*e) < 2^(n/p^e-1))) → InSeq (n-1)

theorem main : H1 → H2 → OMA.R_oeis_a327593_R1.H1 := by
  intro prime composite k hk he h
  let n := k+1
  have hn : 1 < n := by dsimp [n]; omega
  have odd : Odd n := by obtain ⟨a,ha⟩ := he; exact ⟨a, by dsimp [n]; omega⟩
  have global : 2^(n-1) ≡ 1 [MOD n^2] := h
  change InSeq (n-1)
  by_cases pr : n.Prime
  · rcases small pr global with h1 | h2 | big
    · rw [h1]
      exact ⟨4, by decide, by decide, 4, by decide⟩
    · rw [h2]
      exact ⟨3, by decide, by decide, 6, by decide⟩
    · exact prime n pr big global
  have ht := (tests hn odd).mp global
  have witness := large_factor hn pr ht
  have lower : 71630848 ≤ n := by
    obtain ⟨p,hp,pn,large⟩ := witness
    obtain ⟨m,hm⟩ := pn
    have hm1 : m ≠ 1 := by
      intro one
      rw [one, mul_one] at hm
      exact pr (hm.symm ▸ hp)
    obtain ⟨q,hq,qm⟩ := Nat.exists_prime_and_dvd hm1
    have qn := qm.trans (show m ∣ n by rw [hm]; exact dvd_mul_left _ _)
    have hq' := alternatives ht hq qn
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro eq; rw [eq, mul_zero] at hm; omega)
    have qm' := Nat.le_of_dvd hm0 qm
    rw [hm]
    exact Nat.mul_le_mul large (by omega : 1093 ≤ m)
  refine composite n lower odd pr witness (simple ht (.inl rfl)) (simple ht (.inr rfl)) ?_
  intro p e hp he hd
  have t := ht p e hp he hd
  exact ⟨t, fun lt => cofactor_bound lt hd t⟩

-- The two remaining hypotheses impose no extra conjecture.
theorem necessary (h : OMA.R_oeis_a327593_R1.H1) : H1 ∧ H2 := by
  have aux (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) (ht : 2^(n-1) ≡ 1 [MOD n^2]) : InSeq (n-1) := by
    have he : Even (n-1) := by obtain ⟨a,ha⟩ := ho; exact ⟨a,by omega⟩
    exact h _ (by omega) he (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)])
  constructor
  · intro p hp big hw
    exact aux p (by omega) (hp.odd_of_ne_two (by omega)) hw
  · intro n hn ho _ _ _ _ ht
    exact aux n (by omega) ho ((tests (by omega) ho).mpr (fun p e hp he hd => (ht p e hp he hd).1))

end OMA.R_oeis_a327593_R1_H1_R1
