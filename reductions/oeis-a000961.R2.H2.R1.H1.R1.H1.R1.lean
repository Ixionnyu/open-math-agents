import OMAReductions.R_oeis_a000961_R2_H2_R1_H1_R1
import Mathlib

/-!
# A one-divisor test for the quotient-two branch of A000961

Source: https://oeis.org/A000961 and @1-13rm0d's parent reduction
https://github.com/lefttosolve2/open-math-agents/pull/260888.
The idea of completing the two largest primes and the proof of remove_pair are
adapted from @Dolcruz, https://github.com/lefttosolve2/open-math-agents/pull/32517.
The obstruction at 3 is due to @Corcholog in the related branch
https://github.com/lefttosolve2/open-math-agents/pull/48301.

Remove the largest primes q < r, leaving T. Write P for its product, F for its
totient product, and U for the sum of its one-prime deletion products. Put
a = P − F and h = 2P − F − U. In a solution h > 0 and hqr = a(q+r) + F.
Normality makes P and F coprime. A common divisor of h and a divides F, so
gcd(a,h) = 1. Hence D = a² + hF is coprime to a h F.

The factors x = hq − a and y = hr − a satisfy xy = D and 0 < x < y. Conversely
one need only test divisors x of D below the square root with h dividing a+x.
Since a is a unit modulo h, the congruence for y = D/x follows automatically.
Both primes are now determined by T and x.

Even cardinality rules out 3. If 5 occurs, every other residue is 2, 3 or 4.
The square of (p−1)/p modulo 5 is 1 for residue 3 and −1 for the other two.
The local product identity forces an odd number of primes in residue 3.
The two remaining assertions separate least prime 5 from least prime at least 7.
The theorem necessary proves the reverse implication.
-/

namespace OMA.R_oeis_a000961_R2_H2_R1_H1_R1_H1_R1
open Finset

private lemma delete_sum {s : Finset ℕ} {p : ℕ} (hp : p ∉ s) :
    (∑ q ∈ insert p s, ∏ r ∈ (insert p s).erase q, r) =
      (∏ r ∈ s, r) + p * (∑ q ∈ s, ∏ r ∈ s.erase q, r) := by
  rw [sum_insert hp, erase_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro q hq
  have hn : p ≠ q := by rintro rfl; contradiction
  rw [erase_insert_of_ne hn, prod_insert (fun h => hp (mem_of_mem_erase h))]

private lemma local_eq {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hs : ∀ q ∈ S, q.Prime ∧ Odd q)
    (he : (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, r) = 2 * ∏ q ∈ S, q) :
    (∏ q ∈ S.erase p, ((q : ZMod p) - 1)) = ∏ q ∈ S.erase p, (q : ZMod p) := by
  have hcast : ((∏ q ∈ S, (q - 1) : ℕ) : ZMod p) = ∏ q ∈ S, ((q : ZMod p) - 1) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun q hq => by rw [Nat.cast_sub (hs q hq).1.one_le, Nat.cast_one]
  have h := congrArg (fun x : ℕ => (x : ZMod p)) he
  rw [Nat.cast_add, hcast, ← insert_erase hp, delete_sum (notMem_erase p S),
    prod_insert (notMem_erase p S), prod_insert (notMem_erase p S)] at h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_prod, ZMod.natCast_self, zero_sub,
    neg_one_mul, zero_mul, mul_zero, add_zero, neg_add_eq_zero] at h
  exact h

private lemma allowed_residue {S : Finset ℕ} {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S.erase p)
    (hs : ∀ q ∈ S, q.Prime ∧ Odd q)
    (hn : ∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) :
    (q : ZMod p) ≠ 0 ∧ (q : ZMod p) ≠ 1 := by
  obtain ⟨hne, hq⟩ := mem_erase.mp hq
  constructor
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq (hs _ hp).1 (hs _ hq).1).mp h).symm
  · intro h
    apply hn _ hp _ hq
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hs _ hq).1.one_le, h, Nat.cast_one, sub_self]

private lemma three_out {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime ∧ Odd q)
    (hn : ∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) (heven : S.card ≡ 2 [MOD 2])
    (he : (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, r) = 2 * ∏ q ∈ S, q) :
    3 ∉ S := by
  intro h3
  have h := local_eq h3 hs he
  have ho : Odd (S.erase 3).card := by
    rw [Nat.odd_iff, card_erase_of_mem h3]
    have := card_pos.mpr (show S.Nonempty from ⟨3, h3⟩)
    unfold Nat.ModEq at heven
    omega
  have f : ∀ i : ZMod 3, i ≠ 0 ∧ i ≠ 1 → i = -1 := by decide
  have hres (q) (hq : q ∈ S.erase 3) : (q : ZMod 3) = -1 := f _ (allowed_residue h3 hq hs hn)
  have hp (q) (hq : q ∈ S.erase 3) : (q : ZMod 3) - 1 = 1 := by
    rw [hres q hq]
    decide
  rw [prod_congr rfl hp, prod_congr rfl hres, prod_const_one, prod_const, ho.neg_one_pow] at h
  exact (by decide : (1 : ZMod 3) ≠ -1) h

private lemma five_test {S : Finset ℕ} (h5 : 5 ∈ S) (hs : ∀ q ∈ S, q.Prime ∧ Odd q)
    (hn : ∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) (heven : S.card ≡ 2 [MOD 2])
    (he : (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, r) = 2 * ∏ q ∈ S, q) :
    Odd ((S.erase 5).filter (fun q => q % 5 = 3)).card := by
  have ho : Odd (S.erase 5).card := by
    rw [Nat.odd_iff, card_erase_of_mem h5]
    have := card_pos.mpr (show S.Nonempty from ⟨5, h5⟩)
    unfold Nat.ModEq at heven
    omega
  have f : ∀ i : ZMod 5, i ≠ 0 ∧ i ≠ 1 →
      (i - 1) ^ 2 = -1 * (if i.val = 3 then -1 else 1) * i ^ 2 := by decide
  have hf (q : ℕ) (hq : q ∈ S.erase 5) :
      ((q : ZMod 5) - 1) ^ 2 =
        -1 * (if q % 5 = 3 then -1 else 1) * (q : ZMod 5) ^ 2 := by
    simpa only [ZMod.val_natCast] using f q (allowed_residue h5 hq hs hn)
  have cancel : ∀ i : ZMod 5, -i = i → i = 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz : (∏ q ∈ S.erase 5, (q : ZMod 5) ^ 2) ≠ 0 :=
    prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (allowed_residue h5 hq hs hn).1
  have h := congrArg (fun i : ZMod 5 => i ^ 2) (local_eq h5 hs he)
  rw [← prod_pow, ← prod_pow, prod_congr rfl hf, prod_mul_distrib, prod_mul_distrib,
    prod_const, ho.neg_one_pow, ← prod_filter, prod_const] at h
  by_contra hnodd
  rw [(Nat.not_odd_iff_even.mp hnodd).neg_one_pow, mul_one, neg_one_mul] at h
  exact hz (cancel _ h)

private lemma peel_iff {P F U q r : ℕ} (hF : 0 < F) (hle : F ≤ P)
    (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (r - 1) * ((q - 1) * F) + (q * P + r * (P + q * U)) = 2 * (r * (q * P)) ↔
    0 < 2 * P - (F + U) ∧
      (2 * P - (F + U)) * q * r = (P - F) * (q + r) + F := by
  have he : (r - 1) * ((q - 1) * F) + (q * P + r * (P + q * U)) =
      (F + U) * (q * r) + ((P - F) * (q + r) + F) := by
    zify [hr, hq, hle]
    ring
  rw [he, show 2 * (r * (q * P)) = 2 * P * (q * r) by ring, mul_assoc (2 * P - _),
    Nat.sub_mul (2 * P) (F + U) (q * r)]
  constructor
  · intro h
    have hh : (F + U) * (q * r) < 2 * P * (q * r) := by omega
    exact ⟨Nat.sub_pos_of_lt (Nat.lt_of_mul_lt_mul_right hh), by omega⟩
  · rintro ⟨hpos, h⟩
    have := Nat.mul_le_mul_right (q * r) (show F + U ≤ 2 * P by omega)
    omega

private lemma coprime_gap {a h q r F : ℕ} (hc : a.Coprime F)
    (he : h * q * r = a * (q + r) + F) :
    a.Coprime h ∧ (a ^ 2 + h * F).Coprime (a * h * F) := by
  have ah : a.Coprime h := by
    apply Nat.coprime_of_dvd'
    intro p _ hpa hph
    have hd : p ∣ a * (q + r) + F := by
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hph _) _
    have hpF := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpa (q + r))).mpr hd
    exact hc ▸ Nat.dvd_gcd hpa hpF
  refine ⟨ah, Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact ((Nat.coprime_add_iff_right (dvd_pow_self a (by decide : 2 ≠ 0))).mpr
      (Nat.coprime_mul_iff_right.mpr ⟨ah, hc⟩)).symm
  · exact ((Nat.coprime_add_iff_left (dvd_mul_right h F)).mpr (ah.symm.pow_right 2)).symm
  · exact ((Nat.coprime_add_iff_left (dvd_mul_left F h)).mpr (hc.symm.pow_right 2)).symm

private lemma factor_pair {a h q r F : ℕ} (hF : 0 < F) (hh : 0 < h) (hqr : q < r)
    (he : h * q * r = a * (q + r) + F) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x * y = a ^ 2 + h * F ∧
      h * q = a + x ∧ h * r = a + y := by
  have hq : a < h * q := Nat.lt_of_mul_lt_mul_right (a := r) (by rw [he, mul_add]; omega)
  have hr : h * q < h * r := Nat.mul_lt_mul_of_pos_left hqr hh
  refine ⟨h * q - a, h * r - a, by omega, by omega, ?_, by omega, by omega⟩
  zify [hq.le, (hq.trans hr).le] at he ⊢
  linear_combination h * he

private lemma recover_pair {a h q r F x y : ℕ} (hh : 0 < h)
    (he : x * y = a ^ 2 + h * F) (hx : h * q = a + x) (hy : h * r = a + y) :
    h * q * r = a * (q + r) + F := by
  apply Nat.eq_of_mul_eq_mul_left hh
  calc
    h * (h * q * r) = h * q * (h * r) := by ring
    _ = (a + x) * (a + y) := by rw [hx, hy]
    _ = h * (a * (q + r) + F) := by
      nlinarith only [he, congrArg (a * ·) hx, congrArg (a * ·) hy]

/-- Adapted from @Dolcruz, two_largest in oeis-a000961.R1.H2.R1 (#32517). -/
private lemma remove_pair {S : Finset ℕ} (hc : 6 ≤ S.card) :
    ∃ (T : Finset ℕ) (q r : ℕ), S = insert r (insert q T) ∧ q < r ∧
      (∀ s ∈ T, s < q) ∧ 4 ≤ T.card := by
  let r := S.max' (card_pos.mp (by omega))
  have hr : r ∈ S := max'_mem _ _
  let U := S.erase r
  have hU : 5 ≤ U.card := by unfold U; rw [card_erase_of_mem hr]; omega
  let q := U.max' (card_pos.mp (by omega))
  have hq : q ∈ U := max'_mem _ _
  obtain ⟨hne, hqS⟩ := mem_erase.mp hq
  refine ⟨U.erase q, q, r, ?_, lt_of_le_of_ne (le_max' S q hqS) hne, ?_, ?_⟩
  · rw [insert_erase hq, show insert r U = S from insert_erase hr]
  · intro s hs
    exact lt_of_le_of_ne (le_max' U s (mem_erase.mp hs).2) (mem_erase.mp hs).1
  · rw [card_erase_of_mem hq]
    omega

private lemma peel {T : Finset ℕ} {q r : ℕ} (hqr : q < r) (ht : ∀ s ∈ T, s < q)
    (hs : ∀ p ∈ insert r (insert q T), p.Prime ∧ Odd p) :
    let S := insert r (insert q T)
    let P := ∏ p ∈ T, p
    let F := ∏ p ∈ T, (p - 1)
    let U := ∑ p ∈ T, ∏ s ∈ T.erase p, s
    let a := P - F
    let h := 2 * P - (F + U)
    ((∏ p ∈ S, (p - 1)) + (∑ p ∈ S, ∏ s ∈ S.erase p, s) = 2 * ∏ p ∈ S, p) ↔
      0 < h ∧ h * q * r = a * (q + r) + F := by
  have hq : q ∉ T := fun h => lt_irrefl q (ht q h)
  have hr : r ∉ insert q T := by
    intro h
    rcases mem_insert.mp h with e | h
    · omega
    · have := ht r h
      omega
  have hF : 0 < ∏ p ∈ T, (p - 1) := prod_pos fun p hp =>
    Nat.sub_pos_of_lt (hs p (by simp [hp])).1.one_lt
  have hle : (∏ p ∈ T, (p - 1)) ≤ ∏ p ∈ T, p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
  dsimp only
  rw [delete_sum hr, delete_sum hq]
  simp only [prod_insert hr, prod_insert hq]
  exact peel_iff hF hle (hs q (by simp)).1.one_le (hs r (by simp)).1.one_le

private lemma base_coprime (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime)
    (hn : ∀ p ∈ T, ∀ q ∈ T, ¬ p ∣ q - 1) :
    Nat.Coprime ((∏ p ∈ T, p) - ∏ p ∈ T, (p - 1)) (∏ p ∈ T, (p - 1)) := by
  have hle : (∏ p ∈ T, (p - 1)) ≤ ∏ p ∈ T, p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
  exact (Nat.coprime_sub_self_left hle).mpr (Nat.coprime_prod_left_iff.mpr fun p h =>
    Nat.coprime_prod_right_iff.mpr fun q hq => (hp p h).coprime_iff_not_dvd.mpr (hn p h q hq))

/-- Coprimality converts the congruence for a single divisor into the congruence
for its complementary divisor. -/
private lemma partner {a h F x y : ℕ} (hc : a.Coprime h)
    (he : x * y = a ^ 2 + h * F) (hx : h ∣ a + x) : h ∣ a + y := by
  have ht : h ∣ (a + y) * a + h * F := by
    rw [show (a + y) * a + h * F = (a + x) * y by linarith only [he]]
    exact dvd_mul_of_dvd_left hx y
  exact hc.symm.dvd_mul_right.mp ((Nat.dvd_add_iff_left (dvd_mul_right h F)).mpr ht)

private lemma complete {a h F x : ℕ}
    (hh : 0 < h) (hc : a.Coprime h)
    (hx : x ∈ (a ^ 2 + h * F).divisors) (hlt : x < (a ^ 2 + h * F) / x)
    (hd : h ∣ a + x) :
    let y := (a ^ 2 + h * F) / x
    let q := (a + x) / h
    let r := (a + y) / h
    q < r ∧ h * q * r = a * (q + r) + F := by
  let y := (a ^ 2 + h * F) / x
  have he : x * y = a ^ 2 + h * F := Nat.mul_div_cancel' (Nat.mem_divisors.mp hx).1
  have hq := Nat.mul_div_cancel' hd
  have hr := Nat.mul_div_cancel' (partner hc he hd)
  refine ⟨?_, recover_pair hh he hq hr⟩
  apply Nat.lt_of_mul_lt_mul_left (a := h)
  rw [hq, hr]
  exact Nat.add_lt_add_left hlt a

/-- Supports with least prime five must pass a quadratic residue test modulo five. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, 4 ≤ T.card → 5 ∈ T →
  let P := ∏ p ∈ T, p
  let F := ∏ p ∈ T, (p - 1)
  let U := ∑ p ∈ T, ∏ s ∈ T.erase p, s
  let a := P - F
  let h := 2 * P - (F + U)
  let D := a ^ 2 + h * F
  0 < h → Nat.Coprime a h → Nat.Coprime D (a * h * F) →
  ∀ x ∈ D.divisors, let y := D / x
  x < y → h ∣ a + x →
  let q := (a + x) / h
  let r := (a + y) / h
  let S := insert r (insert q T)
  (∀ t ∈ T, t < q) → (∀ p ∈ S, 5 ≤ p) →
  S.card ≡ 2 [MOD 2] →
  Odd ((S.erase 5).filter (fun p => p % 5 = 3)).card →
  (∀ u ∈ S, ∀ d : ℕ, (∀ p ∈ S.erase u, d ≤ p) → d * 2 < d + S.card) →
  (∀ p ∈ S, p.Prime ∧ Odd p) →
  ¬ (∀ p ∈ S, ∀ s ∈ S, ¬ p ∣ s - 1)

/-- For larger least prime, the divisor search excludes 3 and 5 throughout. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, 4 ≤ T.card → 5 ∉ T →
  let P := ∏ p ∈ T, p
  let F := ∏ p ∈ T, (p - 1)
  let U := ∑ p ∈ T, ∏ s ∈ T.erase p, s
  let a := P - F
  let h := 2 * P - (F + U)
  let D := a ^ 2 + h * F
  0 < h → Nat.Coprime a h → Nat.Coprime D (a * h * F) →
  ∀ x ∈ D.divisors, let y := D / x
  x < y → h ∣ a + x →
  let q := (a + x) / h
  let r := (a + y) / h
  let S := insert r (insert q T)
  (∀ t ∈ T, t < q) → (∀ p ∈ S, 7 ≤ p) →
  S.card ≡ 2 [MOD 2] →
  (∀ u ∈ S, ∀ d : ℕ, (∀ p ∈ S.erase u, d ≤ p) → d * 2 < d + S.card) →
  (∀ p ∈ S, p.Prime ∧ Odd p) →
  ¬ (∀ p ∈ S, ∀ s ∈ S, ¬ p ∣ s - 1)

theorem main : H1 → H2 → OMA.R_oeis_a000961_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 S hc hs hn hpar hb he
  have h3 := three_out hs hn hpar he
  have hmin (p) (hp : p ∈ S) : 5 ≤ p := by
    have := (hs p hp).1.two_le
    have ho := Nat.odd_iff.mp (hs p hp).2
    have hp3 : p ≠ 3 := by rintro rfl; contradiction
    omega
  have hc6 : 6 ≤ S.card := by
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < S.card by omega)
    have := hb p hp 5 (fun s h => hmin s (mem_of_mem_erase h))
    omega
  obtain ⟨T, q, r, rfl, hqr, hlt, hT⟩ := remove_pair hc6
  let P := ∏ p ∈ T, p
  let F := ∏ p ∈ T, (p - 1)
  let U := ∑ p ∈ T, ∏ s ∈ T.erase p, s
  let a := P - F
  let h := 2 * P - (F + U)
  let D := a ^ 2 + h * F
  have hsub {p} (hp : p ∈ T) : p ∈ insert r (insert q T) := by simp [hp]
  have hF : 0 < F := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p (hsub hp)).1.one_lt
  have hcF : a.Coprime F := base_coprime T (fun p hp => (hs p (hsub hp)).1)
    (fun p hp s ht => hn p (hsub hp) s (hsub ht))
  obtain ⟨hh, heq⟩ := (peel hqr hlt hs).mp he
  change 0 < h at hh
  change h * q * r = a * (q + r) + F at heq
  obtain ⟨hac, hdc⟩ := coprime_gap hcF heq
  obtain ⟨x, y, hxp, hxy, hd, hx, hy⟩ := factor_pair hF hh hqr heq
  change x * y = D at hd
  have hxD : x ∈ D.divisors := Nat.mem_divisors.mpr
    ⟨⟨y, hd.symm⟩, by rw [← hd]; have : 0 < y := hxp.trans hxy; positivity⟩
  have hyD : D / x = y := by rw [← hd, Nat.mul_div_cancel_left _ hxp]
  have hdx : h ∣ a + x := ⟨q, hx.symm⟩
  have hly : x < D / x := by rw [hyD]; exact hxy
  have hqx : (a + x) / h = q := by rw [← hx, Nat.mul_div_cancel_left _ hh]
  have hrx : (a + D / x) / h = r := by rw [hyD, ← hy, Nat.mul_div_cancel_left _ hh]
  by_cases h5 : 5 ∈ T
  · have ho := five_test (hsub h5) hs hn hpar he
    rw [← hqx] at hlt
    rw [← hqx, ← hrx] at hmin hpar ho hb hs hn
    exact h1 T hT h5 hh hac hdc x hxD hly hdx hlt hmin hpar ho hb hs hn
  · have h7 (p) (hp : p ∈ insert r (insert q T)) : 7 ≤ p := by
      obtain ⟨t, ht⟩ := card_pos.mp (show 0 < T.card by omega)
      have := hmin t (hsub ht)
      have := hlt t ht
      have := hmin p hp
      have ho := Nat.odd_iff.mp (hs p hp).2
      have hp5 : p ≠ 5 := by
        rintro rfl
        simp only [mem_insert, h5, or_false] at hp
        omega
      omega
    rw [← hqx] at hlt
    rw [← hqx, ← hrx] at h7 hpar hb hs hn
    exact h2 T hT h5 hh hac hdc x hxD hly hdx hlt h7 hpar hb hs hn

/-- Every surviving divisor would give exactly a forbidden support for the parent step. -/
theorem necessary : OMA.R_oeis_a000961_R2_H2_R1_H1_R1.H1 → H1 ∧ H2 := by
  intro h
  constructor
  · intro T ht _
    dsimp only
    intro hh hac _ x hx hlt hd hmax _ hpar _ hb hs hn
    obtain ⟨hqr, he⟩ := complete hh hac hx hlt hd
    exact h _ (le_trans (show 2 ≤ T.card by omega)
      (card_le_card ((subset_insert _ T).trans (subset_insert _ _)))) hs hn hpar hb
      ((peel hqr hmax hs).mpr ⟨hh, he⟩)
  · intro T ht _
    dsimp only
    intro hh hac _ x hx hlt hd hmax _ hpar hb hs hn
    obtain ⟨hqr, he⟩ := complete hh hac hx hlt hd
    exact h _ (le_trans (show 2 ≤ T.card by omega)
      (card_le_card ((subset_insert _ T).trans (subset_insert _ _)))) hs hn hpar hb
      ((peel hqr hmax hs).mpr ⟨hh, he⟩)

end OMA.R_oeis_a000961_R2_H2_R1_H1_R1_H1_R1
