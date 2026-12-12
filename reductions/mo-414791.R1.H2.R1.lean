import OMAReductions.R_mo_414791_R1
import Mathlib

/-!
# A fourth-power-free exceptional set for Sun's integral problem

This is the integer branch of Zhi-Wei Sun, Conjecture 2 in
https://mathoverflow.net/questions/414791, as reduced by @1-13rm0d in
https://github.com/lefttosolve2/open-math-agents/pull/264564.

Remove every fourth-power divisor by scaling. A classical representation
n = w⁴ + u⁴ + y² + z² lifts by using (w, 3u, 9y, 9z). Conversely a representation
of 81n with 3 ∣ x descends to a classical one by twice dividing y and z by 3.
We discharge all eight proposed classical exceptions in https://oeis.org/A214891
directly, without assuming that this list is exhaustive. Thus the remaining questions
concern only a possible *new* classical exception. The quantifier over w and u
detects such an exception using Fermat's two-square criterion in Mathlib.

For a new exception, 3 ∤ x forces the remainder S = 81n − 81w⁴ − x⁴ to be 2 modulo 3.
Factor S = a²k with k squarefree. The sum-of-two-squares condition says that each
prime of k is 2, 1 modulo 12, or 5 modulo 12. Moreover k is 2 or 5 modulo 12,
and in the latter case a prime divisor congruent to 5 modulo 12 must occur.

There are just six nonzero residues of n modulo 16 that force a unique number of
odd fourth-power bases. In these classes H1 also records the finer restrictions
on a and k. H2 treats the other classes. The theorem necessary proves that the
extra conditions lose no solutions. Neither residual question is solved here.
-/

namespace OMA.R_mo_414791_R1_H2_R1

/-- Independent finite search, in increasing order of x, w and y. -/
private lemma small {n : ℕ} (hn : n ≤ 150) :
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  let T : List (ℕ × ℕ × ℕ × ℕ) := [
    (0, 0, 0, 0), (0, 0, 0, 9), (0, 0, 9, 9), (1, 0, 9, 9), (0, 0, 0, 18),
    (0, 0, 9, 18), (1, 0, 9, 18), (1, 1, 1, 22), (0, 0, 18, 18), (0, 0, 0, 27),
    (0, 0, 9, 27), (1, 0, 9, 27), (1, 1, 7, 29), (0, 0, 18, 27), (1, 0, 18, 27),
    (1, 3, 18, 27), (0, 0, 0, 36), (0, 0, 9, 36), (0, 0, 27, 27), (1, 0, 27, 27),
    (0, 0, 18, 36), (1, 0, 18, 36), (0, 1, 10, 41), (1, 1, 10, 41), (2, 0, 18, 18),
    (0, 0, 0, 45), (0, 0, 9, 45), (1, 0, 9, 45), (1, 1, 31, 35), (0, 0, 18, 45),
    (1, 0, 18, 45), (1, 3, 18, 45), (0, 0, 36, 36), (1, 0, 36, 36), (0, 0, 27, 45),
    (1, 0, 27, 45), (0, 0, 0, 54), (0, 0, 9, 54), (1, 0, 9, 54), (1, 1, 26, 49),
    (0, 0, 18, 54), (0, 0, 36, 45), (1, 0, 36, 45), (0, 1, 1, 59), (1, 1, 1, 59),
    (0, 0, 27, 54), (1, 0, 27, 54), (1, 1, 2, 61), (2, 0, 36, 36), (0, 0, 0, 63),
    (0, 0, 9, 63), (1, 0, 9, 63), (0, 0, 36, 54), (0, 0, 18, 63), (1, 0, 18, 63),
    (1, 1, 23, 62), (2, 0, 18, 54), (2, 0, 36, 45), (0, 0, 27, 63), (1, 0, 27, 63),
    (1, 1, 17, 67), (0, 0, 45, 54), (1, 0, 45, 54), (1, 1, 11, 70), (0, 0, 0, 72),
    (0, 0, 9, 72), (1, 0, 9, 72), (0, 1, 49, 55), (0, 0, 18, 72), (1, 0, 18, 72),
    (0, 1, 38, 65), (1, 1, 38, 65), (0, 0, 54, 54), (0, 0, 27, 72), (0, 0, 45, 63),
    (1, 0, 45, 63), (1, 1, 43, 65), (2, 0, 45, 54), (0, 1, 29, 74), (1, 1, 29, 74),
    (0, 0, 36, 72), (0, 0, 0, 81), (0, 0, 9, 81), (1, 0, 9, 81), (2, 0, 18, 72),
    (0, 0, 18, 81), (1, 0, 18, 81), (3, 1, 1, 22), (2, 0, 54, 54), (0, 0, 45, 72),
    (0, 0, 27, 81), (1, 0, 27, 81), (3, 1, 7, 29), (0, 2, 11, 86), (3, 0, 18, 27),
    (3, 3, 18, 27), (2, 0, 36, 72), (0, 0, 36, 81), (0, 0, 63, 63), (1, 0, 63, 63),
    (0, 0, 0, 90), (0, 0, 9, 90), (1, 0, 9, 90), (3, 1, 10, 41), (0, 0, 18, 90),
    (1, 0, 18, 90), (0, 0, 45, 81), (1, 0, 45, 81), (3, 1, 31, 35), (0, 0, 27, 90),
    (1, 0, 27, 90), (1, 3, 27, 90), (2, 2, 4, 88), (0, 0, 63, 72), (1, 0, 63, 72),
    (3, 0, 27, 45), (0, 0, 36, 90), (0, 0, 54, 81), (1, 0, 54, 81), (3, 1, 26, 49),
    (2, 0, 18, 90), (0, 0, 0, 99), (0, 0, 9, 99), (1, 0, 9, 99), (1, 1, 41, 91),
    (0, 0, 18, 99), (1, 0, 18, 99), (1, 1, 2, 101), (0, 0, 72, 72), (1, 0, 72, 72),
    (0, 0, 27, 99), (1, 0, 27, 99), (2, 0, 36, 90), (2, 0, 54, 81), (3, 0, 18, 63),
    (1, 1, 38, 97), (0, 0, 54, 90), (0, 0, 36, 99), (1, 0, 36, 99), (3, 0, 27, 63),
    (1, 1, 43, 97), (2, 0, 18, 99), (3, 0, 45, 54), (3, 1, 11, 70), (0, 0, 0, 108),
    (0, 0, 9, 108), (0, 0, 45, 99), (1, 0, 45, 99), (0, 0, 18, 108), (0, 0, 63, 90),
    (1, 0, 63, 90)]
  have ok : ∀ i : Fin 151, 81 * i.val = 81 * (T[i.val]!).1 ^ 4 +
      (T[i.val]!).2.1 ^ 4 + (T[i.val]!).2.2.1 ^ 2 + (T[i.val]!).2.2.2 ^ 2 := by
    unfold T
    decide +kernel
  exact ⟨(T[n]!).1, (T[n]!).2.1, (T[n]!).2.2.1, (T[n]!).2.2.2, ok ⟨n, by omega⟩⟩

/-- The remaining entries in the proposed classical exception list A214891. -/
private lemma known {n : ℕ} (hn : n = 184 ∨ n = 519 ∨ n = 599 ∨ n = 4024) :
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨0, 2, 2, 122, by norm_num⟩
  · exact ⟨1, 1, 74, 191, by norm_num⟩
  · exact ⟨1, 1, 94, 199, by norm_num⟩
  · exact ⟨4, 2, 326, 446, by norm_num⟩

private lemma square_three (x : ℕ) :
    (3 ∣ x ∧ x ^ 2 % 3 = 0) ∨ (¬ 3 ∣ x ∧ x ^ 2 % 3 = 1) := by
  have h : ∀ i : Fin 3, (i.val = 0 ∧ i.val ^ 2 % 3 = 0) ∨
      (i.val ≠ 0 ∧ i.val ^ 2 % 3 = 1) := by decide
  rw [Nat.pow_mod]
  have := h ⟨x % 3, by omega⟩
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact this

private lemma divide_three {y z : ℕ} (h : 3 ∣ y ^ 2 + z ^ 2) :
    3 ∣ y ∧ 3 ∣ z := by
  have := square_three y
  have := square_three z
  omega

private lemma unscaled {n w x y z : ℕ}
    (h : 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2) (hx : 3 ∣ x) :
    ∃ w u y z : ℕ, n = w ^ 4 + u ^ 4 + y ^ 2 + z ^ 2 := by
  obtain ⟨u, rfl⟩ := hx
  rw [mul_pow 3 u] at h
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := divide_three (y := y) (z := z) (by omega)
  rw [mul_pow 3 a, mul_pow 3 b] at h
  obtain ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩ := divide_three (y := a) (z := b) (by omega)
  rw [mul_pow 3 c, mul_pow 3 d] at h
  exact ⟨w, u, c, d, by omega⟩

/-- Apply the valuation criterion to a specified squarefree kernel.
Compare Mathlib, Chris Hughes and Michael Stoll, NumberTheory/SumTwoSquares.lean,
the proof of Nat.eq_sq_add_sq_iff. -/
private lemma kernel_primes {a k : ℕ} (ha : 0 < a) (hs : Squarefree k)
    (h : ∃ y z : ℕ, a ^ 2 * k = y ^ 2 + z ^ 2) :
    ∀ p ∈ k.primeFactors, p = 2 ∨ p % 12 = 1 ∨ p % 12 = 5 := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hh : p % 4 ≠ 3 := by
    intro h3
    have hm : p ∈ (a ^ 2 * k).primeFactors :=
      Nat.primeFactors_mono (dvd_mul_left k (a ^ 2)) (mul_ne_zero (by positivity) hs.ne_zero) hp
    have he := Nat.eq_sq_add_sq_iff.mp h p hm h3
    have : Fact p.Prime := ⟨hpr⟩
    have hk : padicValNat p k = 1 := by
      rw [← Nat.factorization_def k hpr]
      exact le_antisymm (hs.natFactorization_le_one p)
        ((hpr.dvd_iff_one_le_factorization hs.ne_zero).mp hd)
    rw [padicValNat.mul (by positivity) hs.ne_zero, padicValNat.pow, hk,
      even_iff_two_dvd] at he
    omega
  have h23 : p = 2 ∨ ¬ 2 ∣ p := by
    by_cases h2 : 2 ∣ p
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2).symm
    · exact Or.inr h2
  have h3 : ¬ 3 ∣ p := by
    intro hd3
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpr).mp hd3
    omega
  omega

private lemma kernel_rep {a k : ℕ} (hs : Squarefree k)
    (hp : ∀ p ∈ k.primeFactors, p = 2 ∨ p % 12 = 1 ∨ p % 12 = 5) :
    ∃ y z : ℕ, a ^ 2 * k = y ^ 2 + z ^ 2 := by
  refine Nat.eq_sq_add_sq_iff_eq_sq_mul.mpr ⟨a, k, rfl, ?_⟩
  apply (ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three hs).mpr
  intro p h
  have := hp p h
  omega

private lemma fourth_sixteen (x : ℕ) :
    (x % 2 = 0 ∧ x ^ 4 % 16 = 0) ∨ (x % 2 = 1 ∧ x ^ 4 % 16 = 1) := by
  have h : ∀ i : Fin 16, (i.val % 2 = 0 ∧ i.val ^ 4 % 16 = 0) ∨
      (i.val % 2 = 1 ∧ i.val ^ 4 % 16 = 1) := by decide
  rw [Nat.pow_mod]
  have hi := h ⟨x % 16, by omega⟩
  dsimp only at hi
  omega

private lemma square_sixteen (x : ℕ) :
    (x % 4 = 0 ∧ x ^ 2 % 16 = 0) ∨ (x % 4 = 2 ∧ x ^ 2 % 16 = 4) ∨
    (x % 2 = 1 ∧ x ^ 2 % 16 = 1) ∨ (x % 2 = 1 ∧ x ^ 2 % 16 = 9) := by
  have h : ∀ i : Fin 16, (i.val % 4 = 0 ∧ i.val ^ 2 % 16 = 0) ∨
      (i.val % 4 = 2 ∧ i.val ^ 2 % 16 = 4) ∨ (i.val % 2 = 1 ∧ i.val ^ 2 % 16 = 1) ∨
      (i.val % 2 = 1 ∧ i.val ^ 2 % 16 = 9) := by decide
  rw [Nat.pow_mod]
  have hi := h ⟨x % 16, by omega⟩
  dsimp only at hi
  omega

private lemma square_sum_sixteen (y z : ℕ) :
    let m := (y ^ 2 + z ^ 2) % 16
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 13 := by
  have h : ∀ i j : Fin 16, let m := (i.val ^ 2 + j.val ^ 2) % 16
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 13 := by
      decide +kernel
  have hi := h ⟨y % 16, by omega⟩ ⟨z % 16, by omega⟩
  dsimp only at hi ⊢
  have e : (y ^ 2 + z ^ 2) % 16 = ((y % 16) ^ 2 + (z % 16) ^ 2) % 16 := by
    rw [Nat.add_mod, Nat.pow_mod y, Nat.pow_mod z, ← Nat.add_mod]
  rw [e]
  exact hi

private lemma kernel_three {n w x a k : ℕ}
    (h : 81 * n = 81 * w ^ 4 + x ^ 4 + a ^ 2 * k) (hx : ¬ 3 ∣ x) :
    k % 3 = 2 := by
  have h4 : x ^ 4 % 3 = 1 := by
    have hh : ∀ i : Fin 3, i.val ≠ 0 → i.val ^ 4 % 3 = 1 := by decide
    rw [Nat.pow_mod]
    exact hh ⟨x % 3, by omega⟩ (by dsimp; omega)
  have he : a ^ 2 * k % 3 = 2 := by omega
  rw [Nat.mul_mod] at he
  rcases square_three a with ha | ha <;> rw [ha.2] at he <;> omega

private lemma kernel_class {k : ℕ} (hk : k % 3 = 2) (hs : Squarefree k)
    (hp : ∀ p ∈ k.primeFactors, p = 2 ∨ p % 12 = 1 ∨ p % 12 = 5) :
    k % 12 = 2 ∨ k % 12 = 5 := by
  have h4 : ¬ 4 ∣ k := fun h => (by decide : ¬ IsUnit (2 : ℕ)) (hs (x := 2) h)
  obtain ⟨y, z, hyz⟩ := kernel_rep (a := 1) hs hp
  norm_num at hyz
  have := square_sum_sixteen y z
  dsimp only at this
  omega

private lemma prime_five {k : ℕ} (hk : k % 12 = 5) (hs : Squarefree k)
    (hp : ∀ p ∈ k.primeFactors, p = 2 ∨ p % 12 = 1 ∨ p % 12 = 5) :
    ∃ p ∈ k.primeFactors, p % 12 = 5 := by
  by_contra! h
  have he : (k : ZMod 3) = 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hpk
    have hh := hp p hpk
    have hd := Nat.dvd_of_mem_primeFactors hpk
    have hne : p ≠ 2 := fun e => by rw [e] at hd; omega
    have := h p hpk
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    omega
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq] at he
  omega

private lemma forced_kernel {a k : ℕ} (hc : k % 12 = 2 ∨ k % 12 = 5) :
    ((a ^ 2 * k % 16 = 5 ∨ a ^ 2 * k % 16 = 13) → a % 2 = 1 ∧ k % 24 = 5) ∧
    (a ^ 2 * k % 16 = 10 → a % 2 = 1 ∧ k % 48 = 26) ∧
    (a ^ 2 * k % 16 = 8 → a % 4 = 2 ∧ k % 12 = 2) := by
  have he := Nat.mul_mod (a ^ 2) k 16
  rcases square_sixteen a with h | h | h | h <;> rw [h.2] at he <;> omega

private lemma allowed {n w x m : ℕ} (h : 81 * n = 81 * w ^ 4 + x ^ 4 + m)
    (hs : ∃ y z : ℕ, m = y ^ 2 + z ^ 2) :
    n % 16 = (w % 2 + x % 2 + m % 16) % 16 ∧
    (m % 16 = 0 ∨ m % 16 = 1 ∨ m % 16 = 2 ∨ m % 16 = 4 ∨ m % 16 = 5 ∨
      m % 16 = 8 ∨ m % 16 = 9 ∨ m % 16 = 10 ∨ m % 16 = 13) := by
  constructor
  · have := fourth_sixteen w
    have := fourth_sixteen x
    omega
  · obtain ⟨y, z, rfl⟩ := hs
    exact square_sum_sixteen y z

private lemma forced {n w x a k : ℕ} (h : 81 * n = 81 * w ^ 4 + x ^ 4 + a ^ 2 * k)
    (hs : ∃ y z : ℕ, a ^ 2 * k = y ^ 2 + z ^ 2) (hc : k % 12 = 2 ∨ k % 12 = 5) :
    ((n % 16 = 7 ∨ n % 16 = 15) → w % 2 + x % 2 = 2 ∧ a % 2 = 1 ∧ k % 24 = 5) ∧
    (n % 16 = 8 → w % 2 + x % 2 = 0 ∧ a % 4 = 2 ∧ k % 12 = 2) ∧
    (n % 16 = 12 → w % 2 + x % 2 = 2 ∧ a % 2 = 1 ∧ k % 48 = 26) ∧
    (n % 16 = 13 → w % 2 + x % 2 = 0 ∧ a % 2 = 1 ∧ k % 24 = 5) ∧
    (n % 16 = 14 → w % 2 + x % 2 = 1 ∧ a % 2 = 1 ∧ k % 24 = 5) := by
  obtain ⟨he, hm⟩ := allowed h hs
  obtain ⟨h5, h10, h8⟩ := forced_kernel (a := a) hc
  refine ⟨fun hn => ⟨?_, h5 ?_⟩, fun hn => ⟨?_, h8 ?_⟩, fun hn => ⟨?_, h10 ?_⟩,
    fun hn => ⟨?_, h5 ?_⟩, fun hn => ⟨?_, h5 ?_⟩⟩ <;> clear h5 h10 h8 <;> omega

private lemma flexible {n w x m : ℕ} (h : 81 * n = 81 * w ^ 4 + x ^ 4 + m)
    (hs : ∃ y z : ℕ, m = y ^ 2 + z ^ 2) :
    ((n % 16 = 1 ∨ n % 16 = 5 ∨ n % 16 = 9) → w % 2 + x % 2 ≤ 1) ∧
    ((n % 16 = 3 ∨ n % 16 = 6 ∨ n % 16 = 11) → 1 ≤ w % 2 + x % 2) ∧
    (n % 16 = 4 → w % 2 = x % 2) := by
  obtain ⟨he, hm⟩ := allowed h hs
  omega

private lemma no_ordinary {n : ℕ} :
    (¬ ∃ w u y z : ℕ, n = w ^ 4 + u ^ 4 + y ^ 2 + z ^ 2) ↔
      ∀ w u : ℕ, w ^ 4 + u ^ 4 ≤ n →
      ∃ p ∈ (n - (w ^ 4 + u ^ 4)).primeFactors, p % 4 = 3 ∧
        Odd (padicValNat p (n - (w ^ 4 + u ^ 4))) := by
  constructor
  · intro hn w u hle
    by_contra! h
    obtain ⟨y, z, he⟩ := (Nat.eq_sq_add_sq_iff (n := n - (w ^ 4 + u ^ 4))).mpr
      (fun p hp hp3 => by simpa using h p hp hp3)
    exact hn ⟨w, u, y, z, by omega⟩
  · rintro h ⟨w, u, y, z, he⟩
    obtain ⟨p, hp, hp3, hodd⟩ := h w u (by omega)
    have hs : ∃ y z : ℕ, n - (w ^ 4 + u ^ 4) = y ^ 2 + z ^ 2 := ⟨y, z, by omega⟩
    exact Nat.not_even_iff_odd.mpr hodd (Nat.eq_sq_add_sq_iff.mp hs p hp hp3)

private lemma from_kernel {n w x a k : ℕ} (hs : Squarefree k)
    (he : 81 * n = 81 * w ^ 4 + x ^ 4 + a ^ 2 * k)
    (hp : ∀ p ∈ k.primeFactors, p = 2 ∨ p % 12 = 1 ∨ p % 12 = 5) :
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  obtain ⟨y, z, hyz⟩ := kernel_rep (a := a) hs hp
  exact ⟨w, x, y, z, by rw [he, hyz, ← add_assoc]⟩

/-- Residues forcing a unique number of odd fourth-power bases. -/
def H1 : Prop :=
  ∀ n : ℕ, 150 < n → (∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ n) →
  ¬ (n = 184 ∨ n = 519 ∨ n = 599 ∨ n = 4024) →
  (n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15) →
  (∀ w u : ℕ, w ^ 4 + u ^ 4 ≤ n →
      ∃ p ∈ (n - (w ^ 4 + u ^ 4)).primeFactors, p % 4 = 3 ∧
        Odd (padicValNat p (n - (w ^ 4 + u ^ 4)))) →
  ∃ w x a k : ℕ, ¬ 3 ∣ x ∧ 0 < a ∧ Squarefree k ∧
    81 * n = 81 * w ^ 4 + x ^ 4 + a ^ 2 * k ∧
    (∀ p ∈ k.primeFactors, p = 2 ∨ p % 12 = 1 ∨ p % 12 = 5) ∧
    (k % 12 = 2 ∨ (k % 12 = 5 ∧ ∃ p ∈ k.primeFactors, p % 12 = 5)) ∧
    ((n % 16 = 7 ∨ n % 16 = 15) → w % 2 + x % 2 = 2 ∧ a % 2 = 1 ∧ k % 24 = 5) ∧
    (n % 16 = 8 → w % 2 + x % 2 = 0 ∧ a % 4 = 2 ∧ k % 12 = 2) ∧
    (n % 16 = 12 → w % 2 + x % 2 = 2 ∧ a % 2 = 1 ∧ k % 48 = 26) ∧
    (n % 16 = 13 → w % 2 + x % 2 = 0 ∧ a % 2 = 1 ∧ k % 24 = 5) ∧
    (n % 16 = 14 → w % 2 + x % 2 = 1 ∧ a % 2 = 1 ∧ k % 24 = 5)

/-- Other residues, where several parity patterns survive. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → (∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ n) →
  ¬ (n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15) →
  (∀ w u : ℕ, w ^ 4 + u ^ 4 ≤ n →
      ∃ p ∈ (n - (w ^ 4 + u ^ 4)).primeFactors, p % 4 = 3 ∧
        Odd (padicValNat p (n - (w ^ 4 + u ^ 4)))) →
  ∃ w x a k : ℕ, ¬ 3 ∣ x ∧ 0 < a ∧ Squarefree k ∧
    81 * n = 81 * w ^ 4 + x ^ 4 + a ^ 2 * k ∧
    (∀ p ∈ k.primeFactors, p = 2 ∨ p % 12 = 1 ∨ p % 12 = 5) ∧
    (k % 12 = 2 ∨ (k % 12 = 5 ∧ ∃ p ∈ k.primeFactors, p % 12 = 5)) ∧
    ((n % 16 = 1 ∨ n % 16 = 5 ∨ n % 16 = 9) → w % 2 + x % 2 ≤ 1) ∧
    ((n % 16 = 3 ∨ n % 16 = 6 ∨ n % 16 = 11) → 1 ≤ w % 2 + x % 2) ∧
    (n % 16 = 4 → w % 2 = x % 2)

/-- Scaling by all fourth powers extends the reduction to every natural number. -/
theorem all_nat (h1 : H1) (h2 : H2) (n : ℕ) :
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  by_cases hs : n ≤ 150
  · exact small hs
  have hn : 150 < n := by omega
  by_cases hf : ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ n
  · obtain ⟨d, hd, m, rfl⟩ := hf
    have hm : 0 < m := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
    have hlt : m < d ^ 4 * m := lt_mul_of_one_lt_left hm (Nat.one_lt_pow (by decide) hd)
    obtain ⟨w, x, y, z, h⟩ := ih m hlt
    refine ⟨d * w, d * x, d ^ 2 * y, d ^ 2 * z, ?_⟩
    rw [show 81 * (d ^ 4 * m) = d ^ 4 * (81 * m) by ring, h]
    ring
  push Not at hf
  by_cases hk : n = 184 ∨ n = 519 ∨ n = 599 ∨ n = 4024
  · exact known hk
  by_cases ho : ∃ w u y z : ℕ, n = w ^ 4 + u ^ 4 + y ^ 2 + z ^ 2
  · obtain ⟨w, u, y, z, rfl⟩ := ho
    exact ⟨w, 3 * u, 9 * y, 9 * z, by ring⟩
  have hb := no_ordinary.mp ho
  by_cases hc : n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 12 ∨
      n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15
  · obtain ⟨w, x, a, k, _, _, hs, he, hp, _⟩ := h1 n hn hf hk hc hb
    exact from_kernel hs he hp
  · obtain ⟨w, x, a, k, _, _, hs, he, hp, _⟩ := h2 n hn hf hc hb
    exact from_kernel hs he hp

theorem main : H1 → H2 → OMA.R_mo_414791_R1.H2 := by
  intro h1 h2 n _ _
  exact all_nat h1 h2 n

private lemma extract {n : ℕ} (h : OMA.R_mo_414791_R1.H2) (hn : 150 < n)
    (hf : ∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ n)
    (ho : ¬ ∃ w u y z : ℕ, n = w ^ 4 + u ^ 4 + y ^ 2 + z ^ 2) :
    ∃ w x a k : ℕ, ¬ 3 ∣ x ∧ 0 < a ∧ Squarefree k ∧
    81 * n = 81 * w ^ 4 + x ^ 4 + a ^ 2 * k ∧
    (∀ p ∈ k.primeFactors, p = 2 ∨ p % 12 = 1 ∨ p % 12 = 5) ∧
    (k % 12 = 2 ∨ (k % 12 = 5 ∧ ∃ p ∈ k.primeFactors, p % 12 = 5)) := by
  obtain ⟨w, x, y, z, he⟩ := h n hn (hf 2 (by decide))
  have hx : ¬ 3 ∣ x := fun hd => ho (unscaled he hd)
  have ht : 0 < y ^ 2 + z ^ 2 := by
    by_contra! hle
    have hx4 : 3 ∣ x ^ 4 := by omega
    exact hx ((by decide : Nat.Prime 3).dvd_of_dvd_pow hx4)
  obtain ⟨k, a, _, ha, heq, hs⟩ := Nat.sq_mul_squarefree_of_pos ht
  have hp := kernel_primes ha hs ⟨y, z, heq⟩
  have hsum : 81 * n = 81 * w ^ 4 + x ^ 4 + a ^ 2 * k := by omega
  refine ⟨w, x, a, k, hx, ha, hs, hsum, hp, ?_⟩
  rcases kernel_class (kernel_three hsum hx) hs hp with h2 | h5
  · exact Or.inl h2
  · exact Or.inr ⟨h5, prime_five h5 hs hp⟩

theorem necessary : OMA.R_mo_414791_R1.H2 → H1 ∧ H2 := by
  intro h
  constructor
  · intro n hn hf _ _ hb
    obtain ⟨w, x, a, k, hx, ha, hs, he, hp, hc⟩ := extract h hn hf (no_ordinary.mpr hb)
    exact ⟨w, x, a, k, hx, ha, hs, he, hp, hc,
      forced he (kernel_rep hs hp) (hc.imp_right And.left)⟩
  · intro n hn hf _ hb
    obtain ⟨w, x, a, k, hx, ha, hs, he, hp, hc⟩ := extract h hn hf (no_ordinary.mpr hb)
    exact ⟨w, x, a, k, hx, ha, hs, he, hp, hc, flexible he (kernel_rep hs hp)⟩

end OMA.R_mo_414791_R1_H2_R1
