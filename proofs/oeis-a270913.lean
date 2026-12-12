import OMAStatements.S_oeis_a270913
import Mathlib

-- Earlier proof by @Volkopat (#14671), later revised by @hafidh561 (#42699).
-- Statement by @Volkopat (#12243), conjecture by Peter Bala.
-- https://github.com/lefttosolve2/open-math-agents/blob/b273f86e39841457267b841f48beae73b1eb0004/proofs/oeis-a270913.lean

open PowerSeries Finset

-- Differentiating a p-th power gives the missing factor p at every degree strictly
-- between 0 and p, since its index is then prime to p.
private lemma dvd_coeff_power {p : ℕ} (hp : p.Prime) (F : PowerSeries ℤ)
    (n : ℕ) (hn : 0 < n) (hlt : n < p) : (p : ℤ) ∣ coeff n (F ^ p) := by
  obtain _ | n := n
  · omega
  have h := coeff_derivative (F ^ p) n
  rw [derivative_pow, mul_assoc, ← map_natCast (C (R := ℤ)) p, coeff_C_mul,
    ← Nat.cast_succ] at h
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ⟨_, h.symm⟩).resolve_right
    (by exact_mod_cast Nat.not_dvd_of_pos_of_lt hn hlt)

-- Thus [X^p]F^p is additive modulo p² under multiplication of series with constant term 1.
private lemma additive {p : ℕ} (hp : p.Prime) (F G : PowerSeries ℤ)
    (hf : constantCoeff F = 1) (hg : constantCoeff G = 1) :
    (p : ℤ) ^ 2 ∣ coeff p ((F * G) ^ p) - (coeff p (F ^ p) + coeff p (G ^ p)) := by
  have h : (p : ℤ) ^ 2 ∣ coeff p ((F ^ p - 1) * (G ^ p - 1)) := by
    rw [coeff_mul]
    refine dvd_sum fun ⟨i, j⟩ hij => ?_
    have hij' : i + j = p := mem_antidiagonal.mp hij
    by_cases hi : i = 0
    · simp [hi, coeff_zero_eq_constantCoeff, hf]
    by_cases hj : j = 0
    · simp [hj, coeff_zero_eq_constantCoeff, hg]
    simp only [map_sub, coeff_one, if_neg hi, if_neg hj, sub_zero, pow_two]
    exact mul_dvd_mul (dvd_coeff_power hp F i (by omega) (by omega))
      (dvd_coeff_power hp G j (by omega) (by omega))
  rw [sub_mul, mul_sub, mul_one, one_mul, map_sub, map_sub, map_sub, coeff_one,
    if_neg hp.ne_zero, sub_zero, sub_sub] at h
  rwa [mul_pow]

theorem OMA.solution : type_of% @OMA.S_oeis_a270913.main := by
  intro p hp
  let F (k : ℕ) : PowerSeries ℤ := 1 + X ^ k
  have h (s : Finset ℕ) (hs : s ⊆ Icc 1 p) :
      (p : ℤ) ^ 2 ∣ coeff p ((∏ k ∈ s, F k) ^ p) - ∑ k ∈ s, coeff p ((F k) ^ p) := by
    induction s using Finset.induction_on with
    | empty => simp [coeff_one, hp.ne_zero]
    | @insert k s hk ih =>
      have h1 (i : ℕ) (hi : i ∈ Icc 1 p) : constantCoeff (F i) = 1 := by
        simp [F, zero_pow (Nat.ne_of_gt (mem_Icc.mp hi).1)]
      rw [prod_insert hk, sum_insert hk]
      have hsub := (insert_subset_iff.mp hs).2
      have ha := additive hp (F k) (∏ i ∈ s, F i) (h1 k (hs (mem_insert_self ..)))
        (by rw [map_prod]; exact prod_eq_one fun i hi => h1 i (hsub hi))
      rw [← sub_sub, ← sub_add_sub_cancel _ (coeff p ((∏ i ∈ s, F i) ^ p)) _, sub_sub]
      exact dvd_add ha (ih hsub)
  have single (k : ℕ) (hk : k ∈ Icc 1 p) :
      coeff p ((F k) ^ p) = (if k = p then (p : ℤ) else 0) + (if k = 1 then 1 else 0) := by
    have hk0 := Nat.ne_of_gt (mem_Icc.mp hk).1
    have he : (F k) ^ p = expand k hk0 (((1 + Polynomial.X : Polynomial ℤ) ^ p).toPowerSeries) := by
      simp [F]
    rw [he, coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    by_cases hd : k ∣ p
    · rcases hp.eq_one_or_self_of_dvd k hd with rfl | rfl <;>
        simp [hp.ne_one, Ne.symm hp.ne_one, Nat.div_self hp.pos]
    · simp [hd, show k ≠ 1 by rintro rfl; exact hd (one_dvd _),
        show k ≠ p by rintro rfl; exact hd dvd_rfl]
  have hall := h _ (Subset.rfl : Icc 1 p ⊆ Icc 1 p)
  rw [sum_congr rfl single, sum_add_distrib] at hall
  unfold OMA.S_oeis_a270913.a
  rw [prod_pow]
  simpa [F, hp.one_le] using hall
