import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R3
import Mathlib

/-!
# Single-offset estimate for smooth windows, Erdős 396

Target from @NotoriousPyro, https://github.com/lefttosolve2/open-math-agents/pull/111832.

Let X = 4^m and u be a power of two with 256u^4 ≤ X ≤ 1024u^4.
Primes at most u² can affect only rows t < u^4. Above u² each prime
selects at most one residue class. We split these primes at u³. The two
intervals contribute at most (1/2 + o(1))X and (1/3 + o(1))X respectively.
The required estimate on the sum of log p / (p - 1) follows from Legendre's
formula and Chebyshev's bound for ψ.
-/

open Finset
open scoped Classical

private noncomputable def primeWeight (p : ℕ) : ℝ := Real.log p / (p - 1)

private theorem factorial_logs (n : ℕ) :
    ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * Real.log p =
      Real.log n.factorial := by
  have he : n.primesLE = n.factorial.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, n.factorial_ne_zero⟩,
      fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩⟩
  have hf : (∏ p ∈ n.primesLE, (p : ℝ) ^ n.factorial.factorization p) =
      (n.factorial : ℝ) := by
    rw [he]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero).symm
  have hn : ∀ p ∈ n.primesLE, (p : ℝ) ^ n.factorial.factorization p ≠ 0 := by
    intro p hp
    have := (Nat.prime_of_mem_primesLE hp).pos
    positivity
  have h := Real.log_prod hn
  rw [hf] at h
  simpa only [Real.log_pow] using h.symm

private theorem legendre_bounds {p n : ℕ} (h : p ∈ n.primesLE) :
    (n.factorial.factorization p : ℝ) * Real.log p ≤ n * primeWeight p ∧
    n * primeWeight p ≤ (n.factorial.factorization p : ℝ) * Real.log p +
      2 * ((Nat.log p n : ℝ) * Real.log p) := by
  obtain ⟨hpn, hp⟩ := Nat.mem_primesLE.mp h
  have hn := hp.pos.trans_le hpn
  have hl : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
  have hd : (p.digits n).sum ≤ (p - 1) * (2 * Nat.log p n) := by
    have hh := List.sum_le_card_nsmul (p.digits n) (p - 1) (fun d hd =>
      Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hd))
    rw [smul_eq_mul, Nat.length_digits _ _ hp.one_lt hn.ne', mul_comm] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (by omega))
  have he := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have hv : (p - 1) * n.factorial.factorization p ≤ n := he.trans_le (Nat.sub_le _ _)
  have hu : n ≤ (p - 1) * (n.factorial.factorization p + 2 * Nat.log p n) := by
    rw [mul_add]
    omega
  have hp0 : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hv' : (n.factorial.factorization p : ℝ) ≤ n / ((p : ℝ) - 1) := by
    apply (le_div_iff₀ hp0).2
    rw [mul_comm, ← Nat.cast_one, ← Nat.cast_sub hp.one_le]
    exact_mod_cast hv
  have hu' : n / ((p : ℝ) - 1) ≤ n.factorial.factorization p + 2 * (Nat.log p n : ℝ) := by
    apply (div_le_iff₀ hp0).2
    rw [mul_comm, ← Nat.cast_one, ← Nat.cast_sub hp.one_le]
    exact_mod_cast hu
  rw [show (n : ℝ) * primeWeight p = n / ((p : ℝ) - 1) * Real.log p by
    unfold primeWeight; ring]
  refine ⟨mul_le_mul_of_nonneg_right hv' (Real.log_natCast_nonneg p), ?_⟩
  exact (mul_le_mul_of_nonneg_right hu' (Real.log_natCast_nonneg p)).trans_eq (by ring)

/-- An elementary first Mertens estimate with the denominator p - 1. -/
private theorem primeWeight_bounds {n : ℕ} (hn : 0 < n) :
    Real.log n - 1 ≤ ∑ p ∈ n.primesLE, primeWeight p ∧
    ∑ p ∈ n.primesLE, primeWeight p ≤ Real.log n + 2 * (Real.log 4 + 4) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · apply le_of_mul_le_mul_left _ hn'
    have h := Real.log_le_log (by positivity)
      (Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h
    calc
      _ ≤ Real.log n.factorial := by linarith
      _ ≤ _ := by
        rw [← factorial_logs, mul_sum]
        exact sum_le_sum fun p hp => (legendre_bounds hp).1
  · apply le_of_mul_le_mul_left _ hn'
    have h := Real.log_le_log (show (0 : ℝ) < n.factorial by positivity)
      (show (n.factorial : ℝ) ≤ (n : ℝ) ^ n by exact_mod_cast n.factorial_le_pow)
    rw [Real.log_pow] at h
    rw [mul_sum]
    apply (sum_le_sum (fun p hp => (legendre_bounds hp).2)).trans
    rw [sum_add_distrib, factorial_logs, ← mul_sum, ← Chebyshev.psi_eq_sum_mul_log_prime]
    linarith only [h, Chebyshev.psi_le_const_mul_self hn'.le]

private def hits (M i X p : ℕ) : Finset ℕ :=
  (range X).filter (fun t => p ∣ M * (t + 1) - 1 - i)

private def rows (M i X a b : ℕ) : Finset ℕ :=
  (b.primesLE \ a.primesLE).biUnion (hits M i X)

/-- At most one hit per complete or partial block of length p. -/
private theorem count_hits {M i p : ℕ} (X : ℕ) (hi : i + 1 < M)
    (hp : p.Prime) (hM : M < p) :
    (hits M i X p).card ≤ X / p + 1 := by
  have hstep (s t : ℕ) (hs : s ∈ hits M i X p) (ht : t ∈ hits M i X p)
      (he : s / p = t / p) : s ≤ t := by
    have hd : p ∣ M * (s - t) := by
      have hh : M * (s - t) = (M * (s + 1) - 1 - i) - (M * (t + 1) - 1 - i) := by
        rw [Nat.mul_sub, Nat.mul_succ, Nat.mul_succ]
        omega
      rw [hh]
      exact Nat.dvd_sub (mem_filter.mp hs).2 (mem_filter.mp ht).2
    have hh := (hp.dvd_mul.mp hd).resolve_left
      (fun h => hM.not_ge (Nat.le_of_dvd (by omega) h))
    by_contra! h
    have h1 := Nat.mod_add_div s p
    have h2 := Nat.mod_add_div t p
    have h3 := Nat.mod_lt s hp.pos
    rw [he] at h1
    have h4 := Nat.le_of_dvd (show 0 < s - t by omega) hh
    omega
  apply le_trans _ (card_range (X / p + 1)).le
  refine card_le_card_of_injOn (fun t => t / p) ?_ ?_
  · intro t ht
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le))
  · intro s hs t ht he
    exact le_antisymm (hstep s t hs ht he) (hstep t s ht hs he.symm)

private theorem weighted_hits {M i p : ℕ} (X : ℕ) (hi : i + 1 < M)
    (hp : p.Prime) (hM : M < p) :
    Real.log p * (hits M i X p).card ≤ X * primeWeight p + Real.log p := by
  have hp0 : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hc : ((hits M i X p).card : ℝ) ≤ X / ((p : ℝ) - 1) + 1 := by
    calc
      _ ≤ ((X / p : ℕ) : ℝ) + 1 := by exact_mod_cast count_hits X hi hp hM
      _ ≤ X / (p : ℝ) + 1 := add_le_add_left Nat.cast_div_le _
      _ ≤ _ := by gcongr; linarith
  apply (mul_le_mul_of_nonneg_left hc (Real.log_natCast_nonneg p)).trans_eq
  unfold primeWeight
  ring

/-- Sum over a < p ≤ b. The main term comes from log b - log a, and the
rounding errors are bounded by Chebyshev's theta function at b. -/
private theorem rows_bound {M i a b : ℕ} (X : ℕ) (hi : i + 1 < M)
    (hM : M ≤ a) (hab : a ≤ b) :
    Real.log a * (rows M i X a b).card ≤
      X * (Real.log b - Real.log a + 2 * (Real.log 4 + 4) + 1) + Real.log 4 * b := by
  have ha : 0 < a := by omega
  have hsub : a.primesLE ⊆ b.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hab, Nat.prime_of_mem_primesLE hp⟩
  have hw : (∑ p ∈ b.primesLE \ a.primesLE, primeWeight p) ≤
      Real.log b - Real.log a + 2 * (Real.log 4 + 4) + 1 := by
    rw [sum_sdiff_eq_sub hsub]
    linarith only [(primeWeight_bounds ha).1, (primeWeight_bounds (ha.trans_le hab)).2]
  have ht : (∑ p ∈ b.primesLE \ a.primesLE, Real.log p) ≤ Real.log 4 * b := by
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg b))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => Real.log_natCast_nonneg p)
  calc
    _ ≤ Real.log a * (∑ p ∈ b.primesLE \ a.primesLE, ((hits M i X p).card : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg a)
      exact_mod_cast (card_biUnion_le (s := b.primesLE \ a.primesLE) (t := hits M i X))
    _ ≤ ∑ p ∈ b.primesLE \ a.primesLE, (X * primeWeight p + Real.log p) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hb, hna⟩ := mem_sdiff.mp hp
      have hpr := Nat.prime_of_mem_primesLE hb
      have hap : a < p := lt_of_not_ge (fun h => hna (Nat.mem_primesLE.mpr ⟨h, hpr⟩))
      apply le_trans _ (weighted_hits X hi hpr (hM.trans_lt hap))
      exact mul_le_mul_of_nonneg_right
        (Real.log_le_log (by positivity) (by exact_mod_cast hap.le)) (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg X)) ht

private noncomputable def errorTerm (M : ℕ) : ℝ :=
  Real.log (1024 * (M : ℝ)) + 2 * (Real.log 4 + 4) + 1 + Real.log 4 * M

private theorem interval_bound {M i X u b j : ℕ} (hi : i + 1 < M)
    (hu : 1 < u) (hM : M ≤ u) (hj : 0 < j) (hab : u ^ j ≤ b)
    (hb : b ≤ 1024 * M * u ^ (j + 1)) (hX : b ≤ M * X)
    (he : 100 * errorTerm M ≤ Real.log u) :
    100 * j * (rows M i X (u ^ j) b).card ≤ 101 * X := by
  have hm : 0 < M := by omega
  have hu0 : 0 < u := by omega
  have hb0 : 0 < b := (pow_pos hu0 j).trans_le hab
  have hl := Real.log_le_log (show (0 : ℝ) < b by positivity)
    (show (b : ℝ) ≤ 1024 * M * (u : ℝ) ^ (j + 1) by exact_mod_cast hb)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast at hl
  have hr := rows_bound X hi (hM.trans (Nat.le_self_pow hj.ne' _)) hab
  rw [Nat.cast_pow, Real.log_pow] at hr
  have ht := mul_le_mul_of_nonneg_left (show (b : ℝ) ≤ M * (X : ℝ) by exact_mod_cast hX)
    (show 0 ≤ Real.log 4 by exact Real.log_nonneg (by norm_num))
  have hs : (100 : ℝ) * j * (rows M i X (u ^ j) b).card ≤ 101 * (X : ℝ) := by
    apply le_of_mul_le_mul_left _ (Real.log_pos (by exact_mod_cast hu : (1 : ℝ) < u))
    unfold errorTerm at he
    linarith only [hr, ht, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg X),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg X)]
  exact_mod_cast hs

private theorem scale_exists (M : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ u : ℕ, 1 < u ∧ M ≤ u ∧ 100 * errorTerm M ≤ Real.log u ∧
      256 * u ^ 4 ≤ 4 ^ m ∧ 4 ^ m ≤ 1024 * u ^ 4 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt (100 * errorTerm M / Real.log 2)
  refine ⟨2 * (B + M + 3), ?_⟩
  intro m hm
  let a := m / 2 - 2
  have ha : B + M + 1 ≤ a := by dsimp [a]; omega
  refine ⟨2 ^ a, Nat.one_lt_pow (by omega) (by decide), ?_, ?_, ?_, ?_⟩
  · exact (show M ≤ a by omega).trans Nat.lt_two_pow_self.le
  · rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact ((div_lt_iff₀ hl).mp hB).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show B ≤ a by omega)) hl.le)
  · rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_add,
      show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  · rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_mul, ← pow_add,
      show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)

private theorem count_rows {X M i u : ℕ} (hi : i + 1 < M) (hu : 1 < u) (hM : M ≤ u)
    (he : 100 * errorTerm M ≤ Real.log u) (hl : 256 * u ^ 4 ≤ X) (hh : X ≤ 1024 * u ^ 4) :
    8 * ((range X).filter fun t => ∃ p : ℕ, p.Prime ∧ p ∣ M * (t + 1) - 1 - i ∧
      2 * (M * (t + 1) - 1) < p ^ 2).card ≤ 7 * X := by
  have hm : 0 < M := by omega
  have hu0 : 0 < u := by omega
  have hu23 : u ^ 2 ≤ u ^ 3 := Nat.pow_le_pow_right hu0 (by decide)
  have hu34 : u ^ 3 ≤ u ^ 4 := Nat.pow_le_pow_right hu0 (by decide)
  have h3 : u ^ 3 ≤ M * X := (show u ^ 3 ≤ X by omega).trans (Nat.le_mul_of_pos_left X hm)
  have h3' : u ^ 3 ≤ 1024 * M * u ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : M * X ≤ 1024 * M * u ^ 4 := by
    calc
      _ ≤ M * (1024 * u ^ 4) := Nat.mul_le_mul_left M hh
      _ = _ := by ring
  have hfirst := interval_bound hi hu hM (by decide : 0 < 2) hu23 h3' h3 he
  have hsecond := interval_bound hi hu hM (by decide : 0 < 3) h3 h4 (le_refl _) he
  let T := (range X).filter fun t => ∃ p : ℕ, p.Prime ∧ p ∣ M * (t + 1) - 1 - i ∧
    2 * (M * (t + 1) - 1) < p ^ 2
  let S := rows M i X (u ^ 2) (u ^ 3)
  let R := rows M i X (u ^ 3) (M * X)
  have hsub : T ⊆ range (u ^ 4) ∪ S ∪ R := by
    intro t ht
    obtain ⟨ht, p, hp, hd, hs⟩ := mem_filter.mp ht
    have ht1 := mem_range.mp ht
    have hpos : 0 < M * (t + 1) - 1 - i := by
      rw [Nat.mul_succ]
      omega
    have htop : p ≤ M * X := (Nat.le_of_dvd hpos hd).trans
      ((show M * (t + 1) - 1 - i ≤ M * (t + 1) by omega).trans (Nat.mul_le_mul_left M ht1))
    have ht' : t ∈ hits M i X p := mem_filter.mpr ⟨ht, hd⟩
    by_cases h2 : p ≤ u ^ 2
    · have hsmall : p ^ 2 ≤ u ^ 4 := (Nat.pow_le_pow_left h2 2).trans_eq (by ring)
      have := Nat.le_mul_of_pos_left (t + 1) hm
      exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    by_cases hmid : p ≤ u ^ 3
    · apply mem_union_left
      apply mem_union_right
      exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hmid, hp⟩,
        fun h => h2 (Nat.le_of_mem_primesLE h)⟩, ht'⟩
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨htop, hp⟩,
        fun h => hmid (Nat.le_of_mem_primesLE h)⟩, ht'⟩
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hsmall := card_union_le (range (u ^ 4)) S
  rw [card_range] at hsmall
  change 100 * 2 * S.card ≤ 101 * X at hfirst
  change 100 * 3 * R.card ≤ 101 * X at hsecond
  change 8 * T.card ≤ 7 * X
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R3.H1 := by
  intro k M hk
  obtain ⟨m₀, h⟩ := scale_exists M
  refine ⟨m₀, ?_⟩
  intro m hm i hi
  obtain ⟨u, hu, hM, he, hl, hh⟩ := h m hm
  exact count_rows (by omega : i + 1 < M) hu hM he hl hh
