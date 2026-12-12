import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# A uniform small-prime estimate for eighteen consecutive integers

This proves H1 of @Satoshi-Kusumoto's reduction
https://github.com/lefttosolve2/open-math-agents/pull/150607 with K = 144.

When p^(j+1) ≤ N < p^(j+2), every admissible t/p has j restricted digits.
Each digit has at most 2p/3 choices. Multiplying the resulting estimate by
log N costs a factor of (j+2) log p. The sequence (j+2)(2/3)^j decreases,
so we can replace j by u-1. Summing with the factorial of the largest
eligible prime recovers the factor u lost in this replacement.

The factorial lemmas below are adapted from our related proof of a different
small-prime estimate, https://github.com/lefttosolve2/open-math-agents/pull/273901.
-/

open Finset
open scoped Classical

/-- Deleting the units digit preserves the restrictions one level lower. -/
private theorem low_digits {p : ℕ} (hp : 0 < p) (L j : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ L * ((p + 1) / 2) ^ j ∧
      ∀ q < L * p ^ j, (∀ r : ℕ, 1 ≤ r → r ≤ j → 2 * (q % p ^ r) < p ^ r) → q ∈ S := by
  induction j with
  | zero =>
    refine ⟨range L, by simp, ?_⟩
    intro q hq _
    simpa using hq
  | succ j ih =>
    obtain ⟨S, hS, hmem⟩ := ih
    refine ⟨(S ×ˢ range ((p + 1) / 2)).image (fun x => p * x.1 + x.2), ?_, ?_⟩
    · apply card_image_le.trans
      rw [card_product, card_range, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hS
    intro q hq hr
    refine mem_image.mpr ⟨(q / p, q % p), mem_product.mpr ⟨hmem _ ?_ ?_, mem_range.mpr ?_⟩,
      Nat.div_add_mod q p⟩
    · rw [pow_succ, ← mul_assoc] at hq
      exact (Nat.div_lt_iff_lt_mul hp).2 hq
    · intro r hr0 hrj
      rw [← Nat.mod_mul_right_div_self]
      have h := hr (r + 1) (by omega) (by omega)
      rw [pow_succ'] at h
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
      calc
        _ = 2 * (p * (q % (p * p ^ r) / p)) := by ring
        _ ≤ 2 * (q % (p * p ^ r)) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ < _ := h
    · have h := hr 1 le_rfl (by omega)
      rw [pow_one] at h
      omega

private noncomputable def badRows (p N : ℕ) : Finset ℕ :=
  (range N).filter fun m => m + 9 < N ∧ ∃ t ∈ Icc (m - 8) (m + 9), p ∣ t ∧
    ∀ r : ℕ, 1 ≤ r → p ^ (r + 1) ≤ N → 2 * ((t / p) % p ^ r) < p ^ r

private theorem rows_count {p N j L : ℕ} (hp : p.Prime) (hlo : p ^ (j + 1) ≤ N)
    (hN : N ≤ L * p ^ (j + 1)) :
    (badRows p N).card ≤ 18 * (L * ((p + 1) / 2) ^ j) := by
  obtain ⟨S, hS, hmem⟩ := low_digits hp.pos L j
  let F (q : ℕ) := Icc (p * q - 9) (p * q + 8)
  have hsub : badRows p N ⊆ S.biUnion F := by
    intro m hm
    simp only [badRows, mem_filter] at hm
    obtain ⟨_, hm', t, ht, hd, hr⟩ := hm
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
    refine mem_biUnion.mpr ⟨t / p, hmem _ ?_ ?_, ?_⟩
    · apply (Nat.div_lt_iff_lt_mul hp.pos).2
      rw [mul_assoc, ← pow_succ]
      exact (ht2.trans_lt hm').trans_le hN
    · intro r hr0 hrj
      exact hr r hr0 ((Nat.pow_le_pow_right hp.pos (by omega : r + 1 ≤ j + 1)).trans hlo)
    · unfold F
      rw [Nat.mul_div_cancel' hd, mem_Icc]
      omega
  calc
    _ ≤ ∑ q ∈ S, (F q).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _q ∈ S, 18 := by
      refine sum_le_sum fun q _ => ?_
      unfold F
      rw [Nat.card_Icc]
      omega
    _ = 18 * S.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hS

private theorem local_bound {p N j : ℕ} (hp : p.Prime)
    (hlo : p ^ (j + 1) ≤ N) :
    ((badRows p N).card : ℝ) * p ≤ 36 * N * (2 / 3 : ℝ) ^ j := by
  let L := N / p ^ (j + 1) + 1
  have hn : N ≤ L * p ^ (j + 1) :=
    ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).1 (Nat.lt_succ_self _)).le
  have hu : L * p ^ (j + 1) ≤ 2 * N := by
    unfold L
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self N (p ^ (j + 1))
    omega
  have hc : (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 / 3 * p := by
    have h : (3 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * p := by
      have := hp.two_le
      exact_mod_cast (show 3 * ((p + 1) / 2) ≤ 2 * p by omega)
    linarith
  have hL : (L : ℝ) * p ^ (j + 1) ≤ 2 * N := by exact_mod_cast hu
  calc
    _ ≤ (18 * (L * (((p + 1) / 2 : ℕ) : ℝ) ^ j)) * p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast rows_count hp hlo hn) (by positivity)
    _ ≤ (18 * (L * (2 / 3 * p : ℝ) ^ j)) * p := by gcongr
    _ = 18 * ((L : ℝ) * p ^ (j + 1)) * (2 / 3 : ℝ) ^ j := by ring
    _ ≤ 18 * (2 * N) * (2 / 3 : ℝ) ^ j := by gcongr
    _ = _ := by ring

private theorem factorial_order_mono {p m n : ℕ} (hmn : m ≤ n) :
    m.factorial.factorization p ≤ n.factorial.factorization p :=
  (Nat.factorization_le_iff_dvd m.factorial_ne_zero n.factorial_ne_zero).2
    (Nat.factorial_dvd_factorial hmn) p

private theorem order_factorial_bound {p X : ℕ} (hp : p.Prime) (hx : p ≤ X) :
    (X : ℝ) ≤ 2 * (X.factorial.factorization p : ℝ) * p := by
  have h := factorial_order_mono (p := p) (Nat.mul_div_le X p)
  rw [Nat.factorization_factorial_mul hp] at h
  have hq : X / p ≤ X.factorial.factorization p := by omega
  have ht := Nat.mul_le_mul_right p hq
  have h1 : 1 ≤ X / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa using hx)
  have h2 := Nat.mul_le_mul_right p h1
  have h3 := Nat.mod_add_div X p
  have h4 := Nat.mod_lt X hp.pos
  rw [mul_comm p] at h3
  have hh : X ≤ 2 * X.factorial.factorization p * p := by
    rw [mul_assoc]
    simp only [one_mul] at h2
    omega
  exact_mod_cast hh

/-- All the local weights together are at most log(X!), hence at most X log X. -/
private theorem factorial_budget {X : ℕ} {S : Finset ℕ}
    (hs : S ⊆ X.factorial.primeFactors) :
    (∑ p ∈ S, (X.factorial.factorization p : ℝ) * Real.log p) ≤ X * Real.log X := by
  have hf : (∏ p ∈ X.factorial.primeFactors,
      (p : ℝ) ^ X.factorial.factorization p) = (X.factorial : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization X.factorial_ne_zero).symm
  have hn : ∀ p ∈ X.factorial.primeFactors, (p : ℝ) ^ X.factorial.factorization p ≠ 0 := by
    intro p hp
    have hp0 := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  calc
    _ ≤ ∑ p ∈ X.factorial.primeFactors, (X.factorial.factorization p : ℝ) * Real.log p := by
      refine sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    _ = Real.log X.factorial := by
      have h := Real.log_prod hn
      rw [hf] at h
      simpa only [Real.log_pow] using h.symm
    _ ≤ Real.log ((X : ℝ) ^ X) :=
      Real.log_le_log (by positivity) (by exact_mod_cast X.factorial_le_pow)
    _ = _ := Real.log_pow _ _


/-- Only use primes up to the largest one satisfying p^u ≤ N. -/
private theorem prime_sum_le {M : ℕ} {S : Finset ℕ} (hM : 0 < M)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ M) :
    (∑ p ∈ S, Real.log p / p) ≤ 2 * Real.log M := by
  have hsub : S ⊆ M.factorial.primeFactors := by
    intro p hp
    obtain ⟨h, hm⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨h, Nat.dvd_factorial h.pos hm, M.factorial_ne_zero⟩
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < M by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2 * ((M.factorial.factorization p : ℝ) * Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h, hm⟩ := hs p hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast h.pos
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hp0).2
      exact (mul_le_mul_of_nonneg_right (order_factorial_bound h hm)
        (Real.log_natCast_nonneg p)).trans_eq (by ring)
    _ = 2 * (∑ p ∈ S, (M.factorial.factorization p : ℝ) * Real.log p) := by rw [mul_sum]
    _ ≤ 2 * (M * Real.log M) := mul_le_mul_of_nonneg_left (factorial_budget hsub) (by norm_num)
    _ = _ := by ring

private theorem decay_antitone :
    Antitone (fun j : ℕ => (j + 2 : ℝ) * (2 / 3 : ℝ) ^ j) := by
  apply antitone_nat_of_succ_le
  intro j
  simp only [Nat.cast_succ, pow_succ]
  rw [← mul_assoc, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [(show (0 : ℝ) ≤ j by positivity)]

private theorem weighted_bound {u p N : ℕ} (hu : 2 ≤ u) (hp : p.Prime) (hpu : p ^ u ≤ N) :
    Real.log N * (badRows p N).card ≤
      72 * N * (2 / 3 : ℝ) ^ (u - 1) * u * (Real.log p / p) := by
  have hn := (pow_pos hp.pos u).trans_le hpu
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl := Nat.le_log_of_pow_le hp.one_lt hpu
  let j := Nat.log p N - 1
  have he : Nat.log p N = j + 1 := by dsimp [j]; omega
  have hlo := Nat.pow_log_le_self p hn.ne'
  have hhi := Nat.lt_pow_succ_log_self hp.one_lt N
  rw [he] at hlo hhi
  have hlog : Real.log N ≤ (j + 2 : ℝ) * Real.log p := by
    have hh := Real.log_le_log (show (0 : ℝ) < N by positivity)
      (show (N : ℝ) ≤ (p : ℝ) ^ (j + 2) by exact_mod_cast hhi.le)
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hm : (j + 2 : ℝ) * (2 / 3 : ℝ) ^ j ≤ 2 * u * (2 / 3 : ℝ) ^ (u - 1) := by
    apply (decay_antitone (show u - 1 ≤ j by omega)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show u - 1 + 2 ≤ 2 * u by omega)
  have hc := local_bound hp hlo
  have hlp := Real.log_natCast_nonneg p
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hp0).2
  calc
    _ = Real.log N * (((badRows p N).card : ℝ) * p) := by ring
    _ ≤ ((j + 2 : ℝ) * Real.log p) * (36 * N * (2 / 3 : ℝ) ^ j) :=
      mul_le_mul hlog hc (mul_nonneg (Nat.cast_nonneg _) hp0.le)
        (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) hlp)
    _ = (36 * N * Real.log p) * ((j + 2 : ℝ) * (2 / 3 : ℝ) ^ j) := by ring
    _ ≤ (36 * N * Real.log p) * (2 * u * (2 / 3 : ℝ) ^ (u - 1)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2.H1 := by
  refine ⟨144, ?_⟩
  intro u hu N B hB
  rcases B.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨m, hm⟩ := h
  have hn : 1 < N := by
    obtain ⟨_, hm1, hm2, _⟩ := hB m hm
    omega
  let S := (range (N + 1)).filter (fun p => p.Prime ∧ p ^ u ≤ N)
  have hsub : B ⊆ S.biUnion (fun p => badRows p N) := by
    intro x hx
    obtain ⟨hx', _, hx9, t, ht, p, hp, _, hpu, hd, hr⟩ := hB x hx
    have hpN := (Nat.le_self_pow (by omega : u ≠ 0) p).trans hpu
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpu⟩, ?_⟩
    simp only [badRows, mem_filter]
    exact ⟨hx', hx9, t, ht, hd, hr⟩
  have hs : S.Nonempty := by
    obtain ⟨p, hp, _⟩ := mem_biUnion.mp (hsub hm)
    exact ⟨p, hp⟩
  let M := S.max' hs
  have hmax : M ∈ S := S.max'_mem hs
  have hM := (mem_filter.mp hmax).2
  have hsum : (∑ p ∈ S, Real.log p / p) ≤ 2 * Real.log M :=
    prime_sum_le hM.1.pos (fun p hp => ⟨(mem_filter.mp hp).2.1, S.le_max' p hp⟩)
  have hlog : (u : ℝ) * Real.log M ≤ Real.log N := by
    have hpos := hM.1.pos
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hM.2)
  have hNlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  have hc : (B.card : ℝ) ≤ 144 * N * (2 / 3 : ℝ) ^ (u - 1) := by
    apply le_of_mul_le_mul_left _ hNlog
    calc
      _ ≤ Real.log N * (∑ p ∈ S, ((badRows p N).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hNlog.le
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ S, 72 * N * (2 / 3 : ℝ) ^ (u - 1) * u * (Real.log p / p) := by
        rw [mul_sum]
        exact sum_le_sum fun p hp =>
          weighted_bound hu (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
      _ ≤ 72 * N * (2 / 3 : ℝ) ^ (u - 1) * u * (2 * Real.log M) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 144 * N * (2 / 3 : ℝ) ^ (u - 1) * (u * Real.log M) := by ring
      _ ≤ 144 * N * (2 / 3 : ℝ) ^ (u - 1) * Real.log N := by gcongr
      _ = _ := by ring
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hc
  have hout : (3 : ℝ) ^ (u - 1) * B.card ≤ 144 * 2 ^ (u - 1) * (N : ℝ) := by
    linarith only [hc]
  exact_mod_cast hout
