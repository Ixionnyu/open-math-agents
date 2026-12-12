import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1
import Mathlib

/-!
Small-prime exceptional valuations for Erdős 396. The target H2 is due to
Satoshi-Kusumoto, https://github.com/lefttosolve2/open-math-agents/pull/160248.

Writing c(q) = v_p(binomial(2q,q)), appending a digit in the upper half
raises c by at least one. We sum (2/3)^c(q) and (3/2)^(v_p(q)-c(q)) over
complete digit blocks. If m = p*q is exceptional, the second weight at q
is at least one. This saves a factor p in the count for a fixed prime.
The prime factorization of X! bounds the sum over all relevant primes.
-/

open Finset Filter
open scoped Classical Topology

private theorem factorial_order_mono {p m n : ℕ} (hmn : m ≤ n) :
    m.factorial.factorization p ≤ n.factorial.factorization p :=
  (Nat.factorization_le_iff_dvd m.factorial_ne_zero n.factorial_ne_zero).2
    (Nat.factorial_dvd_factorial hmn) p

private theorem factorial_order_digit {p q i : ℕ} (hp : p.Prime) (hi : i < p) :
    (p * q + i).factorial.factorization p = q.factorial.factorization p + q := by
  induction i with
  | zero => simpa using Nat.factorization_factorial_mul (n := q) hp
  | succ i ih =>
    have hd : ¬ p ∣ p * q + i + 1 := by
      apply Nat.not_dvd_of_lt_of_lt_mul_succ (k := q)
      · omega
      · rw [Nat.mul_succ]
        omega
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorization_mul (by omega)
      (Nat.factorial_ne_zero _), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hd,
      zero_add, ih (by omega)]

private theorem central_order_factorial (p n : ℕ) :
    (Nat.centralBinom n).factorization p + 2 * n.factorial.factorization p =
      (2 * n).factorial.factorization p := by
  have he : Nat.centralBinom n * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa only [show 2 * n - n = n by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [← he, Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_pos _).ne' (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.centralBinom_pos _).ne' (Nat.factorial_ne_zero _)]
  simp only [Finsupp.add_apply]
  omega

/-- Appending a digit preserves all old carries and forces at least one new
carry when the digit is in the upper half. -/
private theorem central_order_digit {p q i : ℕ} (hp : p.Prime) (hi : i < p) :
    (Nat.centralBinom q).factorization p + (if 2 * i < p then 0 else 1) ≤
      (Nat.centralBinom (p * q + i)).factorization p := by
  have ha := central_order_factorial p q
  have hb := central_order_factorial p (p * q + i)
  rw [factorial_order_digit hp hi] at hb
  split_ifs with h
  · have hl := factorial_order_mono (p := p)
      (show p * (2 * q) ≤ 2 * (p * q + i) by nlinarith)
    rw [Nat.factorization_factorial_mul hp] at hl
    omega
  · have hl := factorial_order_mono (p := p)
      (show p * (2 * q + 1) ≤ 2 * (p * q + i) by nlinarith)
    rw [Nat.factorization_factorial_mul_succ hp, Nat.factorization_factorial_mul hp] at hl
    omega

private theorem multiple_order {p q : ℕ} (hp : p.Prime) :
    (p * q).factorization p ≤ 1 + q.factorization p := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [Nat.factorization_mul hp.ne_zero hq, Finsupp.add_apply, hp.factorization_self]

private noncomputable def decay (p n : ℕ) : ℝ :=
  (2 / 3 : ℝ) ^ (Nat.centralBinom n).factorization p

private noncomputable def tilt (p n : ℕ) : ℝ :=
  (3 / 2 : ℝ) ^ n.factorization p * decay p n

private theorem decay_block {p : ℕ} (hp : p.Prime) (q : ℕ) :
    ∑ i ∈ range p, decay p (p * q + i) ≤ (8 / 9 * p) * decay p q := by
  have ht := hp.two_le
  have hf : (range p).filter (fun i => 2 * i < p) = range ((p + 1) / 2) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hcount : 3 * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * p := by
    exact_mod_cast (show 3 * ((p + 1) / 2) ≤ 2 * p by omega)
  calc
    _ ≤ ∑ i ∈ range p, (2 / 3 * decay p q +
        if 2 * i < p then 1 / 3 * decay p q else 0) := by
      refine sum_le_sum fun i hi => ?_
      have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        (by norm_num) (central_order_digit (q := q) hp (mem_range.mp hi))
      unfold decay
      apply h.trans
      split_ifs <;> simp only [add_zero, pow_succ] <;> exact le_of_eq (by ring)
    _ = (p * (2 / 3 : ℝ) + (((p + 1) / 2 : ℕ) : ℝ) / 3) * decay p q := by
      rw [sum_add_distrib, ← sum_filter, hf]
      simp only [sum_const, nsmul_eq_mul, card_range]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by unfold decay; positivity)
      linarith

private theorem tilt_block {p : ℕ} (hp : p.Prime) (q : ℕ) :
    ∑ i ∈ range p, tilt p (p * q + i) ≤
      (8 / 9 * p) * decay p q + 3 / 2 * tilt p q := by
  calc
    _ ≤ ∑ i ∈ range p, (decay p (p * q + i) + if 0 = i then 3 / 2 * tilt p q else 0) := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      split_ifs with h
      · subst i
        rw [add_zero]
        apply le_add_of_nonneg_of_le (by unfold decay; positivity)
        unfold tilt decay
        rw [← mul_assoc, ← pow_succ', add_comm (q.factorization p) 1]
        have hle := central_order_digit (q := q) hp hi
        simp [hp.pos] at hle
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (multiple_order hp))
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) (by positivity) (by positivity)
      · have hd : ¬ p ∣ p * q + i := by
          apply Nat.not_dvd_of_lt_of_lt_mul_succ (k := q)
          · omega
          · rw [Nat.mul_succ]
            omega
        simp [tilt, Nat.factorization_eq_zero_of_not_dvd hd]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ (mem_range.mpr hp.pos)]
      exact add_le_add_left (decay_block hp q) _

private theorem sum_blocks (f : ℕ → ℝ) (p N : ℕ) :
    ∑ m ∈ range (p * N), f m = ∑ q ∈ range N, ∑ i ∈ range p, f (p * q + i) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- At each step the decay moment contracts by 8/9 relative to block length.
For the tilted moment the zero digit introduces a second coefficient 3/2.
Seven is a uniform constant since (3/2)*7 ≤ 6*(8p/9) for every prime p. -/
private theorem moments {p N : ℕ} (hp : p.Prime) (hN : N ≤ p) (j : ℕ) :
    (∑ m ∈ range (N * p ^ j), decay p m) ≤ N * (8 / 9 * p : ℝ) ^ j ∧
    (∑ m ∈ range (N * p ^ j), tilt p m) ≤ 7 * (N * (8 / 9 * p : ℝ) ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    have h : (∑ m ∈ range N, decay p m) ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ _m ∈ range N, (1 : ℝ) := sum_le_sum fun m _ =>
          pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        _ = _ := by simp
    refine ⟨h, ?_⟩
    have he : (∑ m ∈ range N, tilt p m) = ∑ m ∈ range N, decay p m := by
      refine sum_congr rfl fun m hm => ?_
      have hv : m.factorization p = 0 := by
        by_cases h0 : m = 0
        · simp [h0]
        · exact Nat.factorization_eq_zero_of_not_dvd
            (fun hd => (mem_range.mp hm).not_ge (hN.trans (Nat.le_of_dvd (by omega) hd)))
      simp [tilt, hv]
    rw [he]
    linarith [(show (0 : ℝ) ≤ N by positivity)]
  | succ j ih =>
    rw [show N * p ^ (j + 1) = p * (N * p ^ j) by ring, sum_blocks, sum_blocks (tilt p)]
    have hd : (∑ q ∈ range (N * p ^ j), ∑ i ∈ range p, decay p (p * q + i)) ≤
        (8 / 9 * p : ℝ) * (N * (8 / 9 * p : ℝ) ^ j) := by
      apply (sum_le_sum (fun q _ => decay_block hp q)).trans
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ih.1 (by positivity)
    have hz : (8 / 9 * p : ℝ) * (N * (8 / 9 * p : ℝ) ^ j) =
        N * (8 / 9 * p : ℝ) ^ (j + 1) := by ring
    refine ⟨hd.trans_eq hz, ?_⟩
    apply (sum_le_sum (fun q _ => tilt_block hp q)).trans
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hz]
    apply (add_le_add (mul_le_mul_of_nonneg_left ih.1 (by positivity : 0 ≤ (8 / 9 * p : ℝ)))
      (mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0 : ℝ) ≤ 3 / 2))).trans
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have haux := mul_le_mul_of_nonneg_right hp'
      (show 0 ≤ (N * (8 / 9 * p : ℝ) ^ j) by positivity)
    linarith only [haux, (show 0 ≤ (N * (8 / 9 * p : ℝ) ^ j) by positivity)]

private def deficient (p X : ℕ) : Finset ℕ :=
  (range X).filter (fun m => (Nat.centralBinom m).factorization p < m.factorization p)

private theorem deficient_dvd {p X m : ℕ} (hm : m ∈ deficient p X) : p ∣ m := by
  by_contra hd
  have ht := (mem_filter.mp hm).2
  rw [Nat.factorization_eq_zero_of_not_dvd hd] at ht
  omega

private theorem deficient_tilt {p q X : ℕ} (hp : p.Prime) (hm : p * q ∈ deficient p X) :
    1 ≤ tilt p q := by
  have hc := central_order_digit (q := q) hp hp.pos
  simp [hp.pos] at hc
  have he := (mem_filter.mp hm).2
  have hf := multiple_order (q := q) hp
  have hq : (Nat.centralBinom q).factorization p ≤ q.factorization p := by omega
  unfold tilt decay
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hq) (by positivity))
  rw [← mul_pow]
  norm_num

/-- Count only multiples and use the tilted moment one digit earlier. -/
private theorem deficient_bound {p X M : ℕ} (hp : p.Prime) (hX : X ≤ p * M) :
    ((deficient p X).card : ℝ) ≤ ∑ q ∈ range M, tilt p q := by
  let T := (range M).filter (fun q => 1 ≤ tilt p q)
  have hc : (deficient p X).card ≤ T.card := by
    refine card_le_card_of_injOn (fun m => m / p) ?_ ?_
    · intro m hm
      have hh := Nat.mul_div_cancel' (deficient_dvd hm)
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_, deficient_tilt hp (X := X) ?_⟩
      · apply (Nat.div_lt_iff_lt_mul hp.pos).2
        rw [mul_comm]
        exact (mem_range.mp (mem_filter.mp hm).1).trans_le hX
      · rwa [hh]
    · intro x hx y hy he
      exact (Nat.mul_div_cancel' (deficient_dvd hx)).symm.trans
        ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (deficient_dvd hy)))
  calc
    _ ≤ (T.card : ℝ) := by exact_mod_cast hc
    _ = ∑ _q ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ T, tilt p q := sum_le_sum fun q hq => (mem_filter.mp hq).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => by unfold tilt decay; positivity)

private theorem local_bound {p X k : ℕ} (hp : p.Prime)
    (hlo : p ^ (k + 1) ≤ X) (hhi : X < p ^ (k + 2)) :
    ((deficient p X).card : ℝ) * p ≤ 14 * X * (8 / 9 : ℝ) ^ k := by
  let M := p ^ (k + 1)
  let N := X / M + 1
  have hM : 0 < M := pow_pos hp.pos _
  have hN : N ≤ p := by
    apply (Nat.div_lt_iff_lt_mul hM).2
    simpa only [M, pow_succ' p (k + 1)] using hhi
  have hl : X ≤ p * (N * p ^ k) := by
    rw [show p * (N * p ^ k) = N * M by dsimp [M]; ring]
    exact ((Nat.div_lt_iff_lt_mul hM).1 (Nat.lt_succ_self _)).le
  have hu : N * M ≤ 2 * X := by
    dsimp [N]
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self X M
    change M ≤ X at hlo
    omega
  have hu' : (N : ℝ) * p ^ (k + 1) ≤ 2 * X := by exact_mod_cast hu
  calc
    _ ≤ 7 * (N * (8 / 9 * p : ℝ) ^ k) * p :=
      mul_le_mul_of_nonneg_right ((deficient_bound hp hl).trans (moments hp hN k).2)
        (by positivity)
    _ = 7 * ((N : ℝ) * p ^ (k + 1)) * (8 / 9 : ℝ) ^ k := by ring
    _ ≤ 7 * (2 * X) * (8 / 9 : ℝ) ^ k := by gcongr
    _ = _ := by ring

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

/-- Absorb the logarithmic loss for log_p X into the exponential gain. -/
private theorem threshold (A : ℕ) :
    ∃ B : ℕ, ∀ k ≥ B, (56 : ℝ) * A * (k + 2 : ℝ) * (8 / 9 : ℝ) ^ k ≤ 1 := by
  have h : Tendsto (fun k : ℕ => (56 : ℝ) * A * (k + 2 : ℝ) * (8 / 9 : ℝ) ^ k)
      atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num)).const_mul 2
    convert (h1.add h2).const_mul ((56 : ℝ) * A) using 1
    · ext k
      ring
    · simp
  exact eventually_atTop.1 (h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))

private theorem weighted_bound {p X k A : ℕ} (hp : p.Prime)
    (hlo : p ^ (k + 1) ≤ X) (hhi : X < p ^ (k + 2))
    (hgain : (56 : ℝ) * A * (k + 2 : ℝ) * (8 / 9 : ℝ) ^ k ≤ 1) :
    2 * A * Real.log X * (deficient p X).card ≤
      (X.factorial.factorization p : ℝ) * Real.log p := by
  have hpx : p ≤ X := (Nat.le_self_pow (by omega : k + 1 ≠ 0) p).trans hlo
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hx0 : 0 < (X : ℝ) := by exact_mod_cast hp.pos.trans_le hpx
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hl : Real.log X ≤ (k + 2 : ℝ) * Real.log p := by
    have h := Real.log_le_log hx0 (show (X : ℝ) ≤ p ^ (k + 2) by exact_mod_cast hhi.le)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hd := local_bound hp hlo hhi
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 * p by positivity)
  calc
    _ = 4 * A * Real.log X * (((deficient p X).card : ℝ) * p) := by ring
    _ ≤ 4 * A * ((k + 2 : ℝ) * Real.log p) * (14 * X * (8 / 9 : ℝ) ^ k) := by
      gcongr
    _ = (56 * A * (k + 2 : ℝ) * (8 / 9 : ℝ) ^ k) * (X * Real.log p) := by ring
    _ ≤ 1 * (X * Real.log p) := mul_le_mul_of_nonneg_right hgain (by positivity)
    _ ≤ 1 * ((2 * (X.factorial.factorization p : ℝ) * p) * Real.log p) := by
      gcongr
      exact order_factorial_bound hp hpx
    _ = _ := by ring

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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1.H2 := by
  intro A _hA
  obtain ⟨B, hB⟩ := threshold A
  refine ⟨B + 1, Nat.succ_pos _, 2, ?_⟩
  intro X hx
  let S := X.factorial.primeFactors.filter (fun p => p ^ (B + 1) ≤ X)
  let T := (range X).filter (fun m =>
    ∃ p : ℕ, p.Prime ∧ p ^ (B + 1) ≤ X ∧
      (Nat.centralBinom m).factorization p < m.factorization p)
  have hc : T.card ≤ ∑ p ∈ S, (deficient p X).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := S) (t := fun p => deficient p X))
    intro m hm
    obtain ⟨hm, p, hp, hx', hb⟩ := mem_filter.mp hm
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨?_, hx'⟩, mem_filter.mpr ⟨hm, hb⟩⟩
    have hpX : p ≤ X := (Nat.le_self_pow (by omega : B + 1 ≠ 0) p).trans hx'
    exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_factorial hp.pos hpX, X.factorial_ne_zero⟩
  have hx0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
  have hs : (2 : ℝ) * A * Real.log X * T.card ≤ X * Real.log X := by
    calc
      _ ≤ 2 * A * Real.log X * (∑ p ∈ S, ((deficient p X).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hc
      _ ≤ ∑ p ∈ S, (X.factorial.factorization p : ℝ) * Real.log p := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hpf, hpx⟩ := mem_filter.mp hp
        have hprime := (Nat.mem_primeFactors.mp hpf).1
        have hlog := Nat.le_log_of_pow_le hprime.one_lt hpx
        let k := Nat.log p X - 1
        have he : Nat.log p X = k + 1 := by dsimp [k]; omega
        have hlo := Nat.pow_log_le_self p (show X ≠ 0 by omega)
        have hhi := Nat.lt_pow_succ_log_self hprime.one_lt X
        rw [he] at hlo hhi
        exact weighted_bound hprime hlo hhi (hB k (by omega))
      _ ≤ _ := factorial_budget (filter_subset _ _)
  have hlt : (A : ℝ) * T.card < X := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [hs, mul_pos hx0 hl]
  exact_mod_cast hlt
