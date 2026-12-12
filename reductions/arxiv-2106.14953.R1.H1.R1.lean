import OMAReductions.R_arxiv_2106_14953_R1
import Mathlib

/-!
# Powerfree aliquot sums at exponents two and three

Credit: @Ixionnyu. This continues @DevinWatson's reduction
https://github.com/lefttosolve2/open-math-agents/pull/113542
of the statement by @max-otc.

Source: P. Pollack and A. Singha Roy, *Powerfree sums of proper divisors*,
https://arxiv.org/abs/2106.14953, §§1–3. We prove the fixed-cutoff case
of their Lemma 2.2 needed here, by a second moment argument using primes
congruent to −1 modulo (B!)³. The divergence of their reciprocal sum
follows from Mathlib's L-series lower bound via dominated convergence.
For n itself we bound the number of exceptions from primes above B by N/B.

The remaining hypotheses concern prime squares dividing s(n), and are
not proved here. H1 asks for control of congruences with modulus at most
the input n. H2 treats larger squares, where s(n) = m p² forces m < s(n)/n
for positive s(n), suggesting a count by small cofactors instead. This is
a different split from the varying thresholds in the paper for k ≥ 4.
-/

namespace OMA.R_arxiv_2106_14953_R1_H1_R1

section

open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Topology

/-- The factor `s-1` makes the prime term at most the ordinary reciprocal.
This is the inequality `t ≤ exp t` for `t = log p * (s-1)`. -/
private theorem ap_log_bound {p s : ℝ} (hp : 0 < p) :
    (s - 1) * (Real.log p / p ^ s) ≤ 1 / p := by
  have hb : (s - 1) * Real.log p ≤ p ^ (s - 1) := by
    rw [Real.rpow_def_of_pos hp, mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) hp, one_mul]
  calc
    _ ≤ p ^ (s - 1) * p := mul_le_mul_of_nonneg_right hb hp.le
    _ = p ^ s := by rw [← Real.rpow_add_one hp.ne', sub_add_cancel]

/-- At nonprimes we use the convergent prime-power part of the von Mangoldt sum. -/
private theorem ap_term_bound (m : ℕ) {s : ℝ} (hs : s ∈ Set.Ioc 1 2) (n : ℕ) :
    ‖(s - 1) * (residueClass (-1 : ZMod m) n / (n : ℝ)^s)‖ ≤
      (if n.Prime ∧ m ∣ n + 1 then (1 : ℝ) / n else 0) +
      (if n.Prime then 0 else residueClass (-1 : ZMod m) n) / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr := residueClass_nonneg (-1 : ZMod m) n
  have hpos := div_nonneg hr (Real.rpow_pos_of_pos hn' s).le
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.1.le) hpos)]
  by_cases hp : n.Prime
  · rw [if_pos hp, zero_div, add_zero]
    have hc : (n : ZMod m) = -1 ↔ m ∣ n + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, eq_neg_iff_add_eq_zero]
    by_cases h : m ∣ n + 1
    · have hmem : n ∈ {k : ℕ | (k : ZMod m) = -1} := hc.mpr h
      rw [if_pos ⟨hp, h⟩, residueClass, Set.indicator_of_mem hmem, vonMangoldt_apply_prime hp]
      exact ap_log_bound hn'
    · simp [residueClass, Set.indicator, hc, h]
  · simp only [hp, false_and, if_false, zero_add]
    refine (mul_le_of_le_one_left hpos (by linarith [hs.2] : s - 1 ≤ 1)).trans ?_
    apply div_le_div_of_nonneg_left hr hn'
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs.1.le

private theorem ap_pointwise (m n : ℕ) :
    Tendsto (fun s : ℝ => (s - 1) * (residueClass (-1 : ZMod m) n / (n : ℝ)^s))
      (𝓝[>] 1) (𝓝 0) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : ContinuousAt
      (fun s : ℝ => (s - 1) * (residueClass (-1 : ZMod m) n / (n : ℝ)^s)) 1 :=
    (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.div
      (Real.continuousAt_const_rpow hn') (by simp [hn']))
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [sub_self, zero_mul] using hc.tendsto

/-- The sum of reciprocals of primes in the class `-1` modulo any positive
integer diverges. Otherwise the normalized L-series would tend to zero,
contradicting the positive lower bound from its pole at one. -/
theorem primes_AP_reciprocal (m : ℕ) (hm : 0 < m) :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ m ∣ p+1 then (1 : ℝ) / p else 0) := by
  intro h
  have : NeZero m := ⟨hm.ne'⟩
  let F := fun (s : ℝ) (n : ℕ) => (s - 1) * (residueClass (-1 : ZMod m) n / (n : ℝ)^s)
  have he : ∀ᶠ s in 𝓝[>] (1 : ℝ), s ∈ Set.Ioc 1 2 := Ioc_mem_nhdsGT one_lt_two
  have hlim : Tendsto (fun s => ∑' n, F s n) (𝓝[>] 1) (𝓝 0) := by
    have H := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => (0 : ℝ))
      (h.add (summable_residueClass_non_primes_div (-1 : ZMod m))) (ap_pointwise m)
      (he.mono fun _ hs => ap_term_bound m hs)
    simpa only [tsum_zero] using H
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (isUnit_one.neg : IsUnit (-1 : ZMod m))
  have hterm : Tendsto (fun s : ℝ => C * (s - 1)) (𝓝[>] 1) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (((tendsto_id (α := ℝ) (x := 𝓝 1)).sub_const 1).const_mul C)
  have hzero : (m.totient : ℝ)⁻¹ ≤ 0 + 0 := by
    refine ge_of_tendsto (hlim.add hterm) (he.mono fun s hs => ?_)
    dsimp only [F]
    rw [tsum_mul_left, mul_comm (s - 1), ← add_mul]
    exact (div_le_iff₀ (sub_pos.mpr hs.1)).mp (sub_le_iff_le_add.mp (hC hs))
  have hp : 0 < (m.totient : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hm)
  exact hp.not_ge (by simpa using hzero)

end

open Filter Finset OMA.S_arxiv_2106_14953
open scoped Classical

private lemma multiple_bound (N a : ℕ) (ha : 0 < a) :
    ((N / (a + 1)^2 : ℕ) : ℝ) ≤ (N : ℝ) / a - (N : ℝ) / (a + 1) := by
  refine Nat.cast_div_le.trans ?_
  push_cast
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  field_simp
  linarith

/-- Count positive multiples only. The union bound can even range over
all integers above B, avoiding any estimate for the distribution of primes. -/
theorem square_tail_bound (B N : ℕ) (hB : 0 < B) :
    B * ((range N).filter (fun n => n ≠ 0 ∧ ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ∣ n)).card ≤ N := by
  let T (i : ℕ) := (range N.succ).filter fun n => n ≠ 0 ∧ (B+i+1)^2 ∣ n
  let bad := (range N).filter (fun n => n ≠ 0 ∧ ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ∣ n)
  have sub : bad ⊆ (range N).biUnion T := by
    intro n hn
    obtain ⟨hn, hn0, p, hp, _, hd⟩ := mem_filter.mp hn
    have hpn := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
    have hlt := mem_range.mp hn
    refine mem_biUnion.mpr ⟨p-B-1, mem_range.mpr (by omega), ?_⟩
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hn0, ?_⟩
    rwa [show B+(p-B-1)+1 = p by omega]
  let f (i : ℕ) := (N : ℝ) / ((B+i : ℕ) : ℝ)
  have bound : (bad.card : ℝ) ≤ (N : ℝ) / B := by
    calc
      _ ≤ ((∑ i ∈ range N, (T i).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
        rw [Nat.cast_sum]
        apply sum_le_sum
        intro i _
        dsimp [T,f]
        rw [Nat.card_multiples', ← Nat.add_assoc, Nat.cast_add (B+i) 1, Nat.cast_one]
        exact multiple_bound N (B+i) (by omega)
      _ = f 0 - f N := sum_range_sub' f N
      _ ≤ _ := by simpa [f] using sub_le_self (f 0) (show 0 ≤ f N by unfold f; positivity)
  have e := (le_div_iff₀ (by exact_mod_cast hB : 0 < (B : ℝ))).mp bound
  rw [mul_comm] at e
  exact_mod_cast e

/-- At small primes, transfer divisibility through σ(n) = s(n) + n.
At larger primes neither side has a square factor. -/
private lemma compare_powers {n k B : ℕ} (hk : k = 2 ∨ k = 3)
    (small : ¬ ∃ p : ℕ, p ≤ B ∧ p.Prime ∧ ¬ p^3 ∣ ∑ d ∈ n.divisors, d)
    (left : ¬ (n ≠ 0 ∧ ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ∣ n))
    (right : ¬ ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ∣ s n) :
    Powerfree k n ↔ Powerfree k (s n) := by
  by_cases hn : n = 0
  · simp [hn, s]
  have hs : s n ≠ 0 := by
    intro h
    obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (B+1)
    exact right ⟨p,hp,hq,by rw [h]; exact dvd_zero _⟩
  have eq (p : ℕ) (hp : p.Prime) : p^k ∣ n ↔ p^k ∣ s n := by
    by_cases h : p ≤ B
    · have h3 : p^3 ∣ ∑ d ∈ n.divisors, d := by
        by_contra he
        exact small ⟨p,h,hp,he⟩
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h3
      have total : p^k ∣ s n + n := (Nat.pow_dvd_pow p (by omega : k ≤ 3)).trans h3
      exact ⟨fun d => (Nat.dvd_add_iff_left d).mpr total,
        fun d => (Nat.dvd_add_iff_right d).mpr total⟩
    · have hd : p^2 ∣ p^k := Nat.pow_dvd_pow p (by omega)
      exact iff_of_false (fun d => left ⟨hn,p,by omega,hp,hd.trans d⟩)
        (fun d => right ⟨p,by omega,hp,hd.trans d⟩)
  exact ⟨fun h => ⟨hs, fun p hp d => h.2 p hp ((eq p hp).mpr d)⟩,
    fun h => ⟨hn, fun p hp d => h.2 p hp ((eq p hp).mp d)⟩⟩

private lemma count_multiples (N d : ℕ) :
    (∑ n ∈ Icc 1 N, if d ∣ n then (1:ℝ) else 0) = ((N / d : ℕ) : ℝ) := by
  have eq : ((Icc 1 N).filter (fun n => d ∣ n)) =
      (range N.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [sum_boole, eq, Nat.card_multiples']

private lemma joint_bound (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Icc 1 N, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then 1 else 0))
      ≤ N * (1 / (p:ℝ)) * (1 / (q:ℝ)) + if p = q then N * (1 / (p:ℝ)) else 0 := by
  by_cases e : p = q
  · subst q
    have sq (n : ℕ) :
        (if p ∣ n then (1:ℝ) else 0) * (if p ∣ n then 1 else 0) =
          if p ∣ n then 1 else 0 := by split <;> simp
    simp only [sq, if_true]
    have h : ((N / p : ℕ) : ℝ) ≤ (N:ℝ) / p := Nat.cast_div_le
    rw [count_multiples, mul_one_div (N:ℝ)]
    exact h.trans (le_add_of_nonneg_left (by positivity))
  · have eq (n : ℕ) : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
       fun h => ((Nat.coprime_primes hp hq).mpr e).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    calc
      _ = ∑ n ∈ Icc 1 N, if p*q ∣ n then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro n _
        by_cases h : p ∣ n <;> by_cases k : q ∣ n <;> simp [eq, h, k]
      _ ≤ (N : ℝ) / ↑(p*q) := by rw [count_multiples]; exact Nat.cast_div_le
      _ = _ := by rw [if_neg e, add_zero, Nat.cast_mul]; ring

/-- Finite second moment. Each integer missed by S contributes the full
square of the expected count. Distinct primes cost at most their product
of densities, and the error of one per prime occurs only in the first moment. -/
theorem missed_by_primes (N : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p)
    (pos : 0 < ∑ p ∈ S, 1 / (p:ℝ)) :
    (((Icc 1 N).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card : ℝ) *
      (∑ p ∈ S, 1 / (p:ℝ)) ≤ N + 2 * (S.card : ℝ) := by
  let hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
  let F (n : ℕ) := ∑ p ∈ S, hit p n
  let a (p : ℕ) := 1 / (p:ℝ)
  let μ := ∑ p ∈ S, a p
  let Z := (Icc 1 N).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)
  change 0 < μ at pos
  have first : N * μ ≤ (∑ n ∈ Icc 1 N, F n) + S.card := by
    unfold F μ
    rw [sum_comm, mul_sum]
    calc
      _ ≤ ∑ p ∈ S, ((∑ n ∈ Icc 1 N, hit p n) + 1) := by
        apply sum_le_sum
        intro p hp
        unfold a hit
        rw [count_multiples, mul_one_div, div_le_iff₀ (by exact_mod_cast (pr p hp).pos : (0:ℝ)<p), mul_comm]
        exact_mod_cast (Nat.lt_mul_div_succ N (pr p hp).pos).le
      _ = _ := by simp [sum_add_distrib]
  have row (p : ℕ) (hp : p ∈ S) :
      ∑ n ∈ Icc 1 N, hit p n * F n ≤ N * a p * μ + N * a p := by
    unfold F
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ q ∈ S, (N * a p * a q + if p = q then N * a p else 0) :=
        sum_le_sum fun q hq => joint_bound N p q (pr p hp) (pr q hq)
      _ = _ := by simp [sum_add_distrib, sum_ite_eq, hp, μ, mul_sum]
  have second : ∑ n ∈ Icc 1 N, (F n)^2 ≤ N * μ * μ + N * μ := by
    calc
      _ = ∑ n ∈ Icc 1 N, ∑ p ∈ S, hit p n * F n := by
        simp only [pow_two, ← sum_mul, F]
      _ ≤ ∑ p ∈ S, (N * a p * μ + N * a p) := by rw [sum_comm]; exact sum_le_sum row
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum]
  have zero : Z.card * μ ^ 2 ≤ ∑ n ∈ Icc 1 N, (F n - μ)^2 := by
    calc
      _ = ∑ _n ∈ Z, μ ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ n ∈ Z, (F n - μ)^2 := by
        refine sum_congr rfl fun n hn => ?_
        have h : F n = 0 := sum_eq_zero fun p hp => if_neg ((mem_filter.mp hn).2 p hp)
        rw [h, zero_sub, neg_sq]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_comm 2 (F _),
    mul_assoc, ← sum_mul, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at zero
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [zero, second, mul_le_mul_of_nonneg_right first pos.le]

private lemma prime_set (m : ℕ)
    (diverges : ¬ Summable (fun p : ℕ => if p.Prime ∧ m ∣ p+1 then (1:ℝ) / p else 0))
    (C : ℕ) (T : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, C < p ∧ p.Prime ∧ m ∣ p+1) ∧ T < ∑ p ∈ S, 1 / (p:ℝ) := by
  let f (p : ℕ) := if p.Prime ∧ m ∣ p+1 then (1:ℝ) / p else 0
  have hn (p : ℕ) : 0 ≤ f p := by unfold f; split <;> positivity
  have lim := (not_summable_iff_tendsto_nat_atTop_of_nonneg hn).mp diverges
  obtain ⟨L,hL,h⟩ := ((eventually_ge_atTop (C+1)).and
    (lim.eventually (eventually_gt_atTop (T + ∑ p ∈ range (C+1), f p)))).exists
  refine ⟨(Ico (C+1) L).filter (fun p => p.Prime ∧ m ∣ p+1), ?_, ?_⟩
  · intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact ⟨(mem_Ico.mp hp).1,hq⟩
  · rw [sum_filter, sum_Ico_eq_sub _ hL, lt_sub_iff_add_lt]
    exact h

private lemma divisor_sum_multiple {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (h2 : ¬p^2 ∣ n) :
    p + 1 ∣ ∑ d ∈ n.divisors, d := by
  obtain ⟨m,rfl⟩ := hd
  have cop : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun h =>
    h2 (by rw [pow_two]; exact Nat.mul_dvd_mul_left p h)
  rw [cop.sum_divisors_mul, hp.sum_divisors]
  exact dvd_mul_right _ _

/-- For each fixed B, the divisor sum is a multiple of all prime cubes
with base at most B on a set of density one. Use the single class −1
modulo (B!)³. Repeated prime factors beyond C cost at most N/C. -/
theorem small_cubes
    (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter (fun n => ∃ p : ℕ, p ≤ B ∧ p.Prime ∧
        ¬ p^3 ∣ ∑ d ∈ n.divisors, d)).card : ℝ) ≤ ε * N := by
  obtain ⟨C,hC⟩ := exists_nat_gt (2 / ε)
  have hc : 0 < (C:ℝ) := (by positivity : 0 < 2 / ε).trans hC
  obtain ⟨S,hs,hμ⟩ := prime_set (B.factorial^3)
    (primes_AP_reciprocal _ (pow_pos (Nat.factorial_pos B) _)) C (4 / ε)
  let μ := ∑ p ∈ S, 1 / (p:ℝ)
  have hpos : 0 < μ := (by positivity : 0 < 4 / ε).trans hμ
  filter_upwards [eventually_ge_atTop (2 * S.card)] with N hN
  let D := (range N).filter (fun n => n ≠ 0 ∧ ∃ p : ℕ, C < p ∧ p.Prime ∧ p^2 ∣ n)
  let Z := (Icc 1 N).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)
  have hZ : (Z.card : ℝ) ≤ ε / 2 * N := by
    have hm : (Z.card : ℝ) * μ ≤ N + 2 * (S.card:ℝ) :=
      missed_by_primes N S (fun p hp => (hs p hp).2.1) hpos
    have hl : 2 * (S.card : ℝ) ≤ N := by exact_mod_cast hN
    have h4 : 4 ≤ μ * ε := ((div_lt_iff₀ hε).mp hμ).le
    apply (mul_le_mul_iff_left₀ hpos).mp
    linarith only [hm, hl, mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) N)]
  have hD : (D.card : ℝ) ≤ ε / 2 * N := by
    have htail : (C:ℝ) * D.card ≤ N := by
      exact_mod_cast square_tail_bound C N (by exact_mod_cast hc)
    have h2 := ((div_lt_iff₀ hε).mp hC).le
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [htail, mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) N)]
  have sub : (range N).filter (fun n => ∃ p : ℕ, p ≤ B ∧ p.Prime ∧
      ¬ p^3 ∣ ∑ d ∈ n.divisors, d) ⊆ D ∪ Z := by
    intro n hn
    obtain ⟨hn, q, hq, hprime, fail⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at fail
    by_cases hd : n ∈ D
    · exact mem_union_left _ hd
    refine mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hn0,(mem_range.mp hn).le⟩, ?_⟩)
    intro p hp hpn
    obtain ⟨hpc,pp,hres⟩ := hs p hp
    have no_sq : ¬ p^2 ∣ n := fun h =>
      hd (mem_filter.mpr ⟨hn,hn0,p,hpc,pp,h⟩)
    exact fail ((pow_dvd_pow_of_dvd (Nat.dvd_factorial hprime.pos hq) 3).trans
      (hres.trans (divisor_sum_multiple pp hpn no_sq)))
  have count := (card_le_card sub).trans (card_union_le D Z)
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr count)
  rw [Nat.cast_add]
  linarith only [hD,hZ]

/-- Congruence range. First send N to infinity for a fixed B, then let
B grow. Only prime squares with B < p and p² ≤ n enter the count. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    (((range N).filter (fun n => ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ≤ n ∧
        p^2 ∣ s n)).card : ℝ) ≤ ε * N

/-- Small-cofactor range. Here p² > n, so p grows with n and no
separate cutoff on the prime is needed. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (((range N).filter (fun n => ∃ p : ℕ, p.Prime ∧ n < p^2 ∧
        p^2 ∣ s n)).card : ℝ) ≤ ε * N

theorem main : H1 → H2 → OMA.R_arxiv_2106_14953_R1.H1 := by
  intro medium large k hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 5
  have hd : 0 < δ := by unfold δ; positivity
  -- Pick B before N. The square tail of the inputs costs at most δN.
  obtain ⟨b,hb⟩ := exists_nat_gt (1 / δ)
  obtain ⟨B,hB,hout⟩ := ((eventually_ge_atTop b).and (medium δ hd)).exists
  have hB' : 1 / δ < (B : ℝ) := hb.trans_le (by exact_mod_cast hB)
  have hpos : 0 < (B : ℝ) := (by positivity : 0 < 1 / δ).trans hB'
  have hinv : 1 / (B : ℝ) ≤ δ := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact ((div_lt_iff₀ hd).mp hB').le
  filter_upwards [small_cubes B δ hd, hout, large δ hd, eventually_gt_atTop 0] with N hs hm hl hN
  let A := (range N).filter (fun n => ∃ p : ℕ, p ≤ B ∧ p.Prime ∧
    ¬ p^3 ∣ ∑ d ∈ n.divisors, d)
  let D := (range N).filter (fun n => n ≠ 0 ∧ ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ∣ n)
  let E := (range N).filter (fun n => ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ∣ s n)
  let G := (range N).filter (fun n => Powerfree k n ↔ Powerfree k (s n))
  have cover : range N ⊆ G ∪ A ∪ D ∪ E := by
    intro n hn
    simp only [G, A, D, E, mem_union, mem_filter, hn, true_and]
    by_contra h
    simp only [not_or] at h
    exact h.1.1.1 (compare_powers hk h.1.1.2 h.1.2 h.2)
  have count : N ≤ G.card + A.card + D.card + E.card := by
    have hall := card_le_card cover
    rw [card_range] at hall
    have h₁ := card_union_le (G ∪ A ∪ D) E
    have h₂ := card_union_le (G ∪ A) D
    have h₃ := card_union_le G A
    omega
  have hD : (D.card : ℝ) ≤ δ * N := by
    calc
      _ ≤ (1 / (B : ℝ)) * N := by
        rw [one_div_mul_eq_div, le_div_iff₀ hpos, mul_comm]
        exact_mod_cast square_tail_bound B N (by exact_mod_cast hpos)
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv (by positivity)
  have set_eq : {n : ℕ | n < N ∧ (Powerfree k n ↔ Powerfree k (s n))} = ↑G := by
    ext n
    simp [G]
  rw [set_eq, Set.ncard_coe_finset, Real.dist_eq, abs_lt]
  change (A.card : ℝ) ≤ δ * N at hs
  have ht : (E.card : ℝ) ≤ 2 * δ * N := by
    let M := (range N).filter (fun n => ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ≤ n ∧ p^2 ∣ s n)
    let L := (range N).filter (fun n => ∃ p : ℕ, p.Prime ∧ n < p^2 ∧ p^2 ∣ s n)
    have sub : E ⊆ M ∪ L := by
      intro n hn
      obtain ⟨hn,p,hp,hq,hdiv⟩ := mem_filter.mp hn
      rcases le_or_gt (p^2) n with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,p,hp,hq,h,hdiv⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hn,p,hq,h,hdiv⟩)
    have bound : (E.card : ℝ) ≤ (M.card : ℝ) + L.card := by
      exact_mod_cast (card_le_card sub).trans (card_union_le M L)
    change (M.card : ℝ) ≤ δ * N at hm
    change (L.card : ℝ) ≤ δ * N at hl
    linarith only [bound,hm,hl]
  have hc : (N : ℝ) ≤ G.card + (A.card : ℝ) + D.card + E.card := by exact_mod_cast count
  have hu : (G.card : ℝ) ≤ N := by exact_mod_cast (card_filter_le _ _).trans_eq (card_range N)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he := mul_pos hε hn
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn]
    unfold δ at hs hD ht
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn]
    linarith

end OMA.R_arxiv_2106_14953_R1_H1_R1
