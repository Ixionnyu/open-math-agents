import OMAReductions.R_oeis_a379725_R1
import Mathlib

/-!
# The index of an even perfect number is smaller than its Mersenne prime

Credit: @Ixionnyu

The injection for odd perfect numbers is Hornfeck's (1955), as explained by
Pollack and Pomerance on p. 7 of https://math.dartmouth.edu/~carlp/erdossurvey-2.pdf#page=7.
Here we use the extra factor of at least three in the Euler decomposition
to bound the square root parameter strictly by 2^k. For the even count
we adapt @Value-DD's card_le from the parent, excluding exponent zero.
https://github.com/lefttosolve2/open-math-agents/pull/131242
-/

open ArithmeticFunction Finset OMA.R_oeis_a379725_R1

-- Reused from @Ixionnyu's reduction (PR #275577).
-- https://github.com/lefttosolve2/open-math-agents/blob/cb88d53253a95481bab085b29cfe2b814b1576b6/reductions/mo-461219.R2.H1.R2.lean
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

/-- Recover the omitted prime power as the denominator of 2u / σ(u). -/
private lemma recover_power {p a u : ℕ} (hp : p.Prime) (hu : 0 < u)
    (hs : sigma 1 (p^a) * sigma 1 u = 2 * (p^a * u)) :
    p^a = sigma 1 u / Nat.gcd (sigma 1 u) (2*u) := by
  have hc : Nat.Coprime (p^a) (sigma 1 (p^a)) := by
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rw [sigma_one_apply_prime_pow hp, sum_range_succ', pow_zero] at hd
    have hsum : p ∣ ∑ i ∈ range a, p^(i+1) :=
      dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
    exact hp.not_dvd_one ((Nat.dvd_add_right hsum).mp hd)
  have he : p^a * Nat.gcd (sigma 1 u) (2*u) = sigma 1 u := by
    rw [← Nat.gcd_mul_left, mul_left_comm (p^a) 2 u, ← hs, Nat.gcd_mul_right,
      hc.gcd_eq_one, one_mul]
  have hg := Nat.gcd_pos_of_pos_right (sigma 1 u) (show 0 < 2*u by positivity)
  simpa only [Nat.mul_div_cancel _ hg] using congrArg (· / Nat.gcd (sigma 1 u) (2*u)) he

/-- Each odd perfect number determines a square cofactor. Its square root
recovers the original number and is at most the square root of one third of it. -/
private lemma odd_parameter {m : ℕ} (ho : Odd m) (hm : sigma 1 m = 2*m) :
    ∃ b : ℕ, 0 < b ∧ 3*(b*b) ≤ m ∧
      sigma 1 (b*b) / Nat.gcd (sigma 1 (b*b)) (2*(b*b)) * (b*b) = m := by
  have hm0 : m ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  have h2 : 2 ∣ ∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p) := by
    have h : 2 ∣ sigma 1 m := hm ▸ dvd_mul_right 2 m
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm0, Finsupp.prod,
      m.support_factorization] at h
    exact h
  obtain ⟨p,hp,he⟩ := ((Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff _).mp h2
  obtain ⟨pp, hpm, -⟩ := Nat.mem_primeFactors.mp hp
  let a := m.factorization p
  let u := m / p^a
  have hmu : p^a * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : Nat.Coprime (p^a) u := (Nat.coprime_ordCompl pp hm0).pow_left _
  have hs : sigma 1 (p^a) * sigma 1 u = 2 * (p^a * u) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hmu, hm]
  have hou : Odd u := ho.of_dvd_nat ⟨p^a, by rw [mul_comm, hmu]⟩
  have hsu : Odd (sigma 1 u) := by
    by_contra hn
    obtain ⟨d,hd⟩ := Nat.not_odd_iff_even.mp hn
    obtain ⟨t,ht⟩ := he
    change sigma 1 (p^a) = 2*t at ht
    rw [hmu, hd, ht] at hs
    have : Even m := ⟨t*d, by nlinarith⟩
    exact (Nat.not_even_iff_odd.mpr ho) this
  have hu : 0 < u := Nat.ordCompl_pos p hm0
  have hp3 : 3 ≤ p := by
    have hodd := ho.of_dvd_nat hpm
    rw [Nat.odd_iff] at hodd
    have := pp.two_le
    omega
  have ha : 1 ≤ a := (pp.dvd_iff_one_le_factorization hm0).mp hpm
  have hm3 : 3 * u ≤ m := (Nat.mul_le_mul_right u
    (hp3.trans (Nat.le_self_pow (by omega : a ≠ 0) p))).trans_eq hmu
  have heq := (congrArg (· * u) (recover_power pp hu hs).symm).trans hmu
  obtain ⟨b,hb⟩ := odd_sigma_square hou hsu
  rw [hb] at hu hm3 heq
  exact ⟨b, pos_of_mul_pos_right hu (Nat.zero_le _), hm3, heq⟩

/-- The counting estimate holds for every k, even when the upper endpoint
is not perfect. The two sets of parameters have sizes k and 2^k − 1. -/
private lemma count_lt_mersenne (k : ℕ) :
    Set.ncard {n : ℕ | (1 ≤ n ∧ ∑ d ∈ n.divisors, d = 2*n) ∧
      n ≤ 2^k * mersenne (k+1)} < mersenne (k+1) := by
  let M := mersenne (k+1)
  have hm : M + 1 = 2^k * 2 := (succ_mersenne (k+1)).trans (pow_succ 2 k)
  let S := {n : ℕ | (1 ≤ n ∧ ∑ d ∈ n.divisors, d = 2*n) ∧ n ≤ 2^k * M}
  let E := (Icc 1 k).image (fun j => 2^j * mersenne (j+1))
  let O := (Ico 1 (2^k)).image (fun b =>
    sigma 1 (b*b) / Nat.gcd (sigma 1 (b*b)) (2*(b*b)) * (b*b))
  have sub : S ⊆ ((E ∪ O : Finset ℕ) : Set ℕ) := by
    rintro n ⟨⟨hn,hs⟩,hle⟩
    apply mem_union.mpr
    rcases Nat.even_or_odd n with he | ho
    · have hperf := (Nat.perfect_iff_sum_divisors_eq_two_mul (by omega : 0 < n)).2 hs
      obtain ⟨j, hj, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hperf
      have hj0 := ne_zero_of_prime_mersenne j hj
      refine Or.inl (mem_image.mpr ⟨j, mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩)
      by_contra! hgt
      have hpow : 2^k < (2:ℕ)^j := pow_lt_pow_right₀ (by decide) hgt
      have hge : M ≤ mersenne (j+1) := mersenne_le_mersenne.2 (by omega)
      exact (Nat.mul_lt_mul_of_lt_of_le hpow hge hj.pos).not_ge hle
    · obtain ⟨b,hb,hb3,hb'⟩ := odd_parameter ho (by rwa [sigma_one_apply])
      refine Or.inr (mem_image.mpr ⟨b, mem_Ico.mpr ⟨hb, ?_⟩, hb'⟩)
      by_contra! hge
      have hsq := Nat.mul_self_le_mul_self hge
      nlinarith [Nat.mul_le_mul_left (2^k) (show M ≤ 2^k * 2 by omega)]
  change S.ncard < M
  calc
    _ ≤ ((E ∪ O : Finset ℕ) : Set ℕ).ncard := Set.ncard_le_ncard sub (finite_toSet _)
    _ = (E ∪ O).card := Set.ncard_coe_finset _
    _ ≤ E.card + O.card := card_union_le _ _
    _ ≤ (Icc 1 k).card + (Ico 1 (2^k)).card := Nat.add_le_add card_image_le card_image_le
    _ < M := by
      rw [Nat.card_Icc, Nat.card_Ico]
      have : k < 2^k := Nat.lt_two_pow_self
      omega

theorem OMA.solution : OMA.R_oeis_a379725_R1.H2 := by
  rintro k _ ⟨m,ho,hs,hle⟩ hdiv
  apply (count_lt_mersenne k).not_ge
  apply Nat.le_of_dvd _ hdiv
  apply (Set.ncard_pos ((Set.finite_Iic (2^k * mersenne (k+1))).subset
    (fun _ hn => hn.2))).mpr
  exact ⟨m, ⟨by rw [Nat.odd_iff] at ho; omega, hs⟩, hle⟩
