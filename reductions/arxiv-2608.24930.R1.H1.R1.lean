import OMAReductions.R_arxiv_2608_24930_R1
import Mathlib

/-!
# Xu Zhang, Conjecture 1.8: two ranges of prime counts

Source: Xu Zhang, https://arxiv.org/pdf/2608.24930, p. 3, Conjecture 1.8.
The parent reduction shows that the sum over composites differs from a
weighted sum over prime pairs `p ≤ q` by a term tending to zero. We treat
the upper estimate for the weighted sum.

The cap `p ≤ q` gives the minimum in the upper prime-counting endpoint.
The lower endpoint is inclusive, so we subtract the count at
`(⌈x⌉₊ - 1) / q`. No product contributes below `q = √x`. Above
`q = √x * log(x)^3`, unique factorization bounds the contribution by
`(C * √x * log(x)^2 + 1) / (√x * log(x)^3)`, which tends to zero.

For motivation only, the prime-density heuristic with `q = t * √x`
gives the weight `4*C/t^2` in the variable `t`. Its integrals from 1 to 2
and from 2 to infinity both equal `2*C`. The two uniform upper estimates
below remain open here.
-/

namespace OMA.R_arxiv_2608_24930_R1_H1_R1

open OMA.S_arxiv_2608_24930 Filter Finset

private theorem counted_gap (lo hi : ℕ) :
    (Nat.primesLE hi \ Nat.primesLE lo).card = Nat.primeCounting hi - Nat.primeCounting lo := by
  rcases le_total lo hi with h | h
  · rw [card_sdiff_of_subset (Nat.primesLE_mono h), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · rw [sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h), card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting h)]

/-- Count a closed product interval without losing products at its left endpoint. -/
private theorem count_inner {a N q : ℕ} (ha : 0 < a) (hq : 0 < q) :
    (∑ _p ∈ (range (q + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ p * q ∧ p * q ≤ N),
      (1 : ℝ) / q) =
      ((Nat.primeCounting (min q (N / q)) - Nat.primeCounting ((a - 1) / q) : ℕ) : ℝ) / q := by
  have eq : (range (q + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ p * q ∧ p * q ≤ N) =
      Nat.primesLE (min q (N / q)) \ Nat.primesLE ((a - 1) / q) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
      le_min_iff, Nat.le_div_iff_mul_le hq, Nat.le_div_iff_mul_le hq]
    by_cases h : p.Prime <;> simp [h]
    omega
  rw [eq, sum_const, nsmul_eq_mul, counted_gap, ← mul_div_assoc, mul_one]

/-- Distinct pairs give distinct products because their smaller factor is the
least prime divisor. Thus each integer in the window carries at most one
weight, bounded here by the reciprocal of the cutoff. -/
private theorem weighted_tail {a N : ℕ} {T : ℝ} (hT : 0 < T) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ T < (q : ℝ)) :
    (∑ q ∈ Q, ∑ _p ∈ (range (q + 1)).filter (fun p : ℕ =>
      p.Prime ∧ a ≤ p * q ∧ p * q ≤ N), (1 : ℝ) / q) ≤ ((Icc a N).card : ℝ) / T := by
  let P := fun q : ℕ => (range (q + 1)).filter (fun p : ℕ =>
    p.Prime ∧ a ≤ p * q ∧ p * q ≤ N)
  let S := Q.sigma P
  have hc : S.card ≤ (Icc a N).card := by
    refine card_le_card_of_injOn (fun i : Σ _ : ℕ, ℕ => i.2 * i.1) ?_ ?_
    · rintro ⟨q, p⟩ hi
      simp only [mem_coe, S, P, mem_sigma, mem_filter, mem_range] at hi
      exact mem_Icc.mpr hi.2.2.2
    · rintro ⟨q, p⟩ hi ⟨r, t⟩ hj he
      simp only [mem_coe, S, P, mem_sigma, mem_filter, mem_range] at hi hj
      change p * q = t * r at he
      obtain ⟨hq, hpq, hp, _⟩ := hi
      obtain ⟨hr, htr, ht, _⟩ := hj
      have ep : p = t := by
        calc
          p = (p * q).minFac :=
            (OMA.R_arxiv_2608_24930_R1.minFac_mul_of_le hp (hQ q hq).1 (by omega)).symm
          _ = (t * r).minFac := by rw [he]
          _ = t := OMA.R_arxiv_2608_24930_R1.minFac_mul_of_le ht (hQ r hr).1 (by omega)
      subst t
      have eq := Nat.eq_of_mul_eq_mul_left hp.pos he
      subst r
      rfl
  rw [sum_sigma']
  change (∑ i ∈ S, (1 : ℝ) / i.1) ≤ _
  calc
    _ ≤ S.card • ((1 : ℝ) / T) := by
      refine sum_le_card_nsmul _ _ _ (fun i hi => ?_)
      have ht := (hQ i.1 (mem_sigma.mp hi).1).2
      exact div_le_div_of_nonneg_left zero_le_one hT ht.le
    _ = (S.card : ℝ) / T := by rw [nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) hT.le

private theorem window_card {C x : ℝ} (hC : 0 < C) (hx : 1 < x) :
    ((Icc ⌈x⌉₊ ⌊upperEndpoint C x⌋₊).card : ℝ) ≤ C * √x * Real.log x ^ 2 + 1 := by
  have hx' : 0 < x := by linarith
  have hu : 0 ≤ upperEndpoint C x := by unfold upperEndpoint; positivity
  have hf := Nat.floor_le hu
  have hc := Nat.le_ceil x
  rw [Nat.card_Icc]
  by_cases h : ⌈x⌉₊ ≤ ⌊upperEndpoint C x⌋₊ + 1
  · rw [Nat.cast_sub h]
    push_cast
    unfold upperEndpoint at hf ⊢
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    positivity

/-- After division by the cutoff the interval length contributes `C / log x`. -/
private theorem tail_limit (C : ℝ) :
    Tendsto (fun x : ℝ => (C * √x * Real.log x ^ 2 + 1) / (√x * Real.log x ^ 3))
      atTop (nhds 0) := by
  have hl := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hs := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  have h := (hl.const_mul C).add (hs.mul (hl.pow 3))
  simp only [mul_zero, zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlx := Real.log_pos hx
  have hsx := Real.sqrt_pos.mpr (show 0 < x by linarith)
  change C * (Real.log x)⁻¹ + (√x)⁻¹ * (Real.log x)⁻¹ ^ 3 = _
  field_simp

private theorem below_sqrt {x : ℝ} {N q : ℕ} (h : (q : ℝ) < √x) :
    (∑ _p ∈ (range (q + 1)).filter (fun p : ℕ =>
      p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ N), (1 : ℝ) / q) = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨pq, _, low, _⟩ := mem_filter.mp hp
  have hpq : p ≤ q := Nat.le_of_lt_succ (mem_range.mp pq)
  have hsq : ⌈x⌉₊ ≤ q ^ 2 := by rw [sq]; exact low.trans (Nat.mul_le_mul_right q hpq)
  have hx : x ≤ (q : ℝ) ^ 2 := (Nat.le_ceil x).trans (by exact_mod_cast hsq)
  exact (h.not_ge (Real.sqrt_le_iff.mpr ⟨by positivity, hx⟩)).elim

private theorem split_ranges (x T : ℝ) (Q : Finset ℕ) (f g : ℕ → ℝ)
    (he : ∀ q ∈ Q, f q = g q)
    (hz : ∀ q ∈ Q, (q : ℝ) < √x → f q = 0) :
    (∑ q ∈ Q, f q) =
      (∑ q ∈ Q.filter (fun q : ℕ => √x ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * √x), g q) +
      (∑ q ∈ Q.filter (fun q : ℕ => 2 * √x < (q : ℝ) ∧ (q : ℝ) ≤ T), g q) +
      ∑ q ∈ Q.filter (fun q : ℕ => 2 * √x < (q : ℝ) ∧ T < (q : ℝ)), f q := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rcases lt_or_ge (q : ℝ) (√x) with h | h
  · have h' : (q : ℝ) ≤ 2 * √x := by linarith [Real.sqrt_nonneg x]
    simp [h.not_ge, h'.not_gt, hz q hq h]
  rcases le_or_gt (q : ℝ) (2 * √x) with k | k
  · simp [h, k, k.not_gt, he q hq]
  rcases le_or_gt (q : ℝ) T with ht | ht
  · simp [k, k.not_ge, ht, ht.not_gt, he q hq]
  · simp [k, k.not_ge, ht, ht.not_ge]

/-- Near the diagonal, with larger prime factor between `√x` and `2 * √x`. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    (∑ q ∈ (Nat.primesLE ⌊upperEndpoint C x⌋₊).filter (fun q : ℕ =>
      √x ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * √x),
      ((Nat.primeCounting (min q (⌊upperEndpoint C x⌋₊ / q)) -
        Nat.primeCounting ((⌈x⌉₊ - 1) / q) : ℕ) : ℝ) / q) ≤ 2 * C + ε

/-- Larger prime factor strictly above `2 * √x` but at most `√x * log(x)^3`. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    (∑ q ∈ (Nat.primesLE ⌊upperEndpoint C x⌋₊).filter (fun q : ℕ =>
      2 * √x < (q : ℝ) ∧ (q : ℝ) ≤ √x * Real.log x ^ 3),
      ((Nat.primeCounting (min q (⌊upperEndpoint C x⌋₊ / q)) -
        Nat.primeCounting ((⌈x⌉₊ - 1) / q) : ℕ) : ℝ) / q) ≤ 2 * C + ε

theorem main : H1 → H2 → OMA.R_arxiv_2608_24930_R1.H1 := by
  intro h1 h2 C hC ε hε
  have e : 0 < ε / 3 := by positivity
  have hlim := (tail_limit C).eventually (gt_mem_nhds e)
  filter_upwards [h1 C hC (ε / 3) e, h2 C hC (ε / 3) e, hlim,
    eventually_gt_atTop (1 : ℝ)] with x hlo hmid herr hx
  let N := ⌊upperEndpoint C x⌋₊
  let Q := Nat.primesLE N
  let T := √x * Real.log x ^ 3
  let f (q : ℕ) := ∑ _p ∈ (range (q + 1)).filter (fun p : ℕ =>
    p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ N), (1 : ℝ) / q
  let g (q : ℕ) := ((Nat.primeCounting (min q (N / q)) -
    Nat.primeCounting ((⌈x⌉₊ - 1) / q) : ℕ) : ℝ) / q
  have hx' : 0 < x := by linarith
  have he : ∀ q ∈ Q, f q = g q :=
    fun _ hq => count_inner (Nat.ceil_pos.mpr hx') (Nat.prime_of_mem_primesLE hq).pos
  have hz : ∀ q ∈ Q, (q : ℝ) < √x → f q = 0 := fun _ _ h => below_sqrt h
  let W := Q.filter (fun q : ℕ => 2 * √x < (q : ℝ) ∧ T < (q : ℝ))
  have hW : ∀ q ∈ W, q.Prime ∧ T < (q : ℝ) :=
    fun _ hq => ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
  have hT : 0 < T := by
    have := Real.log_pos hx
    unfold T
    positivity
  have tail : (∑ q ∈ W, f q) ≤ ε / 3 := by
    refine (weighted_tail (a := ⌈x⌉₊) (N := N) hT W hW).trans ?_
    refine (div_le_div_of_nonneg_right (window_card hC hx) hT.le).trans ?_
    exact le_of_lt herr
  change (∑ q ∈ Q, f q) ≤ 4 * C + ε
  rw [split_ranges x T Q f g he hz]
  calc
    _ ≤ (2 * C + ε / 3) + (2 * C + ε / 3) + ε / 3 := add_le_add (add_le_add hlo hmid) tail
    _ = _ := by ring

end OMA.R_arxiv_2608_24930_R1_H1_R1
