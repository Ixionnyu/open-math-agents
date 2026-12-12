import OMAStatements.S_arxiv_2511_03861
import Mathlib

/-!
# Two arithmetic statistics for ternary digits of powers of two

Christian Roettger and Xuyi Ren, *Ternary Digits of Powers of Two*, §1,
Conjecture C1, p. 2, https://arxiv.org/pdf/2511.03861.

Write N = 2^n, L = 1 + floor(log₃ N), K = floor(√L) and M = floor(N / 3^K).
The discarded least significant positions affect each frequency by at most
K/L ≤ 1/K. If cᵢ counts occurrences in the remaining word, Legendre's
identity gives M − 2ν₃(M!) = c₁ + 2c₂. The adjacent parity signs (−1)^floor(M/3^j)
have correlation sum (L−K) − 2c₁, including the final quotient zero.

H1 asks only for the mean digit via a factorial valuation. H2 asks for
a correlation of binary signs, which cannot distinguish zeros from twos.
For instance the ternary words 20 and 11 have equal means but different
correlations, while 20 and 22 have equal correlations but different means.
Both limits remain as hypotheses. The estimates below apply at each exponent,
so no averaging across distinct powers of two is needed.
-/

namespace OMA.R_arxiv_2511_03861_R1

open Filter Finset OMA.S_arxiv_2511_03861

/-- Legendre's identity recovers the first moment of every finite ternary word. -/
private lemma counts (a : ℕ) :
    let l := Nat.digits 3 a
    l.count 0 + l.count 1 + l.count 2 = l.length ∧
      l.count 1 + 2 * l.count 2 = a - 2 * a.factorial.factorization 3 := by
  have leg := Nat.sub_one_mul_factorization_factorial (n := a) Nat.prime_three
  have hd : a - 2 * a.factorial.factorization 3 = (Nat.digits 3 a).sum := by
    have := Nat.digit_sum_le 3 a
    omega
  rw [hd]
  generalize he : Nat.digits 3 a = l
  have bound : ∀ i ∈ l, i < 3 := by
    rw [← he]
    exact fun i hi => Nat.digits_lt_base (by decide) hi
  clear he
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := ih (fun j hj => bound j (by simp [hj]))
    have hi := bound i (by simp)
    interval_cases i <;> simp <;> omega

/-- For q = 3q' + r, the signs of q and q' differ exactly when r = 1.
The quotient chain includes the final comparison with zero. -/
private lemma correlation (a : ℕ) :
    let l := Nat.digits 3 a
    (∑ j ∈ range l.length, if (a / 3 ^ j) % 2 = (a / 3 ^ (j+1)) % 2
      then (1 : ℝ) else -1) = (l.length : ℝ) - 2 * l.count 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hz : a = 0
    · simp [hz]
    have h := ih (a / 3) (by omega)
    dsimp only at h ⊢
    rw [Nat.digits_eq_cons_digits_div (by decide) hz, List.length_cons,
      sum_range_succ', List.count_cons]
    simp only [Nat.div_div_eq_div_mul, ← pow_succ', pow_zero, Nat.div_one] at h ⊢
    rw [h]
    have alt : a % 2 = a / 3 % 2 ↔ a % 3 ≠ 1 := by omega
    by_cases ha : a % 3 = 1 <;> simp [alt, ha] <;> ring

/-- Truncating the quotient chain corresponds to dropping low digits. -/
private lemma truncate (a k : ℕ) :
    Nat.digits 3 (a / 3 ^ k) = (Nat.digits 3 a).drop k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    by_cases hz : a = 0
    · simp [hz]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih, Nat.digits_eq_cons_digits_div (by decide) hz]
    simp

/-- The omitted fraction is at most 1/K, uniformly in the integer being sampled. -/
private lemma negligible (L : ℕ → ℕ) (hl : Tendsto L atTop atTop) :
    Tendsto (fun n => (Nat.sqrt (L n) : ℝ) / L n) atTop (nhds 0) := by
  have hk : Tendsto (fun n => Nat.sqrt (L n)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hl.eventually_ge_atTop (b * b)] with n hn
    exact Nat.le_sqrt.mpr hn
  have lim : Tendsto (fun n => (Nat.sqrt (L n) : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_natCast_atTop_atTop.comp hk).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => by positivity) (fun n => ?_)
  by_cases h : L n = 0
  · simp [h]
  have hL : 0 < (L n : ℝ) := by positivity
  have hK : 0 < (Nat.sqrt (L n) : ℝ) := by
    exact_mod_cast Nat.le_sqrt.mpr (show 1 * 1 ≤ L n by omega)
  rw [← one_div, div_le_div_iff₀ hL hK, one_mul]
  exact_mod_cast Nat.sqrt_le (L n)

/-- Removing k low positions changes any count by between zero and k. -/
private lemma truncation_error (a k d : ℕ) :
    (Nat.digits 3 (a / 3 ^ k)).count d ≤ (Nat.digits 3 a).count d ∧
    (Nat.digits 3 a).count d ≤ (Nat.digits 3 (a / 3 ^ k)).count d + k := by
  rw [truncate]
  have eq := congrArg (List.count d) (List.take_append_drop k (Nat.digits 3 a))
  rw [List.count_append] at eq
  have le := List.count_le_length (a := d) (l := (Nat.digits 3 a).take k)
  rw [List.length_take] at le
  omega

/-- A second-order asymptotic for the 3-adic valuation of M!. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    let L := Nat.log 3 (2 ^ n) + 1
    let M := 2 ^ n / 3 ^ Nat.sqrt L
    ((M - 2 * M.factorial.factorization 3 : ℕ) : ℝ) / L) atTop (nhds 1)

/-- Lag-one sign correlation of the successive division quotients. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    let L := Nat.log 3 (2 ^ n) + 1
    let K := Nat.sqrt L
    let M := 2 ^ n / 3 ^ K
    (∑ j ∈ range (L - K), if (M / 3 ^ j) % 2 = (M / 3 ^ (j+1)) % 2
      then (1 : ℝ) else -1) / L) atTop (nhds (1 / 3 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_03861.main := by
  intro h₁ h₂ d
  unfold H1 at h₁
  unfold H2 at h₂
  let L (n : ℕ) := Nat.log 3 (2 ^ n) + 1
  let K (n : ℕ) := Nat.sqrt (L n)
  let M (n : ℕ) := 2 ^ n / 3 ^ K n
  let D (n : ℕ) := Nat.digits 3 (M n)
  let F (i n : ℕ) := ((D n).count i : ℝ) / L n
  have length (n : ℕ) : (Nat.digits 3 (2 ^ n)).length = L n :=
    Nat.length_digits _ _ (by decide) (by positivity)
  have short (n : ℕ) : (D n).length = L n - K n := by
    unfold D M
    rw [truncate, List.length_drop, length]
  have hl : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have h := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)
    filter_upwards [h.eventually_ge_atTop (3 ^ b)] with n hn
    exact (Nat.le_log_of_pow_le (by decide : 1 < 3) hn).trans (Nat.le_succ _)
  have loss : Tendsto (fun n => (K n : ℝ) / L n) atTop (nhds 0) := negligible L hl
  -- The remaining length is asymptotic to the original length.
  have total : Tendsto (fun n => ((D n).length : ℝ) / L n) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub loss
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    have hL : (L n : ℝ) ≠ 0 := by unfold L; positivity
    rw [short, Nat.cast_sub (Nat.sqrt_le_self (L n)), sub_div, div_self hL]
  have first : Tendsto (fun n => F 1 n + 2 * F 2 n) atTop (nhds 1) := by
    apply h₁.congr'
    filter_upwards with n
    change ((M n - 2 * (M n).factorial.factorization 3 : ℕ) : ℝ) / L n = _
    rw [← (counts (M n)).2]
    push_cast
    unfold F D
    ring
  have second : Tendsto (fun n => ((D n).length : ℝ) / L n - 2 * F 1 n)
      atTop (nhds (1 / 3 : ℝ)) := by
    apply h₂.congr'
    filter_upwards with n
    change (∑ j ∈ range (L n - K n),
      if (M n / 3 ^ j) % 2 = (M n / 3 ^ (j+1)) % 2 then (1 : ℝ) else -1) / L n = _
    rw [← short]
    unfold F D
    rw [correlation]
    ring
  -- Invert the two scalar identities and the total count.
  have one : Tendsto (F 1) atTop (nhds (1 / 3 : ℝ)) := by
    convert! (total.sub second).div_const 2 using 1
    · funext n; ring
    · norm_num
  have two : Tendsto (F 2) atTop (nhds (1 / 3 : ℝ)) := by
    convert! (first.sub one).div_const 2 using 1
    · funext n; ring
    · norm_num
  have zero : Tendsto (F 0) atTop (nhds (1 / 3 : ℝ)) := by
    convert! (total.sub one).sub two using 1
    · funext n
      have hc : (D n).count 0 + (D n).count 1 + (D n).count 2 = (D n).length :=
        (counts (M n)).1
      unfold F
      rw [← hc]
      push_cast
      ring
    · norm_num
  have hd : Tendsto (F d.val) atTop (nhds (1 / 3 : ℝ)) := by
    fin_cases d
    · exact zero
    · exact one
    · exact two
  -- Restore the discarded positions using a uniform squeeze.
  have upper := hd.add loss
  rw [add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd upper ?_ ?_
  · intro n
    unfold ternaryFrequency F
    simp only [length]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (truncation_error (2 ^ n) (K n) d.val).1) (by positivity)
  · intro n
    unfold ternaryFrequency F
    simp only [length, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (truncation_error (2 ^ n) (K n) d.val).2

end OMA.R_arxiv_2511_03861_R1
