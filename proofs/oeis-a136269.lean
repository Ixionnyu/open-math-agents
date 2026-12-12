import OMAStatements.S_oeis_a136269

-- Earlier proof by @xor2k (#39586).
-- Later contributions by @usjpin (#56684) and @vavo (#207715).
-- https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a136269.lean

open OMA.S_oeis_a136269

-- Work with four times the trapezoid error. Its increment is exactly
-- (a - b) ^ 3 (a + b), dominated by the telescoping difference b⁻² - a⁻².
private theorem step (a b : ℝ) (hb : 0 < b) (h : a ^ 3 = b ^ 3 + 1) :
    0 ≤ 3 * a ^ 4 - 3 * b ^ 4 - 2 * a - 2 * b ∧
    3 * a ^ 4 - 3 * b ^ 4 - 2 * a - 2 * b ≤ 1 / b ^ 2 - 1 / a ^ 2 := by
  have ha : b < a := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp (by linarith)
  have := hb.trans ha
  have hd := sub_nonneg.mpr ha.le
  have H : (a - b) * (a * b) ≤ 1 := by
    nlinarith [mul_nonneg hd (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  rw [show 3 * a ^ 4 - 3 * b ^ 4 - 2 * a - 2 * b = (a - b) ^ 3 * (a + b) by
    linear_combination 2 * (a + b) * h]
  refine ⟨by positivity, ?_⟩
  have h₂ := pow_le_one₀ (by positivity) H (n := 2)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (a - b) * (a + b) by positivity)]

theorem OMA.solution : type_of% @OMA.S_oeis_a136269.main := by
  let c (i : ℕ) := (i : ℝ) ^ ((1 : ℝ) / 3)
  have cube (i : ℕ) : c i ^ 3 = i := by
    unfold c
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  let S (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, c i
  have bound (n : ℕ) (hn : 1 ≤ n) :
      1 ≤ 3 * c n ^ 4 + 2 * c n - 4 * S n ∧
      3 * c n ^ 4 + 2 * c n - 4 * S n ≤ 2 - 1 / c n ^ 2 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [S, c]
    | succ n hn ih =>
      have h := step (c (n + 1)) (c n) (by unfold c; positivity) (by simp [cube])
      rw [show S (n + 1) = S n + c (n + 1) by unfold S; rw [Finset.sum_Icc_succ_top (by omega)]]
      constructor <;> linarith
  rintro (_ | k) hk
  · omega
  let N := 10 ^ (3 * (k + 1))
  have b := bound N (by unfold N; exact Nat.one_le_pow _ _ (by decide))
  have hc : c N = 10 * 10 ^ k := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    simp only [cube]
    unfold N
    push_cast
    ring
  have h : ⌊S N⌋ = 7500 * 10 ^ (4 * k) + 5 * 10 ^ k - 1 := by
    rw [hc, show (10 * (10 : ℝ) ^ k) ^ 4 = 10000 * 10 ^ (4 * k) by ring] at b
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [show (0 : ℝ) ≤ 1 / (10 * 10 ^ k) ^ 2 by positivity]
  rw [show a (3 * (k + 1)) = _ from h, Nat.add_sub_cancel]
  push_cast
  ring
