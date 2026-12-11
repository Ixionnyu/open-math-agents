import OMAStatements.S_mse_2692080

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/694fff9c979c91f4c43591c9991f8e21d3575128/proofs/mse-2692080.lean

open Real

private noncomputable def term (k : ℕ) : ℝ :=
  exp (-((k + 1 : ℕ) : ℝ)) /
    (((k + 1 : ℕ) : ℝ) ^ (k + 1) * sqrt ((k + 1 : ℕ) : ℝ))

-- One Taylor upper bound suffices for both sides of the comparison.
private lemma e_upper : exp 1 ≤ 2.718281828459045236 := by
  have h := (abs_le.mp (exp_bound (x := 1) (n := 21) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma lower (k : ℕ) (s : ℝ) (hs : 0 ≤ s ∧ ((k + 1 : ℕ) : ℝ) ≤ s ^ 2) :
    1 / (2.718281828459045236 ^ (k + 1) *
      (((k + 1 : ℕ) : ℝ) ^ (k + 1) * s)) ≤ term k := by
  unfold term
  rw [exp_neg, ← exp_one_pow, ← one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (exp_pos 1).le e_upper _)
      (mul_le_mul_of_nonneg_left (sqrt_le_iff.2 hs) (by positivity)) (by positivity) (by positivity))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2692080.main) := by
  intro h
  change (∑' k : ℕ, term k) = _ at h
  have lo := exp_one_gt_d9
  have hi := e_upper
  have den : 0 < 2 * (130 - 4 * exp 1 + 33 * exp 1 ^ 2) := by nlinarith
  by_cases hs : Summable term
  · -- The proposed value is below the rational cutoff. The first ten terms exceed it.
    have upper : (∑' k, term k) < 0.392904938377913224 := by
      rw [h, div_lt_iff₀ den]
      have hq := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi)
        (show 0 ≤ exp 1 + 2.718281828459045236 - 2 by linarith)
      nlinarith only [hi,hq]
    have bound := (hs.sum_le_tsum (Finset.range 10) fun k _ => by unfold term; positivity).trans_lt upper
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at bound
    have h₀ := lower 0 1 (by norm_num)
    have h₁ := lower 1 1.414213562373095049 (by norm_num)
    have h₂ := lower 2 1.732050807568877294 (by norm_num)
    have h₃ := lower 3 2 (by norm_num)
    have h₄ := lower 4 2.23606797749979 (by norm_num)
    have h₅ := lower 5 2.44948974278318 (by norm_num)
    have h₆ := lower 6 2.645751311065 (by norm_num)
    have h₇ := lower 7 2.828427124747 (by norm_num)
    have h₈ := lower 8 3 (by norm_num)
    have h₉ := lower 9 3.162277660169 (by norm_num)
    norm_num at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    linarith only [bound,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]
  · rw [tsum_eq_zero_of_not_summable hs] at h
    exact (ne_of_lt (div_pos (by nlinarith) den)) h
