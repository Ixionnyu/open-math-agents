import OMAStatements.S_mo_463756

-- Earlier proof by @AndrewG179 in PR #173576.
-- https://github.com/lefttosolve2/open-math-agents/blob/03b7b8edbf2a7be48432cf9d90d8a0984c36654a/proofs/mo-463756.lean
open OMA.S_mo_463756

theorem OMA.solution : type_of% @OMA.S_mo_463756.main := by
  intro q
  let r := Real.sqrt 2
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  -- Apply irrationality once, to |q|. Integrality then supplies a unit gap.
  have nz : q.num ^ 2 ≠ 2 * (q.den : ℤ)^2 := by
    intro he
    apply irrational_sqrt_two.ne_rat |q|
    rw [Rat.cast_abs, Real.sqrt_eq_iff_eq_sq (by norm_num) (abs_nonneg _), sq_abs]
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    rw [← mul_pow,hq]
    exact_mod_cast he.symm
  have hg : (1:ℝ) ≤ |(q.num:ℝ)^2 - 2 * (q.den:ℝ)^2| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr nz)
  have sep : 1 / (2:ℝ)^precision q ≤ |(q:ℝ)-r| := by
    by_contra! h
    have hu := abs_lt.mp (h.trans_le (one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^precision q)))
    norm_num at hu
    have sum : |(q:ℝ)+r| < 5 := abs_lt.mpr (by constructor <;> nlinarith [Real.sqrt_nonneg 2])
    rw [← hq, ← hr, mul_pow, ← sub_mul, sq_sub_sq, mul_comm ((q:ℝ)+r), abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (q.den:ℝ))] at hg
    have hp : 5 * (q.den:ℝ)^2 < (2:ℝ)^precision q := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (5*q.den^2)
    apply (not_lt_of_ge hg)
    calc
      _ ≤ 1 / (2:ℝ)^precision q * 5 * (q.den:ℝ)^2 := by gcongr
      _ < 1 := by rw [mul_assoc,one_div_mul_eq_div]; exact (div_lt_one (by positivity)).mpr hp
  have side : (below q = true) ↔ (q:ℝ) < r := by
    unfold r
    rw [← not_le, Real.sqrt_le_iff, not_and_or, not_le, not_le, below, decide_eq_true_eq]
    norm_cast
  have ne := irrational_sqrt_two.ne_rat q
  refine ⟨lt_or_gt_of_ne ne.symm,?_⟩
  rw [if_congr side rfl rfl]
  split <;> rename_i h
  · rw [abs_of_neg (sub_neg.mpr h)] at sep
    change (q:ℝ) + _ ≤ r
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at sep
    change r + _ ≤ (q:ℝ)
    linarith
