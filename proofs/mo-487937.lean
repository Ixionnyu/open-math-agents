import OMAStatements.S_mo_487937

/- Swaps a triangular sum and applies the standard binomial-sum identity twice.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/e2d75b3bf7c5b49f764e6f5e9c4a11cf78a1215a/proofs/mo-487937.lean -/

-- Credit: @marcusbuffett

open Finset Polynomial OMA.S_mo_487937

private lemma shifted_hockey_stick (a k n : ℕ) (hak : a ≤ k) :
    ∑ t ∈ range (n + 1), (t + a).choose k = (n + a + 1).choose (k + 1) := by
  rw [← Nat.sum_Icc_choose, range_eq_Ico, sum_Ico_add' (fun t => t.choose k) 0 (n + 1) a, zero_add,
    show n + 1 + a = n + a + 1 by omega, Ico_add_one_right_eq_Icc]
  symm
  apply sum_subset
  · intro j hj
    simp only [mem_Icc] at *
    omega
  · intro j hj hj'
    apply Nat.choose_eq_zero_of_lt
    simp only [mem_Icc] at *
    omega

private lemma gs (m i : ℕ) :
    ∑ t ∈ range (i + 1), (i + 1 - t) * (t + m).choose (2 * m) = (i + m + 2).choose (2 * m + 2) := by
  calc
    _ = ∑ t ∈ range (i + 1), ∑ _ ∈ Icc t i, (t + m).choose (2 * m) := by
      simp
    _ = ∑ u ∈ range (i + 1), ∑ t ∈ range (u + 1), (t + m).choose (2 * m) := by
      apply sum_comm'
      intro t u
      simp only [mem_range, mem_Icc]
      omega
    _ = _ := by
      simp_rw [shifted_hockey_stick m (2 * m) _ (by omega)]
      simpa [add_assoc] using shifted_hockey_stick (m + 1) (2 * m + 1) i (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_487937.main := by
  intro n; induction' n using Nat.strong_induction_on with n ih
  intro k; rcases n with _ | i
  · rcases k with _ | k
    · simp [rho]
    · rw [rho, coeff_one, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [rho, Fin.sum_univ_eq_sum_range (fun j => C ((j : ℤ) + 1) * X * rho (i - j))]
    rcases k with _ | m
    · simp [mul_assoc]
    · simp only [coeff_add, coeff_one, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_mul,
        if_neg m.succ_ne_zero, zero_add]
      have hsum : (∑ j ∈ Finset.range (i + 1), ((j : ℤ) + 1) * (rho (i - j)).coeff m) =
          ∑ j ∈ Finset.range (i + 1), (((j + 1) * (i - j + m).choose (2 * m) : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          rw [ih (i - j) (by simp at hj; omega)]; push_cast; ring
      have hkey : (∑ j ∈ Finset.range (i + 1), (j + 1) * (i - j + m).choose (2 * m)) =
          (i + m + 2).choose (2 * m + 2) := by
        rw [← gs m i, ← Finset.sum_range_reflect]
        exact Finset.sum_congr rfl fun j hj => by
          simp at hj
          rw [show i + 1 - 1 - j = i - j by omega, show i - (i - j) = j by omega, show i - j + 1 = i + 1 - j by omega]
      rw [hsum, ← Nat.cast_sum, hkey]
      congr 2; omega
