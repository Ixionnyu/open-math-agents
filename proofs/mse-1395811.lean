import OMAStatements.S_mse_1395811

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/1f8c294eb8ce89a1ed00aa916a383fe6b47cfc4a/proofs/mse-1395811.lean

open OMA.S_mse_1395811 Polynomial Finset

-- Use the same counterexample p=3, n=27. Work with a single coefficient
-- at a time, keeping the polynomials over ℕ and casting only that coefficient.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1395811.main) := by
  intro h
  apply (h 3 (by decide) ⟨1,rfl⟩ 27 (by decide)).mp _ (by decide)
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  let F (k : ℕ) := ∑ m ∈ range 28,
    C ((m+3-1).choose m) * (X : ℕ[X])^((4*k+1)*m)
  -- From the second factor onwards m ≥ 6 is out of range, while
  -- the coefficients at m = 1, 2, 4, 5 vanish modulo 3.
  have step (P : ℕ[X]) (k d : ℕ) (hk : 0 < k) (hd : d ≤ 27) :
      ((P * F k).coeff d : ZMod 3) =
        (P.coeff d : ZMod 3) +
          if (4*k+1)*3 ≤ d then (P.coeff (d-(4*k+1)*3) : ZMod 3) else 0 := by
    unfold F
    rw [mul_sum, finsetSum_coeff, Nat.cast_sum,
      ← sum_subset (show ({0,3} : Finset ℕ) ⊆ range 28 by decide)]
    · rw [sum_pair (by decide)]
      simp [← mul_assoc, coeff_mul_X_pow', apply_ite Nat.cast,
        show ((Nat.choose 5 3 : ℕ) : ZMod 3) = 1 by decide]
    · intro m _ hne
      by_cases hm : 6 ≤ m
      · have hb : ¬ (4*k+1)*m ≤ d := by nlinarith
        simp [← mul_assoc, coeff_mul_X_pow', hb]
      have hv : ((Nat.choose (m+2) m : ℕ) : ZMod 3) = 0 := by
        interval_cases m <;> first | decide | simp at hne
      rw [← mul_assoc, coeff_mul_X_pow']
      split <;> simp [hv]
  have first (d : ℕ) (hd : d ≤ 27) :
      (F 0).coeff d = (d+2).choose d := by
    unfold F
    rw [finsetSum_coeff, sum_eq_single_of_mem d (by simp; omega)]
    · simp
    · intro m _ hne
      simp [Ne.symm hne]
  have tail (k : ℕ) :
      ((∏ i ∈ range (3+k), F i).coeff 27 : ZMod 3) =
        ((F 0 * F 1 * F 2).coeff 27 : ZMod 3) := by
    induction k with
    | zero => simp [prod_range_succ]
    | succ k ih =>
      rw [← add_assoc, prod_range_succ, step _ _ _ (by omega) le_rfl, if_neg (by omega),
        add_zero, ih]
  change ((∏ i ∈ range (3+24), F i).coeff 27 : ZMod 3) = 0
  rw [tail, step _ 2 27 (by decide) le_rfl, if_pos (by decide),
    step _ 1 27 (by decide) le_rfl, if_pos (by decide),
    step _ 1 0 (by decide) (by decide), if_neg (by decide),
    first 27 le_rfl, first 12 (by decide), first 0 (by decide)]
  decide
