import OMAStatements.S_mo_293821

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/fed25fef9d3f908a27d7e318c88682d610854df7/proofs/mo-293821.lean

open Finset

-- Keep ivillar's bit-complement identity, but sum it only on the central
-- interval [2^k-n,n), which is already stable under complementation.
theorem OMA.solution : type_of% @OMA.S_mo_293821.main := by
  intro a h0 h1 _ rec
  let w (i : ℕ) := (Nat.digits 2 i).sum
  have digit (i : ℕ) : w i = i % 2 + w (i / 2) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [w]
    simp only [w, Nat.digits_def' (by decide : 1 < 2) hi, List.sum_cons]
  have complement (k i : ℕ) (hi : i < 2^k) : w i + w (2^k-1-i) = k := by
    induction k generalizing i with
    | zero =>
      have : i = 0 := by omega
      simp [w, this]
    | succ k ih =>
      rw [pow_succ'] at hi ⊢
      have h := ih (i/2) (by omega)
      rw [digit i, digit (2*2^k-1-i), show (2*2^k-1-i)/2 = 2^k-1-i/2 by omega]
      omega
  have all (n : ℕ) : a n = ∑ i ∈ range n, w i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 2
      · interval_cases n <;> simp [h0, h1, w]
      have ex : ∃ k, n ≤ 2^k := ⟨n, Nat.lt_two_pow_self.le⟩
      let k := Nat.find ex
      have hn : n ≤ 2^k := Nat.find_spec ex
      have hk : 1 ≤ k := by
        by_contra! h
        rw [show k = 0 by omega] at hn
        omega
      have low : 2^(k-1) < n := not_le.mp (Nat.find_min ex (show k-1 < k by omega))
      have hp : 2^k = 2 * 2^(k-1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      let m := 2^k-n
      have hm : m < n := by dsimp [m]; omega
      have hlen : n-m = 2*(n-2^(k-1)) := by dsimp [m]; omega
      have symm := sum_Ico_reflect w m (show n ≤ (2^k-1)+1 by omega)
      rw [show 2^k-1+1 = 2^k by omega, show 2^k-m = n by dsimp [m]; omega] at symm
      have twice : 2 * (∑ i ∈ Ico m n, w i) = 2 * (k * (n-2^(k-1))) := by
        rw [two_mul]
        conv_lhs => rhs; rw [← symm]
        rw [← sum_add_distrib, sum_congr rfl
          (fun i hi => complement k i ((mem_Ico.mp hi).2.trans_le hn))]
        rw [sum_const, Nat.card_Ico, smul_eq_mul, hlen]
        ring
      rw [rec k n hk low hn, ih _ hm, ← sum_range_add_sum_Ico w hm.le]
      rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) twice]
  exact fun n => all (n+1)
