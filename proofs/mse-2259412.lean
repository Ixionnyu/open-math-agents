import OMAStatements.S_mse_2259412

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/1f8c294eb8ce89a1ed00aa916a383fe6b47cfc4a/proofs/mse-2259412.lean

open OMA.S_mse_2259412 Filter Finset

-- Along p ∣ n+2 the valuation of (n+1)! is strictly smaller than that of
-- every later summand. Thus at most one such n can have p^(n+2) ∣ a n.
private theorem rare (p : ℕ) (hp : p.Prime) :
    ∀ᶠ n in atTop, p ∣ n+2 → ¬ p^(n+2) ∣ a n := by
  by_cases h : ∃ n, p ∣ n+2 ∧ p^(n+2) ∣ a n
  · obtain ⟨n, hd, hn⟩ := h
    filter_upwards [eventually_gt_atTop n] with m hm _ hbig
    let e := (n+1).factorial.factorization p
    have he : e ≤ n+1 := (Nat.factorization_factorial_le_div_pred hp _).trans (Nat.div_le_self _ _)
    have hpow (k) := hp.pow_dvd_iff_le_factorization (k := k) (Nat.factorial_ne_zero (n+1))
    have hx : p^(e+1) ∣ (n+2).factorial := by
      rw [pow_succ', Nat.factorial_succ]
      exact Nat.mul_dvd_mul hd ((hpow e).mpr le_rfl)
    have ha := (pow_dvd_pow p (by omega : e+1 ≤ m+2)).trans hbig
    have hb := (pow_dvd_pow p (by omega : e+1 ≤ n+2)).trans hn
    have cut (k) : a k = ∑ i ∈ Ico 1 (k+1), i.factorial := by unfold a; congr 1
    rw [cut, ← sum_Ico_consecutive _ (by omega : 1 ≤ n+2) (by omega : n+2 ≤ m+1),
        sum_Ico_succ_top (by omega : 1 ≤ n+1), ← cut] at ha
    have ht : p^(e+1) ∣ ∑ i ∈ Ico (n+2) (m+1), i.factorial :=
      dvd_sum fun i hi => hx.trans (Nat.factorial_dvd_factorial (mem_Ico.mp hi).1)
    exact Nat.not_succ_le_self e ((hpow _).mp ((Nat.dvd_add_right hb).mp ((Nat.dvd_add_left ht).mp ha)))
  · exact Eventually.of_forall fun n hd hn => h ⟨n,hd,hn⟩

theorem OMA.solution : type_of% @OMA.S_mse_2259412.main := by
  intro hf
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_all_finite hf).mpr fun p hp => rare p hp.1)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Nat.eventually_pow_lt_factorial_sub B.factorial 1)
  let n := B.factorial * (N+K+3) - 2
  have := Nat.le_mul_of_pos_left (N+K+3) (Nat.factorial_pos B)
  have hh : n+2 = B.factorial * (N+K+3) := by unfold n; omega
  have hn : 1 ≤ n := by omega
  have hl : n.factorial ≤ a n := single_le_sum (f := Nat.factorial) (by intros; omega)
    (mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hd : a n ∣ B.factorial^(n+1) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hpk
    cases k with
    | zero => simp
    | succ k =>
      have hd := (dvd_pow_self p k.succ_ne_zero).trans hpk
      have hm := Nat.dvd_factorial hp.pos (hB ⟨hp,n,hn,hd⟩)
      refine (pow_dvd_pow p ?_).trans (pow_dvd_pow_of_dvd hm _)
      by_contra! h
      exact hN n (by omega) p ⟨hp,n,hn,hd⟩ (hm.trans ⟨_, hh⟩)
        ((pow_dvd_pow p (by omega)).trans hpk)
  exact (not_lt_of_ge (hl.trans (Nat.le_of_dvd (by positivity) hd)))
    (by simpa using hK (n+1) (by omega))
