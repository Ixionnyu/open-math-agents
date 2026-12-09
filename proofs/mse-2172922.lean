import OMAStatements.S_mse_2172922

/-! Retains the first-crossing argument of the previous proof.
Telescoping the increments directly bounds the total rise of the block.
Previous proof: https://github.com/lefttosolve2/open-math-agents/blob/93123675b417c70cc65d16a46fc3b68080e88cf5/proofs/mse-2172922.lean -/

open OMA.S_mse_2172922

private lemma crossing (f : ℕ → ℝ) (K : ℕ) {ε : ℝ} (rise : f 0 + 1 ≤ f K)
    (step : ∀ i < K, f (i + 1) - f i < ε) : ∃ i, Int.fract (f i) < ε := by
  let z : ℤ := ⌊f 0⌋ + 1
  have h₀ : f 0 < (z : ℝ) := by simp [z, Int.lt_floor_add_one]
  have hK : (z : ℝ) ≤ f K := by
    push_cast [z]
    linarith [Int.floor_le (f 0)]
  let ex : ∃ i, (z : ℝ) ≤ f i := ⟨K, hK⟩
  let i := Nat.find ex
  have hi := Nat.find_min' ex hK
  have hpos := (Nat.find_pos ex).mpr h₀.not_ge
  have hprev : f (i - 1) < (z : ℝ) :=
    lt_of_not_ge (Nat.find_min ex (show i - 1 < i by omega))
  have hstep := step (i - 1) (by omega)
  have hz : (z : ℝ) ≤ (⌊f i⌋ : ℝ) := by
    exact_mod_cast Int.le_floor.mpr (Nat.find_spec ex)
  refine ⟨i, ?_⟩
  rw [← Int.self_sub_floor]
  rw [show i - 1 + 1 = i by omega] at hstep
  linarith

theorem OMA.solution : type_of% @OMA.S_mse_2172922.main := by
  intro ε hε B
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  let g := Real.exp ε - Real.exp δ
  have hg : 0 < g := sub_pos.mpr (Real.exp_lt_exp.mpr (by dsimp [δ]; linarith))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (B + 2 : ℝ) ((K + 2 : ℝ) / g))
  have hmB := (le_max_left _ _).trans_lt hm
  have hmG := (div_lt_iff₀ hg).mp ((le_max_right _ _).trans_lt hm)
  have hexp : (m : ℝ) < Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
  let a := Real.exp ((m : ℝ) + δ)
  have ha : 0 < a := Real.exp_pos _
  have hB : (B + 2 : ℝ) < a :=
    hmB.trans (hexp.trans_le (Real.exp_le_exp.mpr (le_add_of_nonneg_right hδ.le)))
  have hgap : (K + 2 : ℝ) < Real.exp ((m : ℝ) + ε) - a := by
    rw [show a = Real.exp ((m : ℝ) + δ) by rfl, Real.exp_add, Real.exp_add, ← mul_sub]
    exact hmG.trans (mul_lt_mul_of_pos_right hexp hg)
  let N := ⌈a⌉₊
  have hN := Nat.le_ceil a
  have hN' := Nat.ceil_lt_add_one ha.le
  have hN₂ : B + 2 ≤ N := by exact_mod_cast (hB.trans_le hN).le
  let f (i : ℕ) := logSum (N + i) - ((m * i : ℕ) : ℝ)
  have step (i : ℕ) (hi : i < K) : δ ≤ f (i + 1) - f i ∧ f (i + 1) - f i < ε := by
    have hpos : 0 < ((N + i + 1 : ℕ) : ℝ) := by positivity
    have hlow : a ≤ ((N + i + 1 : ℕ) : ℝ) := by push_cast; linarith [i.cast_nonneg (α := ℝ)]
    have hup : ((N + i + 1 : ℕ) : ℝ) < Real.exp ((m : ℝ) + ε) := by
      push_cast
      linarith [(Nat.cast_lt (α := ℝ)).mpr hi]
    have hlo := (Real.le_log_iff_exp_le hpos).mpr hlow
    have hhi := (Real.log_lt_iff_lt_exp hpos).mpr hup
    have hs : logSum (N + i + 1) = logSum (N + i) + Real.log ((N + i + 1 : ℕ) : ℝ) :=
      Finset.sum_Icc_succ_top (by omega) _
    push_cast at hlo hhi
    simp only [f, ← Nat.add_assoc, hs, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith only [hlo, hhi]
  have hs : (K : ℝ) * δ ≤ f K - f 0 := by
    have h := Finset.sum_le_sum (s := Finset.range K) (fun i hi => (step i (Finset.mem_range.mp hi)).1)
    rw [← Finset.sum_range_sub f]
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
  obtain ⟨i, hi⟩ := crossing f K (by linarith [(div_lt_iff₀ hδ).mp hK]) (fun i hi => (step i hi).2)
  change Int.fract (logSum (N + i) - ((m * i : ℕ) : ℝ)) < ε at hi
  rw [Int.fract_sub_natCast] at hi
  exact ⟨N + i, by omega, hi⟩
