import OMAStatements.S_mse_4447984

/-! Retains the binomial construction of the previous proof.
A single vanishing mesh bounds both the spacing and the initial offset.
Previous proof: https://github.com/lefttosolve2/open-math-agents/blob/202260007111954d6fbda7fbc1f284e61b335b41/proofs/mse-4447984.lean -/

open Filter

private lemma binom (a n : ℕ) : ∃ N : ℕ, (1 + a) ^ n = 1 + n * a + a ^ 2 * N := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + n + a * N, ?_⟩
    rw [pow_succ, hN]
    ring

private lemma value (s t : ℕ) : ∃ N : ℕ,
    (((2 ^ s * t : ℕ) : ℝ) + 1 / 2) ^ (2 * (s + 1)) =
      1 / (2 * 2 ^ s) ^ 2 + ((s : ℝ) + 1) / 2 ^ s * t + N := by
  obtain ⟨N, hN⟩ := binom (2 ^ (s + 1) * t) (2 * (s + 1))
  refine ⟨t ^ 2 * N, ?_⟩
  have h : ((1 : ℝ) + 2 ^ (s + 1) * t) ^ (2 * (s + 1)) =
      1 + ((2 * (s + 1) : ℕ) : ℝ) * (2 ^ (s + 1) * t) + (2 ^ (s + 1) * t) ^ 2 * N := by
    exact_mod_cast hN
  rw [show (((2 ^ s * t : ℕ) : ℝ) + 1 / 2) = (1 + 2 ^ (s + 1) * t) / 2 by
    push_cast
    rw [pow_succ]
    ring, div_pow, h, mul_comm 2 (s + 1), pow_mul, pow_succ]
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_mse_4447984.main := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let η := min ε 1 / 2
  have ηpos : 0 < η := half_pos (lt_min hε one_pos)
  have ηε : η ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have ηone : η ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let mesh (s : ℕ) : ℝ := ((s : ℝ) + 1) / 2 ^ s
  have limit : Tendsto mesh atTop (nhds 0) := by
    have H := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
    have H' : Tendsto (fun s : ℕ => 2 * ((((s + 1 : ℕ) : ℝ)) ^ 1 / 2 ^ (s + 1)))
        atTop (nhds 0) := by simpa [Function.comp_def] using H.const_mul 2
    apply H'.congr fun s => ?_
    simp only [mesh, pow_one, pow_succ (2 : ℝ), Nat.cast_add, Nat.cast_one]
    field_simp
  obtain ⟨s, hs⟩ := (limit.eventually (gt_mem_nhds (half_pos ηpos))).exists
  let δ := mesh s
  let c : ℝ := 1 / (2 * 2 ^ s) ^ 2
  have δpos : 0 < δ := by dsimp [δ, mesh]; positivity
  have cpos : 0 < c := by dsimp [c]; positivity
  have D : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hcd : c ≤ δ := by
    dsimp [c, δ, mesh]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) s, mul_nonneg (Nat.cast_nonneg (α := ℝ) s)
      (sq_nonneg ((2 : ℝ) ^ s)), sq_nonneg ((2 : ℝ) ^ s - 1)]
  let u := max (x - η) 0
  have u₀ : 0 ≤ u := le_max_right _ _
  have u₁ : x - η ≤ u := le_max_left _ _
  have u₂ : u ≤ x := max_le (by linarith) hx.1
  have u₃ : u ≤ 1 - η := max_le (by linarith [hx.2]) (by linarith)
  let t := ⌊u / δ⌋₊ + 1
  have hlow : u < δ * t := by
    rw [mul_comm, ← div_lt_iff₀ δpos]
    simpa [t] using Nat.lt_floor_add_one (u / δ)
  have hupp : δ * t ≤ u + δ := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg u₀ δpos.le)) δpos.le
    rw [mul_div_cancel₀ _ δpos.ne'] at h
    simp only [t, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith
  obtain ⟨N, hN⟩ := value s t
  change δ < η / 2 at hs
  refine ⟨c + δ * t, ⟨2 * (s + 1), 2 ^ s * t, by positivity, by positivity, ?_⟩, ?_⟩
  · rw [hN]
    change c + δ * t = Int.fract (c + δ * t + (N : ℝ))
    rw [Int.fract_add_natCast]
    exact (Int.fract_eq_self.mpr ⟨by positivity, by linarith⟩).symm
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
