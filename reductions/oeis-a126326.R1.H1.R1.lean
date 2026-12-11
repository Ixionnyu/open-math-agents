import OMAReductions.R_oeis_a126326_R1

/- For the recurrence of https://github.com/lefttosolve2/open-math-agents/pull/125829
   we exclude products of seeds alone, products with at most two nonunit factors,
   and all products using only generated terms with fewer than eight factors.
   Every divisor from the last 66 pairs is excluded. A mixed product needs at least
   two generated terms. A product without seeds must include a Y with large 2-adic
   valuation. We use positive differences of cubic recurrences, very short
   intervals for logarithms of X and Y, and restrictions at the primes 2 and 3.
   Recurrence, spectral and valuation lemmas adapt our companion argument in
   https://github.com/Ixionnyu/open-math-agents/blob/1c5bbaa3694dd6ba47a515a7c6c990d7478d6d8a/reductions/oeis-a126326.R1.H2.R1.lean -/

namespace OMA.Product126326

/-- Isolating the root near 3.086 leaves an error growing at most as its half-power.
The constant `A` is determined by the first three recurrence values. -/
theorem cubic_spectral_estimate (u : ℕ → ℝ) {r A M : ℝ}
    (hrlo : 3086 / 1000 ≤ r) (hrhi : r ≤ 3087 / 1000)
    (hroot : r ^ 3 = 2 * r ^ 2 + 4 * r - 2)
    (hrec : ∀ k, u (k + 3) = 2 * u (k + 2) + 4 * u (k + 1) - 2 * u k)
    (hA : (3 * r ^ 2 - 4 * r - 4) * A =
      u 2 - (2 - r) * u 1 + (r ^ 2 - 2 * r - 4) * u 0)
    (h0 : |u 0 - A| ≤ M) (h1 : |u 1 - A * r| ≤ M * (r / 2)) (k : ℕ) :
    |u k - A * r ^ k| ≤ M * (r / 2) ^ k := by
  let g := r / 2
  let v (k : ℕ) := u k - A * r ^ k
  let w (k : ℕ) := v (k + 2) - (2 - r) * v (k + 1) + (r ^ 2 - 2 * r - 4) * v k
  have hr : 0 ≤ r := by linarith
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans h0
  have hP : 0 ≤ r - 2 := by linarith
  have hPneg : 2 - r ≤ 0 := by linarith
  have hQ : 0 ≤ 4 + 2 * r - r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hrhi hr]
  have hdom : (r - 2) * g + (4 + 2 * r - r ^ 2) ≤ g ^ 2 := by
    dsimp [g]
    nlinarith [mul_le_mul_of_nonneg_right hrlo hr]
  have vrec (j : ℕ) : v (j + 3) = 2 * v (j + 2) + 4 * v (j + 1) - 2 * v j := by
    simp only [v, hrec, pow_add, pow_one, hroot]
    ring
  have wzero : w 0 = 0 := by
    simp only [w, v, zero_add, pow_zero, pow_one, mul_one]
    linear_combination -hA
  have wstep (j : ℕ) : w (j + 1) = r * w j := by
    change v (j + 3) - (2 - r) * v (j + 2) + (r ^ 2 - 2 * r - 4) * v (j + 1) =
      r * (v (j + 2) - (2 - r) * v (j + 1) + (r ^ 2 - 2 * r - 4) * v j)
    rw [vrec]
    linear_combination -v j * hroot
  have wvanish (j : ℕ) : w j = 0 := by
    induction j with
    | zero => exact wzero
    | succ j ih => rw [wstep, ih, mul_zero]
  have vshort (j : ℕ) : v (j + 2) = (2 - r) * v (j + 1) + (4 + 2 * r - r ^ 2) * v j := by
    have h := wvanish j
    dsimp only [w] at h
    linear_combination h
  have hbounds (j : ℕ) : |v j| ≤ M * g ^ j ∧ |v (j + 1)| ≤ M * g ^ (j + 1) := by
    induction j with
    | zero => exact ⟨by simpa [v] using h0, by simpa [v, g] using h1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change |v (j + 2)| ≤ M * g ^ (j + 2)
      rw [vshort]
      calc
        |(2 - r) * v (j + 1) + (4 + 2 * r - r ^ 2) * v j| ≤
            |(2 - r) * v (j + 1)| + |(4 + 2 * r - r ^ 2) * v j| :=
          abs_add_le _ _
        _ = (r - 2) * |v (j + 1)| + (4 + 2 * r - r ^ 2) * |v j| := by
          simp only [abs_mul, abs_of_nonpos hPneg, abs_of_nonneg hQ, neg_sub]
        _ ≤ (r - 2) * (M * g ^ (j + 1)) + (4 + 2 * r - r ^ 2) * (M * g ^ j) :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 hP) (mul_le_mul_of_nonneg_left ih.1 hQ)
        _ = (M * g ^ j) * ((r - 2) * g + (4 + 2 * r - r ^ 2)) := by
          rw [pow_succ g j]
          ring
        _ ≤ (M * g ^ j) * g ^ 2 := mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = M * g ^ (j + 2) := by rw [pow_add]; ring
  exact (hbounds k).1

theorem exists_spectral_root :
    ∃ r : ℝ, 3086130 / 1000000 ≤ r ∧ r ≤ 3086131 / 1000000 ∧
      r ^ 3 = 2 * r ^ 2 + 4 * r - 2 := by
  let f (z : ℝ) := z ^ 3 - 2 * z ^ 2 - 4 * z + 2
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hend : (0 : ℝ) ∈ Set.Icc (f (3086130 / 1000000)) (f (3086131 / 1000000)) := by
    norm_num [Set.mem_Icc, f]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (by norm_num) hcont.continuousOn hend
  exact ⟨r, hr.1, hr.2, by dsimp [f] at hfr; linarith⟩

private theorem bounds_from_spectral_error (u : ℕ → ℝ) {r A M lower upper : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hLower : lower < A - M / 8) (hUpper : A + M / 8 < upper)
    {k : ℕ} (hk : 3 ≤ k) (hError : |u k - A * r ^ k| ≤ M * (r / 2) ^ k) :
    lower * r ^ k < u k ∧ u k < upper * r ^ k := by
  have htwo : (8 : ℝ) ≤ 2 ^ k := by
    calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hprod : 0 ≤ M * r ^ k := mul_nonneg hM (pow_nonneg hr.le _)
  have hsmall : M * (r / 2) ^ k ≤ (M / 8) * r ^ k := by
    calc
      M * (r / 2) ^ k = M * r ^ k / 2 ^ k := by rw [div_pow, mul_div_assoc]
      _ ≤ M * r ^ k / 8 := div_le_div_of_nonneg_left hprod (by norm_num) htwo
      _ = (M / 8) * r ^ k := by ring
  obtain ⟨hleft, hright⟩ := abs_le.mp (hError.trans hsmall)
  have hlo := mul_lt_mul_of_pos_right hLower (pow_pos hr k)
  have hhi := mul_lt_mul_of_pos_right hUpper (pow_pos hr k)
  constructor <;> linarith only [hleft, hright, hlo, hhi]

theorem cubic_x_bounds (u : ℕ → ℝ) {r : ℝ}
    (hrlo : 3086130 / 1000000 ≤ r) (hrhi : r ≤ 3086131 / 1000000)
    (hroot : r ^ 3 = 2 * r ^ 2 + 4 * r - 2)
    (hrec : ∀ k, u (k + 3) = 2 * u (k + 2) + 4 * u (k + 1) - 2 * u k)
    (h0 : u 0 = 15620) (h1 : u 1 = 48364) (h2 : u 2 = 149028) {k : ℕ} (hk : 3 ≤ k) :
    15650 * r ^ k < u k ∧ u k < 15662 * r ^ k := by
  let D := 3 * r ^ 2 - 4 * r - 4
  let N := 149028 - (2 - r) * 48364 + (r ^ 2 - 2 * r - 4) * 15620
  let A := N / D
  have hr : 0 < r := by linarith
  have hslo : ((3086130 / 1000000 : ℝ) ^ 2) ≤ r ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hrlo 2
  have hshi : r ^ 2 ≤ ((3086131 / 1000000 : ℝ) ^ 2) :=
    pow_le_pow_left₀ hr.le hrhi 2
  have hD : 0 < D := by dsimp [D]; nlinarith only [hrhi, hslo]
  have hAlo : 15655 < A := (lt_div_iff₀ hD).mpr (by
    dsimp [D, N]; nlinarith only [hrlo, hrhi, hslo, hshi])
  have hAhi : A < 15656 := (div_lt_iff₀ hD).mpr (by
    dsimp [D, N]; nlinarith only [hrlo, hrhi, hslo, hshi])
  have hA : D * A = u 2 - (2 - r) * u 1 + (r ^ 2 - 2 * r - 4) * u 0 := by
    change D * (N / D) = _
    rw [mul_comm, div_mul_cancel₀ _ hD.ne', h0, h1, h2]
  have hprodLo : (15655 : ℝ) * (3086130 / 1000000) ≤ A * r :=
    (mul_le_mul_of_nonneg_left hrlo (by norm_num)).trans (mul_le_mul_of_nonneg_right hAlo.le hr.le)
  have hprodHi : A * r ≤ (15656 : ℝ) * (3086131 / 1000000) :=
    (mul_le_mul_of_nonneg_right hAhi.le hr.le).trans (mul_le_mul_of_nonneg_left hrhi (by norm_num))
  have hbase0 : |u 0 - A| ≤ 37 := by
    rw [h0, abs_le]
    constructor <;> linarith only [hAlo, hAhi]
  have hbase1 : |u 1 - A * r| ≤ 37 * (r / 2) := by
    rw [h1, abs_le]
    constructor <;> linarith only [hprodLo, hprodHi, hrlo]
  have herr := cubic_spectral_estimate u (by linarith : 3086 / 1000 ≤ r)
    (by linarith) hroot hrec hA hbase0 hbase1 k
  exact bounds_from_spectral_error u hr (by norm_num)
    (by linarith only [hAlo]) (by linarith only [hAhi]) hk herr

theorem cubic_y_bounds (u : ℕ → ℝ) {r : ℝ}
    (hrlo : 3086130 / 1000000 ≤ r) (hrhi : r ≤ 3086131 / 1000000)
    (hroot : r ^ 3 = 2 * r ^ 2 + 4 * r - 2)
    (hrec : ∀ k, u (k + 3) = 2 * u (k + 2) + 4 * u (k + 1) - 2 * u k)
    (h0 : u 0 = 19556) (h1 : u 1 = 61552) (h2 : u 2 = 188140) {k : ℕ} (hk : 3 ≤ k) :
    19783 * r ^ k < u k ∧ u k < 19850 * r ^ k := by
  let D := 3 * r ^ 2 - 4 * r - 4
  let N := 188140 - (2 - r) * 61552 + (r ^ 2 - 2 * r - 4) * 19556
  let A := N / D
  have hr : 0 < r := by linarith
  have hslo : ((3086130 / 1000000 : ℝ) ^ 2) ≤ r ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hrlo 2
  have hshi : r ^ 2 ≤ ((3086131 / 1000000 : ℝ) ^ 2) :=
    pow_le_pow_left₀ hr.le hrhi 2
  have hD : 0 < D := by dsimp [D]; nlinarith only [hrhi, hslo]
  have hAlo : 19816 < A := (lt_div_iff₀ hD).mpr (by
    dsimp [D, N]; nlinarith only [hrlo, hrhi, hslo, hshi])
  have hAhi : A < 19817 := (div_lt_iff₀ hD).mpr (by
    dsimp [D, N]; nlinarith only [hrlo, hrhi, hslo, hshi])
  have hA : D * A = u 2 - (2 - r) * u 1 + (r ^ 2 - 2 * r - 4) * u 0 := by
    change D * (N / D) = _
    rw [mul_comm, div_mul_cancel₀ _ hD.ne', h0, h1, h2]
  have hprodLo : (19816 : ℝ) * (3086130 / 1000000) ≤ A * r :=
    (mul_le_mul_of_nonneg_left hrlo (by norm_num)).trans (mul_le_mul_of_nonneg_right hAlo.le hr.le)
  have hprodHi : A * r ≤ (19817 : ℝ) * (3086131 / 1000000) :=
    (mul_le_mul_of_nonneg_right hAhi.le hr.le).trans (mul_le_mul_of_nonneg_left hrhi (by norm_num))
  have hbase0 : |u 0 - A| ≤ 262 := by
    rw [h0, abs_le]
    constructor <;> linarith only [hAlo, hAhi]
  have hbase1 : |u 1 - A * r| ≤ 262 * (r / 2) := by
    rw [h1, abs_le]
    constructor <;> linarith only [hprodLo, hprodHi, hrlo]
  have herr := cubic_spectral_estimate u (by linarith : 3086 / 1000 ≤ r)
    (by linarith) hroot hrec hA hbase0 hbase1 k
  exact bounds_from_spectral_error u hr (by norm_num)
    (by linarith only [hAlo]) (by linarith only [hAhi]) hk herr

/-- In logarithmic coordinates multiplication becomes addition. The narrow
intervals for the two sequences have a common slope of 120. -/
theorem pair_logs (X Y : ℕ → ℕ)
    (rx : ∀ i, (X (i+3) : ℤ) = 2 * X (i+2) + 4 * X (i+1) - 2 * X i)
    (ry : ∀ i, (Y (i+3) : ℤ) = 2 * Y (i+2) + 4 * Y (i+1) - 2 * Y i)
    (x0 : X 0 = 15620) (x1 : X 1 = 48364) (x2 : X 2 = 149028)
    (y0 : Y 0 = 19556) (y1 : Y 1 = 61552) (y2 : Y 2 = 188140) :
    ∃ L : ℕ → ℝ, (∀ a b, 0 < a → 0 < b → L (a*b) = L a + L b) ∧
      (∀ i : ℕ, 120 * (i : ℝ) + 1028 < L (X i) ∧ L (X i) < 120 * (i : ℝ) + 1029) ∧
      (∀ i : ℕ, 120 * (i : ℝ) + 1052 < L (Y i) ∧ L (Y i) < 120 * (i : ℝ) + 1055 ∧
        (0 < i → 120 * (i : ℝ) + 1053 < L (Y i))) := by
  obtain ⟨r, hrlo, hrhi, hroot⟩ := exists_spectral_root
  have hr : 0 < r := by linarith only [hrlo]
  have hl := Real.log_pos (by linarith only [hrlo] : 1 < r)
  have hslo := pow_le_pow_left₀ (by norm_num) hrlo 2
  have hshi := pow_le_pow_left₀ hr.le hrhi 2
  have recR (Z : ℕ → ℕ)
      (hz : ∀ i, (Z (i+3) : ℤ) = 2 * Z (i+2) + 4 * Z (i+1) - 2 * Z i) (i : ℕ) :
      (Z (i+3) : ℝ) = 2 * Z (i+2) + 4 * Z (i+1) - 2 * Z i := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub]
      using congrArg (fun z : ℤ => (z : ℝ)) (hz i)
  have xb (i : ℕ) : 15600 * r ^ i < (X i : ℝ) ∧ (X i : ℝ) < 15700 * r ^ i := by
    by_cases h : 3 ≤ i
    · obtain ⟨a,b⟩ := cubic_x_bounds (fun n => (X n : ℝ)) hrlo hrhi hroot (recR X rx)
        (by exact_mod_cast x0) (by exact_mod_cast x1) (by exact_mod_cast x2) h
      have hp := pow_pos hr i
      constructor <;> linarith only [a,b,hp]
    have hi : i < 3 := by omega
    interval_cases i <;> norm_num [x0, x1, x2] <;> constructor <;>
      linarith only [hrlo, hrhi, hslo, hshi]
  have yb (i : ℕ) : 19540 * r ^ i < (Y i : ℝ) ∧ (Y i : ℝ) < 20000 * r ^ i ∧
      (0 < i → 19730 * r ^ i < (Y i : ℝ)) := by
    by_cases h : 3 ≤ i
    · obtain ⟨a,b⟩ := cubic_y_bounds (fun n => (Y n : ℝ)) hrlo hrhi hroot (recR Y ry)
        (by exact_mod_cast y0) (by exact_mod_cast y1) (by exact_mod_cast y2) h
      have hp := pow_pos hr i
      refine ⟨?_, ?_, fun _ => ?_⟩ <;> linarith only [a,b,hp]
    have hi : i < 3 := by omega
    interval_cases i <;> norm_num [y0, y1, y2] <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [hrlo, hrhi, hslo, hshi]
  let L (n : ℕ) := 120 * Real.log n / Real.log r
  have lower (i n : ℕ) (b c : ℝ) (hc : 0 < c) (hb : b * Real.log r < 120 * Real.log c)
      (hn : c * r ^ i < (n : ℝ)) : 120 * (i : ℝ) + b < L n := by
    have h := Real.log_lt_log (by positivity) hn
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at h
    exact (lt_div_iff₀ hl).mpr (by linarith only [h, hb])
  have upper (i n : ℕ) (b c : ℝ) (hc : 0 < c) (hb : 120 * Real.log c < b * Real.log r)
      (hp : (0 : ℝ) < n) (hn : (n : ℝ) < c * r ^ i) : L n < 120 * (i : ℝ) + b := by
    have h := Real.log_lt_log hp hn
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at h
    exact (div_lt_iff₀ hl).mpr (by linarith only [h, hb])
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a b ha hb
    dsimp only [L]
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add, add_div]
  · intro i
    obtain ⟨lo, hi⟩ := xb i
    refine ⟨lower i _ _ 15600 (by norm_num) ?_ lo,
      upper i _ _ 15700 (by norm_num) ?_ (lt_trans (by positivity) lo) hi⟩
    · have h : r ^ 257 < (15600 : ℝ) ^ 30 := by
        apply lt_of_le_of_lt (pow_le_pow_left₀ hr.le hrhi _)
        rw [show (257 : ℕ) = 128 * 2 + 1 by decide, pow_succ _ (128 * 2), pow_mul]
        norm_num
      have w := Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at w
      norm_num at w
      linarith only [w]
    · have h : (15700 : ℝ) ^ 40 < r ^ 343 := by
        apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) hrlo _)
        rw [show (343 : ℕ) = 49 * 7 by decide, pow_mul]
        norm_num
      have w := Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at w
      norm_num at w
      linarith only [w]
  · intro i
    obtain ⟨lo, hi, lo'⟩ := yb i
    refine ⟨lower i _ _ 19540 (by norm_num) ?_ lo,
      upper i _ _ 20000 (by norm_num) ?_ (lt_trans (by positivity) lo) hi,
      fun h => lower i _ _ 19730 (by norm_num) ?_ (lo' h)⟩
    · have h : r ^ 263 < (19540 : ℝ) ^ 30 := by
        apply lt_of_le_of_lt (pow_le_pow_left₀ hr.le hrhi _)
        rw [show (263 : ℕ) = 131 * 2 + 1 by decide, pow_succ _ (131 * 2), pow_mul]
        norm_num
      have w := Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at w
      norm_num at w
      linarith only [w]
    · have h : (20000 : ℝ) ^ 24 < r ^ 211 := by
        apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) hrlo _)
        norm_num
      have w := Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at w
      norm_num at w
      linarith only [w]
    · have h : r ^ 351 < (19730 : ℝ) ^ 40 := by
        apply lt_of_le_of_lt (pow_le_pow_left₀ hr.le hrhi _)
        rw [show (351 : ℕ) = 117 * 3 by decide, pow_mul]
        norm_num
      have w := Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at w
      norm_num at w
      linarith only [w]

end OMA.Product126326

namespace OMA.Product126326

open Finset

/-- Only the factor Y(0) can miss the better lower estimate, hence the total
loss in the lower logarithmic bound is at most one unit in the chosen scale. -/
theorem generated_product_gap (X Y idx : ℕ → ℕ) (L : ℕ → ℝ)
    (hadd : ∀ a b, 0 < a → 0 < b → L (a*b) = L a + L b)
    (hx : ∀ i : ℕ, 120 * (i:ℝ) + 1028 < L (X i) ∧ L (X i) < 120*(i:ℝ) + 1029)
    (hy : ∀ i : ℕ, 120*(i:ℝ) + 1052 < L (Y i) ∧ L (Y i) < 120*(i:ℝ) + 1055 ∧
      (0 < i → 120*(i:ℝ) + 1053 < L (Y i)))
    (k z : ℕ) (hz : z = X k ∨ z = Y k) (U : Finset ℕ)
    (hpos : ∀ u ∈ U, 0 < u) (hn : 3 ≤ U.card)
    (hterm : ∀ u ∈ U, u = X (idx u) ∨ u = Y (idx u)) (he : ∏ u ∈ U, u = z) :
    8 ≤ U.card ∧
    40 * (∑ u ∈ U, idx u) + 342 * U.card + 8 * (U.filter (fun u => u = Y (idx u))).card <
      40 * k + 352 := by
  classical
  have log_prod (T : Finset ℕ) (hT : ∀ u ∈ T, 0 < u) :
      L (∏ u ∈ T, u) = ∑ u ∈ T, L u := by
    induction T using Finset.induction_on with
    | empty =>
      have h := hadd 1 1 (by decide) (by decide)
      simp only [one_mul] at h
      rw [prod_empty, sum_empty]
      linarith
    | @insert a T ha ih =>
      have hT' : ∀ u ∈ T, 0 < u := fun u hu => hT u (mem_insert_of_mem hu)
      rw [prod_insert ha, sum_insert ha, hadd _ _ (hT a (mem_insert_self _ _))
        (prod_pos hT'), ih hT']
  have hs : ∑ u ∈ U, L u = L z := (log_prod U hpos).symm.trans (congrArg L he)
  let pred : ℕ → Prop := fun u => u = Y (idx u)
  let loss := fun u : ℕ => if u = Y 0 then (1:ℝ) else 0
  have correction : ∑ u ∈ U, loss u ≤ 1 := by
    simp only [loss, sum_ite_eq']
    split <;> norm_num
  have hne : U.Nonempty := card_pos.mp (by omega)
  have hlo : (∑ u ∈ U, (120 * (idx u:ℝ) + 1028 + (if pred u then 25 else 0))) <
      ∑ u ∈ U, (L u + loss u) := by
    refine sum_lt_sum_of_nonempty hne ?_
    intro u hu
    have e : 0 ≤ loss u := by unfold loss; split <;> norm_num
    by_cases h : pred u
    · rw [if_pos h]
      change u = Y (idx u) at h
      by_cases h0 : idx u = 0
      · have hy0 : u = Y 0 := by rwa [h0] at h
        have h1 : loss u = 1 := if_pos hy0
        have h2 := (hy (idx u)).1
        rw [← h] at h2
        linarith only [h1,h2]
      · have h2 := (hy (idx u)).2.2 (Nat.pos_of_ne_zero h0)
        rw [← h] at h2
        linarith only [e,h2]
    · rw [if_neg h]
      have h1 := (hx (idx u)).1
      rw [← (hterm u hu).resolve_right h] at h1
      linarith only [h1,e]
  have hhi : (∑ u ∈ U, L u) <
      ∑ u ∈ U, (120 * (idx u:ℝ) + 1029 + (if pred u then 26 else 0)) := by
    refine sum_lt_sum_of_nonempty hne ?_
    intro u hu
    by_cases h : pred u
    · rw [if_pos h]
      change u = Y (idx u) at h
      have h1 := (hy (idx u)).2.1
      rw [← h] at h1
      linarith only [h1]
    · rw [if_neg h]
      have h1 := (hx (idx u)).2
      rw [← (hterm u hu).resolve_right h] at h1
      linarith only [h1]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, sum_add_distrib, hs] at hlo
  rw [hs, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hhi
  let I := ∑ u ∈ U, idx u
  let b := (U.filter pred).card
  let n := U.card
  have hc : b ≤ n := card_filter_le U pred
  have hlow : 120 * (I:ℝ) + 1028 * n + 25 * b < L z + 1 := by
    dsimp only [I,b,n]
    rw [Nat.cast_sum]
    linarith only [correction,hlo]
  have hupp : L z < 120 * (I:ℝ) + 1029 * n + 26 * b := by
    dsimp only [I,b,n]
    rw [Nat.cast_sum]
    linarith only [hhi]
  have gap (lo hi : ℕ) (hzlo : 120 * (k:ℝ) + lo < L z)
      (hzhi : L z < 120 * (k:ℝ) + hi) :
      120 * I + 1028 * n + 25 * b < 120 * k + hi + 1 ∧
      120 * k + lo < 120 * I + 1029 * n + 26 * b := by
    constructor
    · exact_mod_cast hlow.trans (add_lt_add_left hzhi 1)
    · exact_mod_cast hzlo.trans hupp
  have outside : (120 * I + 1028 * n + 25 * b < 120 * k + 1030 ∧
      120 * k + 1028 < 120 * I + 1029 * n + 26 * b) ∨
      (120 * I + 1028 * n + 25 * b < 120 * k + 1056 ∧
      120 * k + 1052 < 120 * I + 1029 * n + 26 * b) := by
    rcases hz with h | h
    · left
      apply gap 1028 1029 <;> rw [h] <;> norm_num <;> exact (by have := hx k; tauto)
    · right
      apply gap 1052 1055 <;> rw [h] <;> norm_num <;> exact (by have := hy k; tauto)
  change 3 ≤ n at hn
  change 8 ≤ n ∧ 40 * I + 342 * n + 8 * b < 40 * k + 352
  refine ⟨?_, by omega⟩
  by_contra! hsmall
  have table : ∀ a c : Fin 8, 3 ≤ a.val → c.val ≤ a.val →
      (1028 * a.val + 25 * c.val - 1030) / 120 = (1029 * a.val + 26 * c.val - 1029) / 120 ∧
      (1028 * a.val + 25 * c.val - 1056) / 120 = (1029 * a.val + 26 * c.val - 1053) / 120 := by
    decide +kernel
  have test := table ⟨n,hsmall⟩ ⟨b,by omega⟩ hn hc
  dsimp only at test
  rcases outside with h | h
  · have j : k - I ≤ (1029 * n + 26 * b - 1029) / 120 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 120)).mpr (by omega)
    rw [← test.1] at j
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 120)).mp j
    omega
  · have j : k - I ≤ (1029 * n + 26 * b - 1053) / 120 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 120)).mpr (by omega)
    rw [← test.2] at j
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 120)).mp j
    omega

end OMA.Product126326

namespace OMA.R_oeis_a126326_R1_H1_R1

open Finset

/-- A positive increasing triple propagates under the cubic recurrence. -/
private theorem positive (f : ℕ → ℤ) (s : ℕ)
    (recf : ∀ i, f (i+3) = 2 * f (i+2) + 4 * f (i+1) - 2 * f i)
    (base : 0 < f s ∧ f s ≤ f (s+1) ∧ f (s+1) ≤ f (s+2)) :
    ∀ i, s ≤ i → 0 < f i := by
  intro i hi
  suffices 0 < f i ∧ f i ≤ f (i+1) ∧ f (i+1) ≤ f (i+2) from this.1
  induction hi with
  | refl => exact base
  | @step i _ ih =>
    change 0 < f (i+1) ∧ f (i+1) ≤ f (i+2) ∧ f (i+2) ≤ f (i+3)
    have := recf i
    omega

/-- Apply the one-variable test to a row and two row differences, then to every
column. This certifies the whole quadrant from a three-by-three square. -/
private theorem quadrant (f : ℕ → ℕ → ℤ) (s : ℕ)
    (rows : ∀ i j, f i (j+3) = 2 * f i (j+2) + 4 * f i (j+1) - 2 * f i j)
    (cols : ∀ i j, f (i+3) j = 2 * f (i+2) j + 4 * f (i+1) j - 2 * f i j)
    (base :
      let good := fun g : ℕ → ℤ => 0 < g s ∧ g s ≤ g (s+1) ∧ g (s+1) ≤ g (s+2)
      good (f s) ∧ good (fun j => f (s+1) j - f s j) ∧
        good (fun j => f (s+2) j - f (s+1) j)) :
    ∀ i j, s ≤ i → s ≤ j → 0 < f i j := by
  intro i j hi hj
  have diff (a b : ℕ) (k : ℕ) :
      f a (k+3) - f b (k+3) =
        2 * (f a (k+2) - f b (k+2)) + 4 * (f a (k+1) - f b (k+1)) - 2 * (f a k - f b k) := by
    rw [rows, rows b]; ring
  have h₀ := positive _ s (rows s) base.1 j hj
  have h₁ := positive (fun k => f (s+1) k - f s k) s (diff _ _) base.2.1 j hj
  have h₂ := positive (fun k => f (s+2) k - f (s+1) k) s (diff _ _) base.2.2 j hj
  exact positive (fun k => f k j) s (fun k => cols k j) (by omega) i hi

/-- Two consecutive integer multiples bracket a shifted sequence forever if
both margins pass the positivity test. -/
private theorem no_dvd (a b : ℕ → ℕ) (d : ℕ)
    (ra : ∀ i, (a (i+3) : ℤ) = 2 * a (i+2) + 4 * a (i+1) - 2 * a i)
    (rb : ∀ i, (b (i+3) : ℤ) = 2 * b (i+2) + 4 * b (i+1) - 2 * b i)
    (base :
      let m := b (103+d) / a 103
      let good := fun g : ℕ → ℤ => 0 < g 103 ∧ g 103 ≤ g 104 ∧ g 104 ≤ g 105
      good (fun i => (b (i+d) : ℤ) - m * (a i : ℤ)) ∧
      good (fun i => ((m : ℤ)+1) * a i - b (i+d)) ∧
      ∀ i : Fin 103, ¬ a i.val ∣ b (i.val+d)) :
    ∀ i, ¬ a i ∣ b (i+d) := by
  intro i
  by_cases hi : 103 ≤ i
  · let m := b (103+d) / a 103
    have rb' (k : ℕ) : (b (k+3+d) : ℤ) = 2 * b (k+2+d) + 4 * b (k+1+d) - 2 * b (k+d) := by
      simpa only [Nat.add_right_comm k d] using rb (k+d)
    have low := positive (fun k => (b (k+d) : ℤ) - m * (a k : ℤ)) 103
      (by intro k; rw [ra, rb']; ring) base.1 i hi
    have high := positive (fun k => ((m : ℤ)+1) * a k - b (k+d)) 103
      (by intro k; rw [ra, rb']; ring) base.2.1 i hi
    have h₁ : m * a i < b (i+d) := by exact_mod_cast sub_pos.mp low
    have h₂ : b (i+d) < (m+1) * a i := by exact_mod_cast sub_pos.mp high
    rintro ⟨t, ht⟩
    rw [ht, mul_comm (a i)] at h₁ h₂
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right h₁)))
      (Nat.lt_of_mul_lt_mul_right h₂)
  · exact base.2.2 ⟨i, by omega⟩

/- The two-adic recurrence calculations below adapt the power analysis of
   https://github.com/lefttosolve2/open-math-agents/pull/236302 . -/
/-- Every three steps of the recurrence contribute one factor of two. -/
theorem recurrence_valuation_lower (y : ℕ → ℕ)
    (hy : ∀ i, (y (i + 3) : ℤ) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (hy0 : (4 : ℤ) ∣ (y 0 : ℤ)) (hy1 : (4 : ℤ) ∣ (y 1 : ℤ))
    (hy2 : (4 : ℤ) ∣ (y 2 : ℤ)) (npos : ∀ n, y n ≠ 0) (n : ℕ) :
    n / 3 + 2 ≤ padicValNat 2 (y n) := by
  have hd : (2 : ℤ) ^ (n / 3 + 2) ∣ (y n : ℤ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 3
      · interval_cases n
        · exact hy0
        · exact hy1
        · exact hy2
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        have common (i : ℕ) (hlo : k ≤ i) (hhi : i < k + 3) :
            (2 : ℤ) ^ (k / 3 + 2) ∣ (y i : ℤ) :=
          (pow_dvd_pow _ (by omega : k / 3 + 2 ≤ i / 3 + 2)).trans (ih i hhi)
        have h0 := common k le_rfl (by omega)
        have h1 := common (k + 1) (by omega) (by omega)
        have h2 := common (k + 2) (by omega) (by omega)
        have hsum : (2 : ℤ) ^ (k / 3 + 2) ∣ (y (k + 2) : ℤ) + 2 * y (k + 1) - y k :=
          dvd_sub (dvd_add h2 (dvd_mul_of_dvd_right h1 2)) h0
        rw [hy, show (k + 3) / 3 + 2 = (k / 3 + 2) + 1 by omega, pow_succ,
          show (2 : ℤ) * y (k + 2) + 4 * y (k + 1) - 2 * y k =
              ((y (k + 2) : ℤ) + 2 * y (k + 1) - y k) * 2 by ring]
        exact mul_dvd_mul_right hsum 2
  have hnat : (2 : ℕ) ^ (n / 3 + 2) ∣ y n := by exact_mod_cast hd
  exact (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) (npos n)).1 hnat


private theorem padicValInt_two_eq {z : ℤ} {j : ℕ}
    (hd : (2 : ℤ) ^ j ∣ z) (hn : ¬(2 : ℤ) ^ (j + 1) ∣ z) : padicValInt 2 z = j := by
  have hz : z ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have hlo : j ≤ padicValInt 2 z := by
    have h := (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) j z).mp (by simpa using hd)
    exact h.resolve_left hz
  have hhi : ¬j + 1 ≤ padicValInt 2 z := by
    intro h
    apply hn
    simpa using (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) (j + 1) z).mpr (Or.inr h)
  omega

private theorem padicValInt_two_of_low_residue {z : ℤ} (h : z % 16 = 4 ∨ z % 16 = 12) :
    padicValInt 2 z = 2 := by
  apply padicValInt_two_eq
  · change (4 : ℤ) ∣ z
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  · change ¬(8 : ℤ) ∣ z
    rw [Int.dvd_iff_emod_eq_zero]
    omega

private theorem padicValInt_two_of_high_residue {z : ℤ} (h : z % 16 = 8) :
    padicValInt 2 z = 3 := by
  apply padicValInt_two_eq
  · change (8 : ℤ) ∣ z
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  · change ¬(16 : ℤ) ∣ z
    rw [Int.dvd_iff_emod_eq_zero]
    omega

private theorem padicValInt_two_scaled {z : ℤ} (hz : z ≠ 0) (k : ℕ) :
    padicValInt 2 ((2 : ℤ) ^ k * z) = k + padicValInt 2 z := by
  let primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [@padicValInt.mul 2 primeTwo _ _ (pow_ne_zero _ (by decide)) hz]
  have h : padicValInt 2 ((2 : ℤ) ^ k) = k := by
    have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
    simpa only [Int.natCast_pow, h2, padicValInt.of_nat] using
      (show padicValInt 2 ((2 ^ k : ℕ) : ℤ) = k by
        rw [padicValInt.of_nat, @padicValNat.prime_pow 2 primeTwo])
  rw [h]

/-- The valuations are read from a four-step cycle modulo sixteen after scaling by `2 ^ k`. -/
theorem first_pair_value_valuations_int (x : ℕ → ℤ)
    (hx : ∀ i, x (i + 3) = 2 * x (i + 2) + 4 * x (i + 1) - 2 * x i)
    (hx0 : x 0 = 15620) (hx1 : x 1 = 48364) (hx2 : x 2 = 149028) (k : ℕ) :
    padicValInt 2 (x (3 * k)) = k + (if k % 2 = 0 then 2 else 3) ∧
    padicValInt 2 (x (3 * k + 1)) = k + 2 ∧ padicValInt 2 (x (3 * k + 2)) = k + 2 := by
  let normalizedStep {R : Type} [Ring R] (z : R × R × R) : R × R × R :=
    (-z.1 + 2 * z.2.1 + z.2.2,
      -2 * z.1 + 3 * z.2.1 + 4 * z.2.2,
      -8 * z.1 + 14 * z.2.1 + 11 * z.2.2)

  let integerTriple (k : ℕ) : ℤ × ℤ × ℤ :=
    normalizedStep^[k] (15620, 48364, 149028)

  let residueTriple (k : ℕ) : ZMod 16 × ZMod 16 × ZMod 16 :=
    normalizedStep^[k] (4, 12, 4)

  let reduceTriple (z : ℤ × ℤ × ℤ) : ZMod 16 × ZMod 16 × ZMod 16 :=
    (z.1, z.2.1, z.2.2)

  have reduce_step (z : ℤ × ℤ × ℤ) :
      reduceTriple (normalizedStep z) = normalizedStep (reduceTriple z) := by
    simp [reduceTriple, normalizedStep]

  have reduce_integerTriple (k : ℕ) : reduceTriple (integerTriple k) = residueTriple k := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      have hz : integerTriple (k + 1) = normalizedStep (integerTriple k) :=
        Function.iterate_succ_apply' _ _ _
      have hr : residueTriple (k + 1) = normalizedStep (residueTriple k) :=
        Function.iterate_succ_apply' _ _ _
      rw [hz, hr, reduce_step, ih]

  have residueTriple_periodic : Function.Periodic residueTriple 4 := by
    intro k
    have hcycle : normalizedStep^[4] (4, 12, 4) = ((4, 12, 4) : ZMod 16 × ZMod 16 × ZMod 16) := by
      decide +kernel
    unfold residueTriple
    rw [Function.iterate_add_apply, hcycle]

  have residueTriple_table (j : Fin 4) :
      let t := residueTriple j
      (t.1.val : ℤ) = (if j.val % 2 = 0 then 4 else 8) ∧
      ((t.2.1.val : ℤ) = 4 ∨ (t.2.1.val : ℤ) = 12) ∧ (t.2.2.val : ℤ) = 4 := by
    fin_cases j <;> decide +kernel

  have integerTriple_residues (k : ℕ) :
      let z := integerTriple k
      z.1 % 16 = (if k % 2 = 0 then 4 else 8) ∧
        (z.2.1 % 16 = 4 ∨ z.2.1 % 16 = 12) ∧ z.2.2 % 16 = 4 := by
    have h := residueTriple_table ⟨k % 4, Nat.mod_lt _ (by decide)⟩
    have heq : residueTriple (k % 4) = reduceTriple (integerTriple k) :=
      (residueTriple_periodic.map_mod_nat k).trans (reduce_integerTriple k).symm
    dsimp only at h
    rw [heq] at h
    have hmod : k % 4 % 2 = k % 2 := by omega
    have h16 : ((16 : ℕ) : ℤ) = 16 := rfl
    simpa only [reduceTriple, ZMod.val_intCast, h16, hmod] using h

  have scaled_integerTriple (x : ℕ → ℤ)
      (hx : ∀ i, x (i + 3) = 2 * x (i + 2) + 4 * x (i + 1) - 2 * x i)
      (hx0 : x 0 = 15620) (hx1 : x 1 = 48364) (hx2 : x 2 = 149028) (k : ℕ) :
      let z := integerTriple k
      x (3 * k) = 2 ^ k * z.1 ∧ x (3 * k + 1) = 2 ^ k * z.2.1 ∧
        x (3 * k + 2) = 2 ^ k * z.2.2 := by
    induction k with
    | zero => simpa [integerTriple] using (show x 0 = 15620 ∧ x 1 = 48364 ∧ x 2 = 149028 from
        ⟨hx0, hx1, hx2⟩)
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have hz : integerTriple (k + 1) = normalizedStep (integerTriple k) :=
        Function.iterate_succ_apply' _ _ _
      have h3 := hx (3 * k)
      have h4 : x (3 * k + 4) = 2 * x (3 * k + 3) + 4 * x (3 * k + 2) - 2 * x (3 * k + 1) :=
        hx (3 * k + 1)
      have h5 : x (3 * k + 5) = 2 * x (3 * k + 4) + 4 * x (3 * k + 3) - 2 * x (3 * k + 2) :=
        hx (3 * k + 2)
      dsimp only
      rw [hz, show 3 * (k + 1) = 3 * k + 3 by omega, pow_succ]
      change x (3 * k + 3) = _ ∧ x (3 * k + 4) = _ ∧ x (3 * k + 5) = _
      rw [h5, h4, h3, h2, h1, h0]
      simp only [normalizedStep]
      exact ⟨by ring, by ring, by ring⟩

  obtain ⟨h0, h1, h2⟩ := scaled_integerTriple x hx hx0 hx1 hx2 k
  obtain ⟨r0, r1, r2⟩ := integerTriple_residues k
  have hn0 : (integerTriple k).1 ≠ 0 := by split at r0 <;> omega
  have hn1 : (integerTriple k).2.1 ≠ 0 := by omega
  have hn2 : (integerTriple k).2.2 ≠ 0 := by omega
  rw [h0, h1, h2, padicValInt_two_scaled hn0, padicValInt_two_scaled hn1, padicValInt_two_scaled hn2]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk : k % 2 = 0
    · simp only [if_pos hk] at r0 ⊢
      rw [padicValInt_two_of_low_residue (Or.inl r0)]
    · simp only [if_neg hk] at r0 ⊢
      rw [padicValInt_two_of_high_residue r0]
  · rw [padicValInt_two_of_low_residue r1]
  · rw [padicValInt_two_of_low_residue (Or.inl r2)]

/-- The normalized two-adic valuation of the first sequence is periodic modulo six. -/
theorem first_pair_value_valuation (x : ℕ → ℕ)
    (hx : ∀ i, (x (i + 3) : ℤ) = 2 * x (i + 2) + 4 * x (i + 1) - 2 * x i)
    (hx0 : x 0 = 15620) (hx1 : x 1 = 48364) (hx2 : x 2 = 149028) (n : ℕ) :
    padicValNat 2 (x n) = n / 3 + (if n % 6 = 3 then 3 else 2) := by
  have h := first_pair_value_valuations_int (fun j => (x j : ℤ)) hx
    (by exact_mod_cast hx0) (by exact_mod_cast hx1) (by exact_mod_cast hx2) (n / 3)
  have hg : padicValNat 2 (x (3 * (n / 3))) = n / 3 + (if n / 3 % 2 = 0 then 2 else 3) ∧
      padicValNat 2 (x (3 * (n / 3) + 1)) = n / 3 + 2 ∧
      padicValNat 2 (x (3 * (n / 3) + 2)) = n / 3 + 2 := by
    simpa only [padicValInt.of_nat] using h
  have hd := Nat.mod_add_div n 3
  have hr : n % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 3
  · have hn : 3 * (n / 3) = n := by omega
    rw [hn] at hg
    by_cases hm : n % 6 = 3
    · have hparity : n / 3 % 2 ≠ 0 := by omega
      simpa only [if_pos hm, if_neg hparity] using hg.1
    · have hparity : n / 3 % 2 = 0 := by omega
      simpa only [if_neg hm, if_pos hparity] using hg.1
  · have hn : 3 * (n / 3) + 1 = n := by omega
    rw [hn] at hg
    have hnot : n % 6 ≠ 3 := by omega
    simpa only [if_neg hnot] using hg.2.1
  · have hn : 3 * (n / 3) + 2 = n := by omega
    rw [hn] at hg
    have hnot : n % 6 ≠ 3 := by omega
    simpa only [if_neg hnot] using hg.2.2


/-- A repeating triple suffices to check divisibility throughout either sequence. -/
private theorem mod_nine_periodic (x : ℕ → ℕ)
    (hx : ∀ i, (x (i+3) : ℤ) = 2 * x (i+2) + 4 * x (i+1) - 2 * x i)
    (h0 : (x 6 : ZMod 9) = x 0) (h1 : (x 7 : ZMod 9) = x 1)
    (h2 : (x 8 : ZMod 9) = x 2) (n : ℕ) :
    x n % 9 = x (n%6) % 9 := by
  have recx (i : ℕ) : (x (i+3) : ZMod 9) = 2 * x (i+2) + 4 * x (i+1) - 2 * x i := by
    have h := congrArg (Int.castRingHom (ZMod 9)) (hx i)
    simpa only [map_add, map_sub, map_mul, Int.coe_castRingHom, Int.cast_natCast, Int.cast_ofNat] using h
  have per : Function.Periodic (fun k : ℕ => (x k : ZMod 9)) 6 := by
    intro k
    change (x (k+6) : ZMod 9) = x k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k < 3
      · interval_cases k
        · exact h0
        · exact h1
        · exact h2
      obtain ⟨i,rfl⟩ : ∃ i, k = i+3 := ⟨k-3, by omega⟩
      rw [show i+3+6 = i+6+3 by omega, recx (i+6), recx i,
        show i+6+2 = i+2+6 by omega, show i+6+1 = i+1+6 by omega,
        ih (i+2) (by omega), ih (i+1) (by omega), ih i (by omega)]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val (per.map_mod_nat n).symm

private theorem product_valuation (U : Finset ℕ) (nz : (∏ u ∈ U, u) ≠ 0) :
    padicValNat 2 (∏ u ∈ U, u) = ∑ u ∈ U, padicValNat 2 u := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction U using Finset.induction_on with
  | empty => simp
  | @insert u U hu ih =>
    rw [prod_insert hu] at nz ⊢
    obtain ⟨hne,hn⟩ := mul_ne_zero_iff.mp nz
    rw [sum_insert hu, padicValNat.mul hne hn, ih hn]

/-- At most one factor can be a multiple of three. -/
private theorem at_most_one_multiple_of_three (U : Finset ℕ) (hn : ¬ 9 ∣ ∏ u ∈ U, u) :
    (U.filter (fun u => 3 ∣ u)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro u hu v hv
  obtain ⟨hu,du⟩ := mem_filter.mp hu
  obtain ⟨hv,dv⟩ := mem_filter.mp hv
  by_contra hne
  have sub : ({u,v} : Finset ℕ) ⊆ U := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hv
  have hdiv := prod_dvd_prod_of_subset _ _ (fun t => t) sub
  rw [prod_pair hne] at hdiv
  exact hn ((mul_dvd_mul du dv).trans hdiv)

/-- In an X factor the excess 3ν₂−i is at most six, except for one
possible multiple of three. Count that exception separately from the Y factors. -/
private theorem high_second (U : Finset ℕ) (idx Y : ℕ → ℕ)
    (xbound : ∀ u ∈ U, u ≠ Y (idx u) →
      3 * padicValNat 2 u ≤ idx u + 6 + if 3 ∣ u then 3 else 0)
    (hn : ¬ 9 ∣ ∏ u ∈ U, u)
    (large : 8 ≤ U.card ∨ (4 ≤ U.card ∧ (U.filter (fun u => u = Y (idx u))).card = 0))
    (weight : 40 * (∑ u ∈ U, idx u) + 342 * U.card +
        8 * (U.filter (fun u => u = Y (idx u))).card <
      120 * (∑ u ∈ U, padicValNat 2 u) + 192) :
    ∃ u ∈ U, u = Y (idx u) ∧ idx u + 9 ≤ 3 * padicValNat 2 u := by
  by_contra! h
  let B := U.filter (fun u => u = Y (idx u))
  let E := U.filter (fun u => u ≠ Y (idx u) ∧ 3 ∣ u)
  have he : E.card ≤ 1 := by
    apply le_trans _ (at_most_one_multiple_of_three U hn)
    exact card_le_card (fun u hu => mem_filter.mpr
      ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.2⟩)
  have dis : Disjoint B E := by
    exact disjoint_left.mpr fun _ hb he => (mem_filter.mp he).2.1 (mem_filter.mp hb).2
  have total : B.card + E.card ≤ U.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have bound (u : ℕ) (hu : u ∈ U) :
      3 * padicValNat 2 u ≤ idx u + 6 + (if u = Y (idx u) then 2 else 0) +
        (if u ≠ Y (idx u) ∧ 3 ∣ u then 3 else 0) := by
    by_cases hY : u = Y (idx u)
    · have hlt := h u hu hY
      rw [if_pos hY]
      omega
    · simpa [hY] using xbound u hu hY
  have sum : 3 * (∑ u ∈ U, padicValNat 2 u) ≤
      (∑ u ∈ U, idx u) + 6 * U.card + 2 * B.card + 3 * E.card := by
    have le := sum_le_sum bound
    rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← sum_filter, ← sum_filter] at le
    simpa only [B, E, sum_const, smul_eq_mul, Nat.mul_comm U.card 6,
      Nat.mul_comm _ 2, Nat.mul_comm _ 3] using le
  change 40 * (∑ u ∈ U, idx u) + 342 * U.card + 8 * B.card <
      120 * (∑ u ∈ U, padicValNat 2 u) + 192 at weight
  change 8 ≤ U.card ∨ (4 ≤ U.card ∧ B.card = 0) at large
  omega

/-- A remaining product of generated terms needs a second term with unusually
large two-adic valuation and sufficient total valuation. -/
def H1 : Prop :=
  let S : List ℕ := [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594]
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l,e,h,d) => let x := 2*e+h-d; (l ++ [x,x+h], x+h, 2*e, h)
  let q := fun i : ℕ => step^[i] (S, 6594, 3936, 1504)
  let X := fun i => 2 * (q i).2.1 + (q i).2.2.1 - (q i).2.2.2
  let Y := fun i => X i + (q i).2.2.1
  ∀ k, ∀ U ⊆ ((q (k-66)).1.toFinset \ S.toFinset), 8 ≤ U.card →
    ∀ idx : ℕ → ℕ, (∀ u ∈ U, idx u + 67 ≤ k ∧ (u = X (idx u) ∨ u = Y (idx u))) →
    (∃ u ∈ U, u = Y (idx u) ∧ idx u + 9 ≤ 3 * padicValNat 2 u) →
    40 * (∑ u ∈ U, idx u) + 342 * U.card + 8 * (U.filter (fun u => u = Y (idx u))).card <
      120 * (∑ u ∈ U, padicValNat 2 u) + 192 →
    (∏ u ∈ U, u) ≠ X k ∧ (∏ u ∈ U, u) ≠ Y k

/-- The remaining mixed products contain a nontrivial seed and at least two generated terms. -/
def H2 : Prop :=
  let S : List ℕ := [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594]
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l,e,h,d) => let x := 2*e+h-d; (l ++ [x,x+h], x+h, 2*e, h)
  let q := fun i : ℕ => step^[i] (S, 6594, 3936, 1504)
  let X := fun i => 2 * (q i).2.1 + (q i).2.2.1 - (q i).2.2.2
  let Y := fun i => X i + (q i).2.2.1
  ∀ k, ∀ U ⊆ (q (k-66)).1.toFinset.erase 1, 3 ≤ U.card →
    (∃ u ∈ U, u ∈ S) → (∃ u ∈ U, u ∉ S ∧ ∃ v ∈ U.erase u, v ∉ S) →
    (∏ u ∈ U, u) ≠ X k ∧ (∏ u ∈ U, u) ≠ Y k

section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a126326_R1.H1 := by
  intro onlyNew mixed
  let S : List ℕ := [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594]
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l,e,h,d) => let x := 2*e+h-d; (l ++ [x,x+h], x+h, 2*e, h)
  let q := fun i : ℕ => step^[i] (S, 6594, 3936, 1504)
  let X := fun i => 2 * (q i).2.1 + (q i).2.2.1 - (q i).2.2.2
  let Y := fun i => X i + (q i).2.2.1
  have pair_advance (k : ℕ) :
      q (k + 1) = ((q k).1 ++ [X k, Y k], Y k, 2 * (q k).2.1, (q k).2.2.1) := by
    exact Function.iterate_succ_apply' _ _ _

  have pair_invariant (k : ℕ) :
      (q k).2.2.1 < (q k).2.1 ∧ 2 * (q k).2.2.2 < (q k).2.2.1 ∧ 0 < (q k).2.2.2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pair_advance]
      dsimp only [Y, X] at ih ⊢
      omega

  have pair_order (k : ℕ) : X k < Y k ∧ Y k < X (k + 1) := by
    have inv := pair_invariant k
    change X k < X k + (q k).2.2.1 ∧
      Y k < 2 * (q (k + 1)).2.1 + (q (k + 1)).2.2.1 - (q (k + 1)).2.2.2
    rw [pair_advance]
    dsimp only at inv ⊢
    omega

  have xmono : Monotone X :=
    monotone_nat_of_le_succ fun i => ((pair_order i).1.trans (pair_order i).2).le
  have ymono : Monotone Y :=
    monotone_nat_of_le_succ fun i => ((pair_order i).2.trans (pair_order (i + 1)).1).le

  have pair_laws (k : ℕ) :
      (X k : ℤ) = 2 * (q k).2.1 + (q k).2.2.1 - (q k).2.2.2 ∧
      (Y k : ℤ) = X k + (q k).2.2.1 ∧
      ((q (k + 1)).2.1 : ℤ) = Y k ∧
      ((q (k + 1)).2.2.1 : ℤ) = 2 * (q k).2.1 ∧
      ((q (k + 1)).2.2.2 : ℤ) = (q k).2.2.1 := by
    have inv := pair_invariant k
    have hd : (q k).2.2.2 ≤ 2 * (q k).2.1 + (q k).2.2.1 := by omega
    simp only [pair_advance, X, Y, Nat.cast_add, Nat.cast_sub hd,
      Nat.cast_mul, Nat.cast_ofNat, and_self]

  have pair_recurrences (k : ℕ) :
      (X (k + 3) : ℤ) = 2 * X (k + 2) + 4 * X (k + 1) - 2 * X k ∧
      (Y (k + 3) : ℤ) = 2 * Y (k + 2) + 4 * Y (k + 1) - 2 * Y k := by
    obtain ⟨a, b, c, d, e⟩ := pair_laws k
    obtain ⟨f, g, h, i, j⟩ := pair_laws (k + 1)
    obtain ⟨l, m, o, p, r⟩ := pair_laws (k + 2)
    obtain ⟨s, t, _, _, _⟩ := pair_laws (k + 3)
    constructor <;> linarith only [a, b, c, d, e, f, g, h, i, j, l, m, o, p, r, s, t]

  have term_origin (k u : ℕ) (hu : u ∈ (q k).1) :
      u ∈ S ∨ ∃ i < k, u = X i ∨ u = Y i := by
    induction k with
    | zero => exact Or.inl hu
    | succ k ih =>
      rw [pair_advance] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hold | hnew
      · rcases ih hold with hseed | ⟨i, hi, hterm⟩
        · exact Or.inl hseed
        · exact Or.inr ⟨i, hi.trans (Nat.lt_succ_self k), hterm⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hnew⟩

  have pair_mem_next (i : ℕ) : X i ∈ (q (i + 1)).1 ∧ Y i ∈ (q (i + 1)).1 := by
    rw [pair_advance]
    simp

  have prefix_mem_mono {i j u : ℕ} (h : i ≤ j) (hu : u ∈ (q i).1) : u ∈ (q j).1 := by
    induction h with
    | refl => exact hu
    | @step j h ih =>
      rw [pair_advance]
      exact List.mem_append_left _ ih

  have rx (n : ℕ) := (pair_recurrences n).1
  have ry (n : ℕ) := (pair_recurrences n).2
  have x_mod (j : ℕ) : (¬ 9 ∣ X j) ∧ (j%6 = 3 → 3 ∣ X j) := by
    have modx := mod_nine_periodic X rx (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have tab : ∀ i : Fin 6, X i.val % 9 ≠ 0 ∧ (i.val = 3 → X i.val % 9 = 3) := by
      decide +kernel
    have t : X (j%6) % 9 ≠ 0 ∧ (j%6 = 3 → X (j%6) % 9 = 3) :=
      tab ⟨j%6, Nat.mod_lt _ (by decide)⟩
    omega
  have y_mod (j : ℕ) : ¬ 9 ∣ Y j := by
    have mody := mod_nine_periodic Y ry (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have tab : ∀ i : Fin 6, Y i.val % 9 ≠ 0 := by decide +kernel
    have t : Y (j%6) % 9 ≠ 0 := tab ⟨j%6, Nat.mod_lt _ (by decide)⟩
    omega
  have x_val (i : ℕ) := first_pair_value_valuation X rx (by decide) (by decide) (by decide) i
  have y_val (i : ℕ) := recurrence_valuation_lower Y ry (by decide) (by decide) (by decide)
    (fun j hj => y_mod j (hj ▸ dvd_zero _)) i
  have seed_free (k : ℕ) : (¬ X k ∣ ∏ u ∈ S.toFinset, u) ∧ (¬ Y k ∣ ∏ u ∈ S.toFinset, u) := by
    let P := ∏ u ∈ S.toFinset, u
    by_cases h : k < 58
    · have hsmall : ∀ i : Fin 58, (¬ X i.val ∣ P) ∧ (¬ Y i.val ∣ P) := by decide +kernel
      exact hsmall ⟨k, h⟩
    · have hpos : 0 < P := by decide +kernel
      have hlt : P < X k := (show P < X 58 by decide +kernel).trans_le (xmono (by omega))
      exact ⟨fun hd => hlt.not_ge (Nat.le_of_dvd hpos hd),
        fun hd => (hlt.trans (pair_order k).1).not_ge (Nat.le_of_dvd hpos hd)⟩
  let Z := fun t : Bool => if t then Y else X
  have rz (t : Bool) (k : ℕ) : (Z t (k+3) : ℤ) =
      2 * Z t (k+2) + 4 * Z t (k+1) - 2 * Z t k := by
    cases t
    · exact rx k
    · exact ry k
  have nearby (u v : Bool) (i k : ℕ) (h : i < k) (h' : k ≤ i+66) : ¬ Z u i ∣ Z v k := by
    have table : ∀ a b : Bool, ∀ e : Fin 66,
        let d := e.val + 1
        let m := Z b (103+d) / Z a 103
        let good := fun g : ℕ → ℤ => 0 < g 103 ∧ g 103 ≤ g 104 ∧ g 104 ≤ g 105
        good (fun j => (Z b (j+d) : ℤ) - m * (Z a j : ℤ)) ∧
        good (fun j => ((m : ℤ)+1) * Z a j - Z b (j+d)) ∧
        ∀ j : Fin 103, ¬ Z a j.val ∣ Z b (j.val+d) := by decide +kernel
    let d : Fin 66 := ⟨k-i-1, by omega⟩
    have eq : k = i+(d.val+1) := by dsimp [d]; omega
    rw [eq]
    exact no_dvd _ _ _ (rz u) (rz v) (table u v d) i
  -- Even the product of every seed cannot cross a gap of 67 pairs.
  let P := ∏ t ∈ S.toFinset, t
  have large_jump (i : ℕ) : P * Y i < X (i+67) := by
    have ht := positive (fun k => (X (k+67) : ℤ) - (P : ℤ) * Y k) 0 (by
      intro k
      simp only [Nat.add_right_comm k 3 67, Nat.add_right_comm k 2 67, Nat.add_right_comm k 1 67]
      rw [rx, ry]; ring) (by decide +kernel) i (Nat.zero_le _)
    exact_mod_cast sub_pos.mp ht
  -- The product of two generated terms falls in a gap just after pair i+j+8.
  let L := fun i j => (X i : ℤ) * X j - Y (i+j+8)
  let H := fun i j => (X (i+j+9) : ℤ) - Y i * (Y j : ℤ)
  have ls (i j : ℕ) : L i j = L j i := by
    dsimp [L]; rw [mul_comm, Nat.add_comm i j]
  have hs (i j : ℕ) : H i j = H j i := by
    dsimp [H]; rw [mul_comm, Nat.add_comm i j]
  have lr (i j : ℕ) : L i (j+3) = 2 * L i (j+2) + 4 * L i (j+1) - 2 * L i j := by
    dsimp [L]
    rw [show i+(j+3)+8 = i+j+8+3 by omega, show i+(j+2)+8 = i+j+8+2 by omega,
      show i+(j+1)+8 = i+j+8+1 by omega, rx j, ry (i+j+8)]
    ring
  have hr (i j : ℕ) : H i (j+3) = 2 * H i (j+2) + 4 * H i (j+1) - 2 * H i j := by
    dsimp [H]
    rw [show i+(j+3)+9 = i+j+9+3 by omega, show i+(j+2)+9 = i+j+9+2 by omega,
      show i+(j+1)+9 = i+j+9+1 by omega, ry j, rx (i+j+9)]
    ring
  have low (i j : ℕ) : Y (i+j+8) < X i * X j := by
    have h := quadrant L 0 lr (by
      intro a b; rw [ls _ b, ls (a+2) b, ls (a+1) b, ls a b]; exact lr _ _)
      (by decide +kernel) i j (Nat.zero_le _) (Nat.zero_le _)
    change 0 < (X i : ℤ) * X j - Y (i+j+8) at h
    exact_mod_cast sub_pos.mp h
  have high (i j : ℕ) (hne : i ≠ 1 ∨ j ≠ 1) : Y i * Y j < X (i+j+9) := by
    have h0 := positive (H 0) 0 (hr 0) (by decide +kernel)
    have h1 := positive (H 1) 2 (hr 1) (by decide +kernel)
    have h2 := quadrant H 2 hr (by
      intro a b; rw [hs _ b, hs (a+2) b, hs (a+1) b, hs a b]; exact hr _ _)
      (by decide +kernel)
    suffices 0 < H i j by
      change 0 < (X (i+j+9) : ℤ) - Y i * (Y j : ℤ) at this
      exact_mod_cast sub_pos.mp this
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact h0 j (Nat.zero_le _)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (h0 i (Nat.zero_le _)).trans_eq (hs 0 i)
    by_cases h : i = 1
    · subst i; exact h1 j (by omega)
    by_cases h' : j = 1
    · subst j; exact (h1 i (by omega)).trans_eq (hs 1 i)
    exact h2 i j (by omega) (by omega)
  have bracket (i j u v : ℕ) (hu : u = X i ∨ u = Y i) (hv : v = X j ∨ v = Y j)
      (hne : v ≠ u) : Y (i+j+8) < u*v ∧ u*v < X (i+j+9) := by
    have := pair_order i
    have := pair_order j
    refine ⟨(low i j).trans_le (Nat.mul_le_mul (by omega) (by omega)), ?_⟩
    by_cases h : i ≠ 1 ∨ j ≠ 1
    · exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) (high i j h)
    push Not at h
    rw [h.1] at hu
    rw [h.2] at hv
    have eq : u*v = X 1 * Y 1 := by
      rcases hu with a | a <;> rcases hv with b | b
      · exact (hne (b.trans a.symm)).elim
      · rw [a, b]
      · rw [a, b, mul_comm]
      · exact (hne (b.trans a.symm)).elim
    rw [eq, h.1, h.2]
    decide +kernel

  have exclude_product (k z : ℕ) (hz : z = X k ∨ z = Y k) (U : Finset ℕ)
      (hU : U ⊆ (q k).1.toFinset) (hp : ∏ u ∈ U, u = z) : False := by
    let T := U.erase 1
    have hT : ∏ u ∈ T, u = z := by
      by_cases h : 1 ∈ U
      · simpa only [T, mul_one, hp] using prod_erase_mul U (fun u => u) h
      · simpa [T, erase_eq_of_notMem h] using hp
    have older (u : ℕ) (hu : u ∈ T) :
        u ∈ S ∨ ∃ i, i+67 ≤ k ∧ (u = X i ∨ u = Y i) := by
      rcases term_origin k u (List.mem_toFinset.mp (hU (mem_of_mem_erase hu))) with
        h | ⟨i, hi, h⟩
      · exact Or.inl h
      refine Or.inr ⟨i, ?_, h⟩
      by_contra! hclose
      have hd : u ∣ z := hT ▸ dvd_prod_of_mem (fun u => u) hu
      have n := fun a b => nearby a b i k hi (by omega)
      rcases h with rfl | rfl <;> rcases hz with rfl | rfl
      · exact n false false hd
      · exact n false true hd
      · exact n true false hd
      · exact n true true hd
    have cut : T ⊆ (q (k-66)).1.toFinset.erase 1 := by
      intro u hu
      refine mem_erase.mpr ⟨ne_of_mem_erase hu, List.mem_toFinset.mpr ?_⟩
      rcases older u hu with h | ⟨i, hi, h⟩
      · exact prefix_mem_mono (Nat.zero_le _) h
      apply prefix_mem_mono (i := i+1) (by omega)
      rcases h with rfl | rfl
      · exact (pair_mem_next i).1
      · exact (pair_mem_next i).2
    obtain ⟨u, hu, hnew⟩ : ∃ u ∈ T, u ∉ S := by
      by_contra! allSeed
      have hd := prod_dvd_prod_of_subset T S.toFinset (fun u => u)
        (fun u h => List.mem_toFinset.mpr (allSeed u h))
      rw [hT] at hd
      rcases hz with rfl | rfl
      · exact (seed_free k).1 hd
      · exact (seed_free k).2 hd
    obtain ⟨i, hi, huv⟩ := (older u hu).resolve_left hnew
    have hzlo : X k ≤ z := by have := pair_order k; omega
    obtain ⟨v,hv,hvnew⟩ : ∃ v ∈ T.erase u, v ∉ S := by
      by_contra! rest
      have hd := prod_dvd_prod_of_subset (T.erase u) S.toFinset (fun t => t)
        (fun t ht => List.mem_toFinset.mpr (rest t ht))
      have vle : (∏ t ∈ T.erase u, t) ≤ P := Nat.le_of_dvd (by decide +kernel) hd
      have huY : u ≤ Y i := by have := pair_order i; omega
      apply hzlo.not_gt
      calc
        z = (∏ t ∈ T.erase u, t) * u := ((prod_erase_mul T (fun t => t) hu).trans hT).symm
        _ ≤ P * Y i := Nat.mul_le_mul vle huY
        _ < X k := (large_jump i).trans_le (xmono hi)
    have many : 3 ≤ T.card := by
      by_contra! few
      have he := card_erase_of_mem hu
      have vp := card_pos.mpr (show (T.erase u).Nonempty from ⟨v,hv⟩)
      obtain ⟨w,hw⟩ := card_eq_one.mp (show (T.erase u).card = 1 by omega)
      have hs : T.erase u = {v} := by
        have eq : v = w := mem_singleton.mp (hw ▸ hv)
        rw [hw,eq]
      have eq : u*v = z := by
        rw [mul_comm]
        simpa only [hs, prod_singleton] using (prod_erase_mul T (fun t => t) hu).trans hT
      obtain ⟨j,_,hj⟩ := (older v (mem_of_mem_erase hv)).resolve_left hvnew
      have hzhi : z ≤ Y k := by have := pair_order k; omega
      obtain ⟨lo, up⟩ := bracket i j u v huv hj (ne_of_mem_erase hv)
      by_cases h : k ≤ i+j+8
      · exact lo.not_ge (eq.le.trans (hzhi.trans (ymono h)))
      · exact up.not_ge ((xmono (by omega)).trans (hzlo.trans_eq eq.symm))
    have no : (∏ t ∈ T, t) ≠ X k ∧ (∏ t ∈ T, t) ≠ Y k := by
      by_cases h : ∃ s ∈ T, s ∈ S
      · exact mixed k T cut many h ⟨u, hu, hnew, v, hv, hvnew⟩
      have getIndex (v : ℕ) : ∃ j, v ∈ T → j+67 ≤ k ∧ (v = X j ∨ v = Y j) := by
        by_cases hv : v ∈ T
        · obtain ⟨j,hj⟩ := (older v hv).resolve_left (fun hs => h ⟨v,hv,hs⟩)
          exact ⟨j, fun _ => hj⟩
        · exact ⟨0,fun h => (hv h).elim⟩
      choose idx hidx using getIndex
      have hit : (∏ v ∈ T, v) = X k ∨ (∏ v ∈ T, v) = Y k := by rw [hT]; exact hz
      obtain ⟨L, hadd, hx, hy⟩ := OMA.Product126326.pair_logs X Y rx ry
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have terms (v : ℕ) (hv : v ∈ T) := (hidx v hv).2
      have pos (v : ℕ) (hv : v ∈ T) : 0 < v := by
        have h0 : 0 < X 0 := by decide +kernel
        have h1 := h0.trans_le (xmono (Nat.zero_le (idx v)))
        have h2 := (pair_order (idx v)).1
        rcases terms v hv with e | e <;> omega
      obtain ⟨size, growth⟩ := OMA.Product126326.generated_product_gap
        X Y idx L hadd hx hy k z hz T pos many terms hT
      change 40 * (∑ v ∈ T, idx v) + 342 * T.card +
          8 * (T.filter (fun v => v = Y (idx v))).card < 40 * k + 352 at growth
      have hn : ¬ 9 ∣ ∏ v ∈ T, v := by
        rcases hit with e | e <;> rw [e]
        · exact (x_mod k).1
        · exact y_mod k
      have out : k + 4 ≤ 3 * padicValNat 2 (∏ v ∈ T, v) := by
        rcases hit with e | e <;> rw [e]
        · have hv := x_val k
          split_ifs at hv <;> omega
        · have := y_val k; omega
      rw [product_valuation T (fun e => hn (e ▸ dvd_zero _))] at out
      have weight : 40 * (∑ v ∈ T, idx v) + 342 * T.card +
          8 * (T.filter (fun v => v = Y (idx v))).card <
          120 * (∑ v ∈ T, padicValNat 2 v) + 192 := by
        omega
      have bound (v : ℕ) (hv : v ∈ T) (hY : v ≠ Y (idx v)) :
          3 * padicValNat 2 v ≤ idx v + 6 + if 3 ∣ v then 3 else 0 := by
        have hx := (hidx v hv).2.resolve_right hY
        have xbound (j : ℕ) : 3 * padicValNat 2 (X j) ≤ j + 6 +
            if 3 ∣ X j then 3 else 0 := by
          have he := x_val j
          by_cases hj : j%6 = 3
          · rw [if_pos hj] at he
            rw [if_pos ((x_mod j).2 hj)]
            omega
          · rw [if_neg hj] at he
            omega
        simpa only [← hx] using xbound (idx v)
      have highY := high_second T idx Y bound hn (Or.inl size) weight
      exact onlyNew k T (fun s hs => mem_sdiff.mpr
        ⟨mem_of_mem_erase (cut hs), fun hm => h ⟨s, hs, List.mem_toFinset.mp hm⟩⟩)
        size idx hidx highY weight
    exact hz.elim (fun h => no.1 (hT.trans h)) (fun h => no.2 (hT.trans h))

  intro k
  constructor
  · rintro ⟨U, hU, _, hp⟩
    exact exclude_product k (X k) (Or.inl rfl) U hU hp
  · rintro ⟨U, hU, _, hp⟩
    change ∏ u ∈ U, u = Y k at hp
    have no : X k ∉ U := by
      intro h
      have hd : X k ∣ Y k := hp ▸ dvd_prod_of_mem (fun u => u) h
      obtain ⟨t, ht⟩ := hd
      have big := (pair_order k).1
      have ht' : 1 < t := Nat.lt_of_mul_lt_mul_left (show X k * 1 < X k * t by rw [mul_one, ← ht]; exact big)
      have bound : X k * 2 ≤ Y k := (Nat.mul_le_mul_left _ ht').trans_eq ht.symm
      have inv := pair_invariant k
      dsimp only [Y, X] at bound
      omega
    apply exclude_product k (Y k) (Or.inr rfl) U _ hp
    intro u hu
    have h := List.mem_toFinset.mp (hU hu)
    change u ∈ (q k).1 ++ [X k] at h
    simp only [List.mem_append, List.mem_singleton] at h
    exact List.mem_toFinset.mpr (h.resolve_right (fun he => no (he ▸ hu)))

end

end OMA.R_oeis_a126326_R1_H1_R1
