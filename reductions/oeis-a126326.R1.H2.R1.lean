import OMAReductions.R_oeis_a126326_R1

/- For the recurrence from https://github.com/lefttosolve2/open-math-agents/pull/125829,
   squares and cubes of all sufficiently late terms lie strictly between consecutive candidates.
   The exact finite base cases are checked by the kernel. -/

namespace OMA.A126326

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


end OMA.A126326

namespace OMA.A126326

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

theorem cubic_pair_square_gap (x y : ℕ → ℝ)
    (hx : ∀ k, x (k + 3) = 2 * x (k + 2) + 4 * x (k + 1) - 2 * x k)
    (hy : ∀ k, y (k + 3) = 2 * y (k + 2) + 4 * y (k + 1) - 2 * y k)
    (hx0 : x 0 = 15620) (hx1 : x 1 = 48364) (hx2 : x 2 = 149028)
    (hy0 : y 0 = 19556) (hy1 : y 1 = 61552) (hy2 : y 2 = 188140)
    {k : ℕ} (hk : 3 ≤ k) :
    (y (2 * k + 8) < (x k) ^ 2 ∧ (x k) ^ 2 < x (2 * k + 9)) ∧
    (y (2 * k + 8) < (y k) ^ 2 ∧ (y k) ^ 2 < x (2 * k + 9)) := by
  obtain ⟨r, hrlo, hrhi, hroot⟩ := exists_spectral_root
  have hr : 0 < r := by linarith
  have hrp := pow_pos hr k
  have hxk := cubic_x_bounds x hrlo hrhi hroot hx hx0 hx1 hx2 hk
  have hyk := cubic_y_bounds y hrlo hrhi hroot hy hy0 hy1 hy2 hk
  have hhigh := (cubic_x_bounds x hrlo hrhi hroot hx hx0 hx1 hx2
    (show 3 ≤ 2 * k + 9 by omega)).1
  have hlow := (cubic_y_bounds y hrlo hrhi hroot hy hy0 hy1 hy2
    (show 3 ≤ 2 * k + 8 by omega)).2
  have hr8 : 19850 * r ^ 8 < (15650 : ℝ) ^ 2 := by
    calc
      19850 * r ^ 8 ≤ 19850 * (3087 / 1000 : ℝ) ^ 8 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (by linarith) _) (by norm_num)
      _ < (15650 : ℝ) ^ 2 := by norm_num
  have hr9 : (19850 : ℝ) ^ 2 < 15650 * r ^ 9 := by
    calc
      (19850 : ℝ) ^ 2 < 15650 * (3086 / 1000 : ℝ) ^ 9 := by norm_num
      _ ≤ 15650 * r ^ 9 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by norm_num)
  have midlow : y (2 * k + 8) < (15650 * r ^ k) ^ 2 := by
    apply hlow.trans
    rw [pow_add, show 2 * k = k * 2 by omega, pow_mul]
    nlinarith only [mul_lt_mul_of_pos_right hr8 (pow_pos hrp 2)]
  have midhigh : (19850 * r ^ k) ^ 2 < x (2 * k + 9) := by
    refine lt_trans ?_ hhigh
    rw [pow_add, show 2 * k = k * 2 by omega, pow_mul]
    nlinarith only [mul_lt_mul_of_pos_right hr9 (pow_pos hrp 2)]
  have bracket (z : ℝ) (hzlo : 15650 * r ^ k < z) (hzhi : z < 19850 * r ^ k) :
      y (2 * k + 8) < z ^ 2 ∧ z ^ 2 < x (2 * k + 9) := by
    have hzp : 0 ≤ z := (by positivity : 0 ≤ 15650 * r ^ k).trans hzlo.le
    exact ⟨midlow.trans ((sq_lt_sq₀ (by positivity) hzp).mpr hzlo),
      ((sq_lt_sq₀ hzp (by positivity)).mpr hzhi).trans midhigh⟩
  exact ⟨bracket _ hxk.1 (hxk.2.trans (mul_lt_mul_of_pos_right (by norm_num) hrp)),
    bracket _ ((mul_lt_mul_of_pos_right (by norm_num) hrp).trans hyk.1) hyk.2⟩


private theorem scaled_cubic_power (r a : ℝ) (i j : ℕ) :
    a * r ^ (3 * i + j) = (a * r ^ j) * (r ^ i) ^ 3 := by
  rw [pow_add, show 3 * i = i * 3 by omega, pow_mul]
  ring

/-- The cubes of the two sequences fall in successive gaps of the sorted pairs. -/
theorem pair_cube_gap_real (x y : ℕ → ℝ)
    (hx : ∀ i, x (i + 3) = 2 * x (i + 2) + 4 * x (i + 1) - 2 * x i)
    (hy : ∀ i, y (i + 3) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (hx0 : x 0 = 15620) (hx1 : x 1 = 48364) (hx2 : x 2 = 149028)
    (hy0 : y 0 = 19556) (hy1 : y 1 = 61552) (hy2 : y 2 = 188140)
    {i : ℕ} (hi : 3 ≤ i) :
    (x (3 * i + 17) < x i ^ 3 ∧ x i ^ 3 < y (3 * i + 17)) ∧
    (y (3 * i + 17) < y i ^ 3 ∧ y i ^ 3 < x (3 * i + 18)) := by
  obtain ⟨r, hrlo, hrhi, hroot⟩ := exists_spectral_root
  have hr : 0 < r := by linarith
  have lo (j : ℕ) : (3086 / 1000 : ℝ) ^ j ≤ r ^ j :=
    pow_le_pow_left₀ (by norm_num) (by linarith) j
  have hi' (j : ℕ) : r ^ j ≤ (3087 / 1000 : ℝ) ^ j :=
    pow_le_pow_left₀ hr.le (by linarith) j
  have xLower : 15662 * r ^ 17 < (15650 : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_left (hi' 17) (by norm_num)).trans_lt (by norm_num)
  have xUpper : (15662 : ℝ) ^ 3 < 19783 * r ^ 17 :=
    (by norm_num : (15662 : ℝ) ^ 3 < 19783 * (3086 / 1000 : ℝ) ^ 17).trans_le
      (mul_le_mul_of_nonneg_left (lo 17) (by norm_num))
  have yLower : 19850 * r ^ 17 < (19783 : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_left (hi' 17) (by norm_num)).trans_lt (by norm_num)
  have yUpper : (19850 : ℝ) ^ 3 < 15650 * r ^ 18 :=
    (by norm_num : (19850 : ℝ) ^ 3 < 15650 * (3086 / 1000 : ℝ) ^ 18).trans_le
      (mul_le_mul_of_nonneg_left (lo 18) (by norm_num))
  have xBound {j : ℕ} (hj : 3 ≤ j) := cubic_x_bounds x hrlo hrhi hroot hx hx0 hx1 hx2 hj
  have yBound {j : ℕ} (hj : 3 ≤ j) := cubic_y_bounds y hrlo hrhi hroot hy hy0 hy1 hy2 hj
  have hxpos : 0 ≤ x i := (by positivity : 0 ≤ 15650 * r ^ i).trans (xBound hi).1.le
  have hypos : 0 ≤ y i := (by positivity : 0 ≤ 19783 * r ^ i).trans (yBound hi).1.le
  have hp := pow_pos (pow_pos hr i) 3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc
      x (3 * i + 17) < 15662 * r ^ (3 * i + 17) := (xBound (by omega)).2
      _ < (15650 * r ^ i) ^ 3 := by
        rw [scaled_cubic_power, mul_pow]
        exact mul_lt_mul_of_pos_right xLower hp
      _ < x i ^ 3 := pow_lt_pow_left₀ (xBound hi).1 (by positivity) (by decide)
  · calc
      x i ^ 3 < (15662 * r ^ i) ^ 3 := pow_lt_pow_left₀ (xBound hi).2 hxpos (by decide)
      _ < 19783 * r ^ (3 * i + 17) := by
        rw [scaled_cubic_power, mul_pow]
        exact mul_lt_mul_of_pos_right xUpper hp
      _ < y (3 * i + 17) := (yBound (by omega)).1
  · calc
      y (3 * i + 17) < 19850 * r ^ (3 * i + 17) := (yBound (by omega)).2
      _ < (19783 * r ^ i) ^ 3 := by
        rw [scaled_cubic_power, mul_pow]
        exact mul_lt_mul_of_pos_right yLower hp
      _ < y i ^ 3 := pow_lt_pow_left₀ (yBound hi).1 (by positivity) (by decide)
  · calc
      y i ^ 3 < (19850 * r ^ i) ^ 3 := pow_lt_pow_left₀ (yBound hi).2 hypos (by decide)
      _ < 15650 * r ^ (3 * i + 18) := by
        rw [scaled_cubic_power, mul_pow]
        exact mul_lt_mul_of_pos_right yUpper hp
      _ < x (3 * i + 18) := (xBound (by omega)).1

end OMA.A126326

namespace OMA.A126326

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem exclude_squares_and_cubes :
    let PairState := (List ℕ × ℕ × ℕ × ℕ)
    let PairSeed := (([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594],
        6594, 3936, 1504) : PairState)
    let FirstValue := (fun (t : PairState) =>
      2 * Prod.fst (Prod.snd t) + Prod.fst (Prod.snd (Prod.snd t)) - Prod.snd (Prod.snd (Prod.snd t)))
    let SecondValue := (fun (t : PairState) =>
      FirstValue t + Prod.fst (Prod.snd (Prod.snd t)))
    let PairStep := (fun (t : PairState) =>
      (Prod.fst t ++ [FirstValue t, SecondValue t], SecondValue t,
        2 * Prod.fst (Prod.snd t), Prod.fst (Prod.snd (Prod.snd t))))
    let q := (fun k : ℕ => PairStep^[k] PairSeed)
    let X := (fun k : ℕ => FirstValue (q k))
    let Y := (fun k : ℕ => SecondValue (q k))
    ∀ k, ((∀ u ∈ (q k).1, u ^ 2 ≠ X k) ∧ (∀ u ∈ (q k).1 ++ [X k], u ^ 2 ≠ Y k)) ∧
      ((∀ u ∈ (q k).1, u ^ 3 ≠ X k) ∧ (∀ u ∈ (q k).1 ++ [X k], u ^ 3 ≠ Y k)) := by
  intro PairState PairSeed FirstValue SecondValue PairStep q X Y
  have pair_advance (k : ℕ) :
      q (k + 1) = ((q k).1 ++ [X k, Y k], Y k, 2 * (q k).2.1, (q k).2.2.1) := by
    exact Function.iterate_succ_apply' _ _ _

  have pair_invariant (k : ℕ) :
      (q k).2.2.1 < (q k).2.1 ∧ 2 * (q k).2.2.2 < (q k).2.2.1 ∧ 0 < (q k).2.2.2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pair_advance]
      dsimp only [Y, SecondValue, FirstValue] at ih ⊢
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
      (X k : ℝ) = 2 * (q k).2.1 + (q k).2.2.1 - (q k).2.2.2 ∧
      (Y k : ℝ) = X k + (q k).2.2.1 ∧
      ((q (k + 1)).2.1 : ℝ) = Y k ∧
      ((q (k + 1)).2.2.1 : ℝ) = 2 * (q k).2.1 ∧
      ((q (k + 1)).2.2.2 : ℝ) = (q k).2.2.1 := by
    have inv := pair_invariant k
    have hd : (q k).2.2.2 ≤ 2 * (q k).2.1 + (q k).2.2.1 := by omega
    simp only [pair_advance, X, Y, SecondValue, FirstValue, Nat.cast_add, Nat.cast_sub hd,
      Nat.cast_mul, Nat.cast_ofNat, and_self]

  have pair_recurrences (k : ℕ) :
      (X (k + 3) : ℝ) = 2 * X (k + 2) + 4 * X (k + 1) - 2 * X k ∧
      (Y (k + 3) : ℝ) = 2 * Y (k + 2) + 4 * Y (k + 1) - 2 * Y k := by
    obtain ⟨a, b, c, d, e⟩ := pair_laws k
    obtain ⟨f, g, h, i, j⟩ := pair_laws (k + 1)
    obtain ⟨l, m, o, p, r⟩ := pair_laws (k + 2)
    obtain ⟨s, t, _, _, _⟩ := pair_laws (k + 3)
    constructor <;> linarith only [a, b, c, d, e, f, g, h, i, j, l, m, o, p, r, s, t]

  have term_origin (k u : ℕ) (hu : u ∈ (q k).1) :
      u ∈ PairSeed.1 ∨ ∃ i < k, u = X i ∨ u = Y i := by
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

  have early_or_late (k u : ℕ) (hu : u ∈ (q k).1) :
      u ∈ (q 3).1 ∨ ∃ i, 3 ≤ i ∧ (u = X i ∨ u = Y i) := by
    rcases term_origin k u hu with hseed | ⟨i, _, hterm⟩
    · exact Or.inl (prefix_mem_mono (Nat.zero_le 3) hseed)
    · by_cases hi : 3 ≤ i
      · exact Or.inr ⟨i, hi, hterm⟩
      · apply Or.inl
        apply prefix_mem_mono (i := i + 1) (by omega)
        rcases hterm with rfl | rfl
        · exact (pair_mem_next i).1
        · exact (pair_mem_next i).2

  have early_square_gap :
      ∀ u ∈ (q 3).1, u ^ 2 < X 0 ∨
        ∃ i : Fin 15,
          (X (i : ℕ) < u ^ 2 ∧ u ^ 2 < Y (i : ℕ)) ∨
          (Y (i : ℕ) < u ^ 2 ∧ u ^ 2 < X ((i : ℕ) + 1)) := by
    decide +kernel

  have early_square_avoids (u : ℕ) (hu : u ∈ (q 3).1) (k : ℕ) : u ^ 2 ≠ X k ∧ u ^ 2 ≠ Y k := by
    rcases early_square_gap u hu with h | ⟨i, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
    · have h' := h.trans_le (xmono (Nat.zero_le k))
      exact ⟨h'.ne, (h'.trans (pair_order k).1).ne⟩
    · constructor
      · by_cases hk : k ≤ (i : ℕ)
        · exact ((xmono hk).trans_lt hlo).ne'
        · exact (hhi.trans ((pair_order i).2.trans_le (xmono (by omega)))).ne
      · by_cases hk : (i : ℕ) ≤ k
        · exact (hhi.trans_le (ymono hk)).ne
        · exact (((pair_order k).2.trans_le (xmono (by omega))).trans hlo).ne'
    · by_cases hk : k ≤ (i : ℕ)
      · have h := (ymono hk).trans_lt hlo
        exact ⟨((pair_order k).1.trans h).ne', h.ne'⟩
      · have h := hhi.trans_le (xmono (by omega : (i : ℕ) + 1 ≤ k))
        exact ⟨h.ne, (h.trans (pair_order k).1).ne⟩

  have same_pair_power_avoids (k j : ℕ) (hj : 2 ≤ j) :
      X k ^ j ≠ Y k := by
    have b := pair_invariant k
    have hx : X k = 2 * (q k).2.1 + (q k).2.2.1 - (q k).2.2.2 := rfl
    have hy : Y k = X k + (q k).2.2.1 := rfl
    have bound : 2 ≤ X k := by omega
    have size : Y k < 2 * X k := by omega
    have sq : 2 * X k ≤ X k ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ bound
    exact (size.trans_le (sq.trans (Nat.pow_le_pow_right (by omega) hj))).ne'

  have late_square_gap {i : ℕ} (hi : 3 ≤ i) :
      (Y (2 * i + 8) < X i ^ 2 ∧ X i ^ 2 < X (2 * i + 9)) ∧
      (Y (2 * i + 8) < Y i ^ 2 ∧ Y i ^ 2 < X (2 * i + 9)) := by
    have real_gap := cubic_pair_square_gap (fun k => (X k : ℝ)) (fun k => (Y k : ℝ))
      (fun k => (pair_recurrences k).1) (fun k => (pair_recurrences k).2)
      (by exact_mod_cast (show X 0 = 15620 by decide))
      (by exact_mod_cast (show X 1 = 48364 by decide))
      (by exact_mod_cast (show X 2 = 149028 by decide))
      (by exact_mod_cast (show Y 0 = 19556 by decide))
      (by exact_mod_cast (show Y 1 = 61552 by decide))
      (by exact_mod_cast (show Y 2 = 188140 by decide)) hi
    rcases real_gap with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩,
      ⟨by exact_mod_cast c, by exact_mod_cast d⟩⟩

  have avoids_between_pairs {z i : ℕ} (lower : Y i < z) (upper : z < X (i + 1))
      (k : ℕ) : z ≠ X k ∧ z ≠ Y k := by
    by_cases hk : k ≤ i
    · have h := (ymono hk).trans_lt lower
      exact ⟨((pair_order k).1.trans h).ne', h.ne'⟩
    · have h := upper.trans_le (xmono (by omega : i + 1 ≤ k))
      exact ⟨h.ne, (h.trans (pair_order k).1).ne⟩

  have late_cube_gap {i : ℕ} (hi : 3 ≤ i) :
      (X (3 * i + 17) < X i ^ 3 ∧ X i ^ 3 < Y (3 * i + 17)) ∧
      (Y (3 * i + 17) < Y i ^ 3 ∧ Y i ^ 3 < X (3 * i + 18)) := by
    have h := pair_cube_gap_real (fun k => (X k : ℝ)) (fun k => (Y k : ℝ))
      (fun k => (pair_recurrences k).1) (fun k => (pair_recurrences k).2)
      (by exact_mod_cast (show X 0 = 15620 by decide))
      (by exact_mod_cast (show X 1 = 48364 by decide))
      (by exact_mod_cast (show X 2 = 149028 by decide))
      (by exact_mod_cast (show Y 0 = 19556 by decide))
      (by exact_mod_cast (show Y 1 = 61552 by decide))
      (by exact_mod_cast (show Y 2 = 188140 by decide)) hi
    rcases h with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩,
      ⟨by exact_mod_cast c, by exact_mod_cast d⟩⟩

  have any_previous_square_avoids (k u : ℕ) (hu : u ∈ (q k).1) :
      u ^ 2 ≠ X k ∧ u ^ 2 ≠ Y k := by
    rcases early_or_late k u hu with hearly | ⟨i, hi, rfl | rfl⟩
    · exact early_square_avoids u hearly k
    · exact avoids_between_pairs (late_square_gap hi).1.1 (late_square_gap hi).1.2 k
    · exact avoids_between_pairs (late_square_gap hi).2.1 (late_square_gap hi).2.2 k
  have early_cube_check :
      ∀ u ∈ (q 3).1, (∀ i : Fin 25, u ^ 3 ≠ X i ∧ u ^ 3 ≠ Y i) ∧ u ^ 3 < X 25 := by
    decide +kernel

  have early_cube_avoids (u : ℕ) (hu : u ∈ (q 3).1) (k : ℕ) :
      u ^ 3 ≠ X k ∧ u ^ 3 ≠ Y k := by
    obtain ⟨hsmall, hlarge⟩ := early_cube_check u hu
    by_cases hk : k < 25
    · exact hsmall ⟨k, hk⟩
    · have hx := hlarge.trans_le (xmono (by omega : 25 ≤ k))
      exact ⟨hx.ne, (hx.trans (pair_order k).1).ne⟩

  have avoids_inside_pair {z i : ℕ} (hlo : X i < z) (hhi : z < Y i)
      (k : ℕ) : z ≠ X k ∧ z ≠ Y k := by
    constructor
    · by_cases hk : k ≤ i
      · exact ((xmono hk).trans_lt hlo).ne'
      · exact (hhi.trans ((pair_order i).2.trans_le (xmono (by omega)))).ne
    · by_cases hk : i ≤ k
      · exact (hhi.trans_le (ymono hk)).ne
      · exact (((pair_order k).2.trans_le (xmono (by omega))).trans hlo).ne'

  have any_previous_cube_avoids (k u : ℕ) (hu : u ∈ (q k).1) :
      u ^ 3 ≠ X k ∧ u ^ 3 ≠ Y k := by
    rcases early_or_late k u hu with hearly | ⟨i, hi, rfl | rfl⟩
    · exact early_cube_avoids u hearly k
    · exact avoids_inside_pair (late_cube_gap hi).1.1 (late_cube_gap hi).1.2 k
    · apply avoids_between_pairs (late_cube_gap hi).2.1 _ k
      simpa [Nat.add_assoc] using (late_cube_gap hi).2.2

  have excludes (j : ℕ) (hj : 2 ≤ j) (avoid : ∀ k u, u ∈ (q k).1 → u ^ j ≠ X k ∧ u ^ j ≠ Y k)
      (k : ℕ) : (∀ u ∈ (q k).1, u ^ j ≠ X k) ∧ (∀ u ∈ (q k).1 ++ [X k], u ^ j ≠ Y k) := by
    refine ⟨fun u hu => (avoid k u hu).1, ?_⟩
    intro u hu
    rcases List.mem_append.mp hu with hold | hnew
    · exact (avoid k u hold).2
    · obtain rfl := List.mem_singleton.mp hnew
      exact same_pair_power_avoids k j hj
  intro k
  exact ⟨excludes 2 le_rfl any_previous_square_avoids k,
    excludes 3 (by decide) any_previous_cube_avoids k⟩

theorem no_power_from_cases {l : List ℕ} {x : ℕ}
    (square : ∀ u ∈ l, u ^ 2 ≠ x) (cube : ∀ u ∈ l, u ^ 3 ≠ x)
    (odd : ¬∃ u ∈ l, ∃ j : ℕ, 5 ≤ j ∧ Odd j ∧ u ^ j = x)
    (even : ¬∃ u ∈ l, ∃ j : ℕ, 4 ≤ j ∧ Even j ∧ u ^ j = x) :
    ¬∃ u ∈ l, ∃ j : ℕ, 2 ≤ j ∧ u ^ j = x := by
  rintro ⟨u, hu, j, hj, hjx⟩
  rcases eq_or_lt_of_le hj with rfl | hj'
  · exact square u hu hjx
  · rcases Nat.even_or_odd j with hev | hod
    · have hj4 : 4 ≤ j := by
        obtain ⟨m, hm⟩ := hev
        omega
      exact even ⟨u, hu, j, hj4, hev, hjx⟩
    · rcases eq_or_ne j 3 with rfl | hj3
      · exact cube u hu hjx
      · have hj5 : 5 ≤ j := by
          obtain ⟨m, hm⟩ := hod
          omega
        exact odd ⟨u, hu, j, hj5, hod, hjx⟩

end OMA.A126326

namespace OMA.R_oeis_a126326_R1_H2_R1

open OMA.A126326

/-- No newly generated term is an odd power with exponent at least five. -/
def H1 : Prop :=
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l, e, h, d) => let x := 2 * e + h - d; (l ++ [x, x + h], x + h, 2 * e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594],
      6594, 3936, 1504)
  ∀ k, let (l, e, h, d) := step^[k] seed; let x := 2 * e + h - d
    (¬∃ u ∈ l, ∃ j : ℕ, 5 ≤ j ∧ Odd j ∧ u ^ j = x) ∧
    (¬∃ u ∈ l ++ [x], ∃ j : ℕ, 5 ≤ j ∧ Odd j ∧ u ^ j = x + h)

/-- No newly generated term is an even power with exponent at least four. -/
def H2 : Prop :=
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l, e, h, d) => let x := 2 * e + h - d; (l ++ [x, x + h], x + h, 2 * e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594],
      6594, 3936, 1504)
  ∀ k, let (l, e, h, d) := step^[k] seed; let x := 2 * e + h - d
    (¬∃ u ∈ l, ∃ j : ℕ, 4 ≤ j ∧ Even j ∧ u ^ j = x) ∧
    (¬∃ u ∈ l ++ [x], ∃ j : ℕ, 4 ≤ j ∧ Even j ∧ u ^ j = x + h)

theorem main : H1 → H2 → OMA.R_oeis_a126326_R1.H2 := by
  intro hodd heven k
  have odd := hodd k
  have even := heven k
  obtain ⟨square, cube⟩ := exclude_squares_and_cubes k
  exact ⟨no_power_from_cases square.1 cube.1 odd.1 even.1,
    no_power_from_cases square.2 cube.2 odd.2 even.2⟩

end OMA.R_oeis_a126326_R1_H2_R1
