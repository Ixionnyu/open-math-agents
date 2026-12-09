import OMAReductions.R_oeis_a126326_R1

/- For the recurrence from https://github.com/lefttosolve2/open-math-agents/pull/125829,
   powers with exponents two through ten of late terms lie strictly between consecutive candidates.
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

private theorem scaled_power (r a : ℝ) (i e j : ℕ) :
    a * r ^ (e * i + j) = (a * r ^ j) * (r ^ i) ^ e := by
  rw [pow_add, Nat.mul_comm e i, pow_mul]
  ring

/-- Coefficient comparisons suffice to locate a power at the shifted index `e * i + j`. -/
theorem power_gap_of_coefficients {r a b c d z left right : ℝ} {e i j k : ℕ}
    (hr : 0 < r) (ha : 0 ≤ a) (he : e ≠ 0)
    (hzlo : a * r ^ i < z) (hzhi : z < b * r ^ i)
    (hleft : left < c * r ^ (e * i + j)) (hright : d * r ^ (e * i + k) < right)
    (hc : c * r ^ j < a ^ e) (hd : b ^ e < d * r ^ k) :
    left < z ^ e ∧ z ^ e < right := by
  have hz : 0 ≤ z := (mul_nonneg ha (pow_nonneg hr.le i)).trans hzlo.le
  have hscale := pow_pos (pow_pos hr i) e
  constructor
  · calc
      left < c * r ^ (e * i + j) := hleft
      _ < (a * r ^ i) ^ e := by
        rw [scaled_power, mul_pow]
        exact mul_lt_mul_of_pos_right hc hscale
      _ < z ^ e := pow_lt_pow_left₀ hzlo (mul_nonneg ha (pow_nonneg hr.le i)) he
  · calc
      z ^ e < (b * r ^ i) ^ e := pow_lt_pow_left₀ hzhi hz he
      _ < d * r ^ (e * i + k) := by
        rw [scaled_power, mul_pow]
        exact mul_lt_mul_of_pos_right hd hscale
      _ < right := hright

end OMA.A126326

namespace OMA.A126326

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Exact rational comparisons locate each bounded power in a consecutive gap. -/
theorem bounded_power_gap_real (x y : ℕ → ℝ)
    (hx : ∀ i, x (i + 3) = 2 * x (i + 2) + 4 * x (i + 1) - 2 * x i)
    (hy : ∀ i, y (i + 3) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (hx0 : x 0 = 15620) (hx1 : x 1 = 48364) (hx2 : x 2 = 149028)
    (hy0 : y 0 = 19556) (hy1 : y 1 = 61552) (hy2 : y 2 = 188140)
    (k : Fin 9) (side : Bool) {i : ℕ} (hi : 3 ≤ i) :
    let z := (if side then y i else x i) ^ (k.val + 2)
    ∃ j, (x j < z ∧ z < y j) ∨ (y j < z ∧ z < x (j + 1)) := by
  intro z
  -- The side is false for the first term of a pair and true for the second.
  -- Each entry specifies two adjacent endpoints by side and relative index.
  let gaps : Fin 9 → ((Bool × ℕ) × (Bool × ℕ)) × ((Bool × ℕ) × (Bool × ℕ)) := ![
    (((true, 8), (false, 9)), ((true, 8), (false, 9))),
    (((false, 17), (true, 17)), ((true, 17), (false, 18))),
    (((true, 25), (false, 26)), ((true, 26), (false, 27))),
    (((true, 34), (false, 35)), ((true, 35), (false, 36))),
    (((true, 42), (false, 43)), ((false, 44), (true, 44))),
    (((true, 51), (false, 52)), ((true, 52), (false, 53))),
    (((true, 59), (false, 60)), ((true, 61), (false, 62))),
    (((true, 68), (false, 69)), ((true, 70), (false, 71))),
    (((false, 77), (true, 77)), ((true, 79), (false, 80)))]
  let gap (k : Fin 9) (s : Bool) := if s then (gaps k).2 else (gaps k).1
  let val (s : Bool) (j : ℕ) := if s then y j else x j
  let low (s : Bool) : ℕ := if s then 19783 else 15650
  let high (s : Bool) : ℕ := if s then 19850 else 15662
  have endpoints (k : Fin 9) (s : Bool) :
      let g := gap k s
      high g.1.1 * 3086131 ^ g.1.2 < low s ^ (k.val + 2) * 1000000 ^ g.1.2 ∧
      high s ^ (k.val + 2) * 1000000 ^ g.2.2 < low g.2.1 * 3086130 ^ g.2.2 := by
    fin_cases k <;> cases s <;> decide +kernel
  have adjacent (k : Fin 9) (s : Bool) :
      let g := gap k s
      (g.1.1 = false ∧ g.2.1 = true ∧ g.2.2 = g.1.2) ∨
        (g.1.1 = true ∧ g.2.1 = false ∧ g.2.2 = g.1.2 + 1) := by
    fin_cases k <;> cases s <;> decide +kernel
  let g := gap k side
  let e := k.val + 2
  obtain ⟨r, hrlo, hrhi, hroot⟩ := exists_spectral_root
  have hr : 0 < r := by linarith
  have bounds (s : Bool) {j : ℕ} (hj : 3 ≤ j) :
      (low s : ℝ) * r ^ j < val s j ∧ val s j < (high s : ℝ) * r ^ j := by
    cases s
    · exact cubic_x_bounds x hrlo hrhi hroot hx hx0 hx1 hx2 hj
    · exact cubic_y_bounds y hrlo hrhi hroot hy hy0 hy1 hy2 hj
  have he : 0 < e := by dsimp [e]; omega
  have hindex (j : ℕ) : 3 ≤ e * i + j := by
    have hmul := Nat.mul_le_mul_right i (show 1 ≤ e by omega)
    omega
  have hn := endpoints k side
  have hl : (high g.1.1 : ℝ) * (3086131 / 1000000 : ℝ) ^ g.1.2 < (low side : ℝ) ^ e := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    exact_mod_cast hn.1
  have hu : (high side : ℝ) ^ e < (low g.2.1 : ℝ) * (3086130 / 1000000 : ℝ) ^ g.2.2 := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    exact_mod_cast hn.2
  have hgap := power_gap_of_coefficients hr (Nat.cast_nonneg _) he.ne' (bounds side hi).1
    (bounds side hi).2 (bounds g.1.1 (hindex g.1.2)).2 (bounds g.2.1 (hindex g.2.2)).1
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrhi _) (Nat.cast_nonneg _)).trans_lt hl)
    (hu.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrlo _) (Nat.cast_nonneg _)))
  change val g.1.1 (e * i + g.1.2) < z ∧ z < val g.2.1 (e * i + g.2.2) at hgap
  have hg : (g.1.1 = false ∧ g.2.1 = true ∧ g.2.2 = g.1.2) ∨
      (g.1.1 = true ∧ g.2.1 = false ∧ g.2.2 = g.1.2 + 1) := adjacent k side
  refine ⟨e * i + g.1.2, ?_⟩
  rcases hg with ⟨ha, hb, hj⟩ | ⟨ha, hb, hj⟩
  · exact Or.inl (by simpa only [val, ha, hb, hj, Bool.false_eq_true, if_false, if_true] using hgap)
  · exact Or.inr (by
      simpa only [val, ha, hb, hj, Nat.add_assoc, Bool.false_eq_true, if_false, if_true] using hgap)

end OMA.A126326

namespace OMA.A126326

/-- Strict gaps in the interleaved list contain no candidate at any index. -/
theorem avoids_candidate_gap {x y : ℕ → ℕ}
    (ordered : ∀ i, x i < y i ∧ y i < x (i + 1)) {z : ℕ}
    (gap : z < x 0 ∨ ∃ i, (x i < z ∧ z < y i) ∨ (y i < z ∧ z < x (i + 1)))
    (k : ℕ) : z ≠ x k ∧ z ≠ y k := by
  have xmono : Monotone x := monotone_nat_of_le_succ fun i =>
    ((ordered i).1.trans (ordered i).2).le
  have ymono : Monotone y := monotone_nat_of_le_succ fun i =>
    ((ordered i).2.trans (ordered (i + 1)).1).le
  rcases gap with below | ⟨i, ⟨lower, upper⟩ | ⟨lower, upper⟩⟩
  · have h := below.trans_le (xmono (Nat.zero_le k))
    exact ⟨h.ne, (h.trans (ordered k).1).ne⟩
  · constructor
    · by_cases hk : k ≤ i
      · exact ((xmono hk).trans_lt lower).ne'
      · exact ((upper.trans (ordered i).2).trans_le (xmono (by omega))).ne
    · by_cases hk : i ≤ k
      · exact (upper.trans_le (ymono hk)).ne
      · exact (((ordered k).2.trans_le (xmono (by omega))).trans lower).ne'
  · by_cases hk : k ≤ i
    · have h := (ymono hk).trans_lt lower
      exact ⟨((ordered k).1.trans h).ne', h.ne'⟩
    · have h := upper.trans_le (xmono (by omega : i + 1 ≤ k))
      exact ⟨h.ne, (h.trans (ordered k).1).ne⟩

/-- A certificate for exponents two through ten leaves only the two higher parity classes. -/
theorem no_power_from_bounded_cases {l : List ℕ} {x : ℕ}
    (bounded : ∀ e : Fin 9, ∀ u ∈ l, u ^ ((e : ℕ) + 2) ≠ x)
    (odd : ¬∃ u ∈ l, ∃ j : ℕ, 11 ≤ j ∧ Odd j ∧ u ^ j = x)
    (even : ¬∃ u ∈ l, ∃ j : ℕ, 12 ≤ j ∧ Even j ∧ u ^ j = x) :
    ¬∃ u ∈ l, ∃ j : ℕ, 2 ≤ j ∧ u ^ j = x := by
  rintro ⟨u, hu, j, hj, hjx⟩
  by_cases small : j ≤ 10
  · let e : Fin 9 := ⟨j - 2, by omega⟩
    have he : (e : ℕ) + 2 = j := by dsimp [e]; omega
    exact bounded e u hu (by simpa only [he] using hjx)
  · rcases Nat.even_or_odd j with hev | hod
    · have hj12 : 12 ≤ j := by
        obtain ⟨m, hm⟩ := hev
        omega
      exact even ⟨u, hu, j, hj12, hev, hjx⟩
    · exact odd ⟨u, hu, j, by omega, hod, hjx⟩

end OMA.A126326

namespace OMA.A126326

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem exclude_bounded_powers :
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
    ∀ (k : ℕ) (e : Fin 9), (∀ u ∈ (q k).1, u ^ (e.val + 2) ≠ X k) ∧
      (∀ u ∈ (q k).1 ++ [X k], u ^ (e.val + 2) ≠ Y k) := by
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

  have early_powers_avoid (u : ℕ) (hu : u ∈ (q 3).1) (j : ℕ)
      (hj : 2 ≤ j) (hj' : j ≤ 10) (k : ℕ) : u ^ j ≠ X k ∧ u ^ j ≠ Y k := by
    -- Search the first hundred pairs for the first output above each power.
    let candidates := ((q 100).1.drop 16).toArray
    let upperIndex := fun z : ℕ => candidates.findIdx (fun y => decide (z < y))
    let inGap (r z : ℕ) : Prop :=
      if r = 0 then z < X 0
      else if r % 2 = 1 then X (r / 2) < z ∧ z < Y (r / 2)
      else Y ((r - 1) / 2) < z ∧ z < X (r / 2)
    have gaps : ∀ base ∈ (q 3).1, ∀ e : Fin 9,
        let z := base ^ (e.val + 2)
        upperIndex z < 200 ∧ inGap (upperIndex z) z := by
      decide +kernel
    let e : Fin 9 := ⟨j - 2, by omega⟩
    have he : e.val + 2 = j := by dsimp [e]; omega
    have h := (gaps u hu e).2
    rw [he] at h
    dsimp only [inGap] at h
    split_ifs at h with rzero rodd
    · exact avoids_candidate_gap pair_order (Or.inl h) k
    · exact avoids_candidate_gap pair_order (Or.inr ⟨upperIndex (u ^ j) / 2, Or.inl h⟩) k
    · have hr : upperIndex (u ^ j) / 2 = (upperIndex (u ^ j) - 1) / 2 + 1 := by omega
      exact avoids_candidate_gap pair_order (Or.inr ⟨(upperIndex (u ^ j) - 1) / 2,
        Or.inr ⟨h.1, by simpa only [hr] using h.2⟩⟩) k

  have late_gap (e : Fin 9) (side : Bool) {i : ℕ} (hi : 3 ≤ i) :
      let z := (if side then Y i else X i) ^ (e.val + 2)
      ∃ j, (X j < z ∧ z < Y j) ∨ (Y j < z ∧ z < X (j + 1)) := by
    intro z
    have h := bounded_power_gap_real (fun k => (X k : ℝ)) (fun k => (Y k : ℝ))
      (fun k => (pair_recurrences k).1) (fun k => (pair_recurrences k).2)
      (by exact_mod_cast (show X 0 = 15620 by decide))
      (by exact_mod_cast (show X 1 = 48364 by decide))
      (by exact_mod_cast (show X 2 = 149028 by decide))
      (by exact_mod_cast (show Y 0 = 19556 by decide))
      (by exact_mod_cast (show Y 1 = 61552 by decide))
      (by exact_mod_cast (show Y 2 = 188140 by decide)) e side hi
    dsimp only at h
    have hz : (z : ℝ) = (if side then (Y i : ℝ) else (X i : ℝ)) ^ (e.val + 2) := by
      change (((if side then Y i else X i) ^ (e.val + 2) : ℕ) : ℝ) = _
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.cast_pow]
    rw [← hz] at h
    rcases h with ⟨j, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
    · exact ⟨j, Or.inl ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩⟩
    · exact ⟨j, Or.inr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩⟩

  have avoid (k : ℕ) (e : Fin 9) (u : ℕ) (hu : u ∈ (q k).1) :
      u ^ (e.val + 2) ≠ X k ∧ u ^ (e.val + 2) ≠ Y k := by
    rcases early_or_late k u hu with hearly | ⟨i, hi, rfl | rfl⟩
    · exact early_powers_avoid u hearly _ (by omega) (by have := e.isLt; omega) k
    · exact avoids_candidate_gap pair_order (Or.inr (late_gap e false hi)) k
    · exact avoids_candidate_gap pair_order (Or.inr (late_gap e true hi)) k
  intro k e
  refine ⟨fun u hu => (avoid k e u hu).1, ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with hold | hnew
  · exact (avoid k e u hold).2
  · obtain rfl := List.mem_singleton.mp hnew
    exact same_pair_power_avoids k _ (by omega)

end OMA.A126326

namespace OMA.R_oeis_a126326_R1_H2_R1

open OMA.A126326

/-- No newly generated term is an odd power with exponent at least eleven. -/
def H1 : Prop :=
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l, e, h, d) => let x := 2 * e + h - d; (l ++ [x, x + h], x + h, 2 * e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594],
      6594, 3936, 1504)
  ∀ k, let (l, e, h, d) := step^[k] seed; let x := 2 * e + h - d
    (¬∃ u ∈ l, ∃ j : ℕ, 11 ≤ j ∧ Odd j ∧ u ^ j = x) ∧
    (¬∃ u ∈ l ++ [x], ∃ j : ℕ, 11 ≤ j ∧ Odd j ∧ u ^ j = x + h)

/-- No newly generated term is an even power with exponent at least twelve. -/
def H2 : Prop :=
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l, e, h, d) => let x := 2 * e + h - d; (l ++ [x, x + h], x + h, 2 * e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594],
      6594, 3936, 1504)
  ∀ k, let (l, e, h, d) := step^[k] seed; let x := 2 * e + h - d
    (¬∃ u ∈ l, ∃ j : ℕ, 12 ≤ j ∧ Even j ∧ u ^ j = x) ∧
    (¬∃ u ∈ l ++ [x], ∃ j : ℕ, 12 ≤ j ∧ Even j ∧ u ^ j = x + h)

theorem main : H1 → H2 → OMA.R_oeis_a126326_R1.H2 := by
  intro hodd heven k
  have odd := hodd k
  have even := heven k
  exact ⟨no_power_from_bounded_cases (fun e => (exclude_bounded_powers k e).1) odd.1 even.1,
    no_power_from_bounded_cases (fun e => (exclude_bounded_powers k e).2) odd.2 even.2⟩

end OMA.R_oeis_a126326_R1_H2_R1
