import OMAReductions.R_oeis_a126326_R1

/- For the recurrence from https://github.com/lefttosolve2/open-math-agents/pull/125829,
   powers with exponents two through ten of late terms lie strictly between consecutive candidates.
   Valuations eliminate all powers for the first term of each pair. A finite congruence certificate rules out all even powers for the second term. -/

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

/-- Normalizing by the two-adic valuation commutes with taking a power. -/
theorem normalized_power (r : ℝ) (u j : ℕ) :
    ((u ^ j : ℕ) : ℝ) / r ^ (3 * padicValNat 2 (u ^ j)) =
      ((u : ℝ) / r ^ (3 * padicValNat 2 u)) ^ j := by
  let primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.cast_pow, @padicValNat.pow 2 primeTwo, div_pow, ← pow_mul]
  congr 2
  ring

/-- A late candidate's normalized value lies on one side of a fixed gap. -/
theorem normalized_base_band {r z : ℝ} {i v : ℕ}
    (hrlo : 3086130 / 1000000 ≤ r) (hrhi : r ≤ 3086131 / 1000000)
    (hlo : 15650 * r ^ i < z) (hhi : z < 19850 * r ^ i) :
    z / r ^ (3 * v) ≤ 4 / 5 ∨ 9 / 5 ≤ z / r ^ (3 * v) := by
  have hr1 : 1 ≤ r := by linarith
  have hr : 0 < r := by linarith
  by_cases hv : 3 * v ≤ i + 8
  · right
    apply (le_div_iff₀ (pow_pos hr _)).2
    have h : (9 / 5 : ℝ) * r ^ 8 ≤ 15650 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrhi _) (by norm_num)).trans (by norm_num)
    calc
      _ ≤ (9 / 5 : ℝ) * r ^ (i + 8) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hv) (by norm_num)
      _ ≤ 15650 * r ^ i := by
        rw [pow_add, mul_left_comm]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right h (pow_nonneg hr.le i)
      _ ≤ z := hlo.le
  · left
    apply (div_le_iff₀ (pow_pos hr _)).2
    have h : (19850 : ℝ) ≤ (4 / 5 : ℝ) * r ^ 9 :=
      (by norm_num : (19850 : ℝ) ≤ (4 / 5 : ℝ) * (3086130 / 1000000 : ℝ) ^ 9).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrlo _) (by norm_num))
    calc
      z ≤ 19850 * r ^ i := hhi.le
      _ ≤ (4 / 5 : ℝ) * r ^ (i + 9) := by
        rw [pow_add, mul_left_comm]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right h (pow_nonneg hr.le i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (by norm_num)

/-- A candidate with the usual valuation range has bounded normalized value. -/
theorem normalized_output_band {r z : ℝ} {i v : ℕ}
    (hrlo : 3086130 / 1000000 ≤ r) (hrhi : r ≤ 3086131 / 1000000)
    (hlo : 15650 * r ^ i < z) (hhi : z < 19850 * r ^ i)
    (hvlo : i + 4 ≤ 3 * v) (hvhi : 3 * v ≤ i + 9) :
    3 / 5 < z / r ^ (3 * v) ∧ z / r ^ (3 * v) < 230 := by
  have hr1 : 1 ≤ r := by linarith
  have hr : 0 < r := by linarith
  constructor
  · apply (lt_div_iff₀ (pow_pos hr _)).2
    have h : (3 / 5 : ℝ) * r ^ 9 ≤ 15650 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrhi _) (by norm_num)).trans (by norm_num)
    calc
      _ ≤ (3 / 5 : ℝ) * r ^ (i + 9) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hvhi) (by norm_num)
      _ ≤ 15650 * r ^ i := by
        rw [pow_add, mul_left_comm]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right h (pow_nonneg hr.le i)
      _ < z := hlo
  · apply (div_lt_iff₀ (pow_pos hr _)).2
    have h : (19850 : ℝ) ≤ 230 * r ^ 4 :=
      (by norm_num : (19850 : ℝ) ≤ 230 * (3086130 / 1000000 : ℝ) ^ 4).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrlo _) (by norm_num))
    calc
      z < 19850 * r ^ i := hhi
      _ ≤ 230 * r ^ (i + 4) := by
        rw [pow_add, mul_left_comm]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right h (pow_nonneg hr.le i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hvlo) (by norm_num)

theorem normalized_excludes_high_power {r : ℝ} {u x j : ℕ} (hr : 0 < r)
    (hj : 11 ≤ j)
    (hu : (u : ℝ) / r ^ (3 * padicValNat 2 u) ≤ 4 / 5 ∨
      9 / 5 ≤ (u : ℝ) / r ^ (3 * padicValNat 2 u))
    (hx : 3 / 5 < (x : ℝ) / r ^ (3 * padicValNat 2 x) ∧
      (x : ℝ) / r ^ (3 * padicValNat 2 x) < 230) : u ^ j ≠ x := by
  intro he
  rw [← he, normalized_power] at hx
  rcases hu with hs | hl
  · have H : ((u : ℝ) / r ^ (3 * padicValNat 2 u)) ^ j ≤ (4 / 5 : ℝ) ^ j :=
      pow_le_pow_left₀ (by positivity) hs _
    have bounds : (4 / 5 : ℝ) ^ j ≤ (4 / 5 : ℝ) ^ 11 := by
      rw [show j = 11 + (j - 11) by omega, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h := hx.1.trans_le (H.trans bounds)
    norm_num at h
  · have H := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9 / 5) hj).trans
      (pow_le_pow_left₀ (by norm_num) hl j)
    have h := H.trans_lt hx.2
    norm_num at h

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

end OMA.A126326

namespace OMA.A126326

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

end OMA.A126326

namespace OMA.A126326

set_option maxRecDepth 4096 in
theorem early_normalization :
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
    ∀ (r : ℝ), (3086130 : ℝ) / 1000000 ≤ r → r ≤ (3086131 : ℝ) / 1000000 →
      ∀ u ∈ (q 3).1, u ≠ 1 →
        (u : ℝ) / r ^ (3 * padicValNat 2 u) ≤ 4 / 5 ∨
          9 / 5 ≤ (u : ℝ) / r ^ (3 * padicValNat 2 u) := by
  intro PairState PairSeed FirstValue SecondValue PairStep q
  -- Clearing the denominator yields comparisons of natural numbers.
  have endpoint : ∀ u ∈ (q 3).1, let a := 3 * padicValNat 2 u
      u = 1 ∨ u * (5 * 1000000 ^ a) ≤ 4 * 3086130 ^ a ∨
        9 * 3086131 ^ a ≤ u * (5 * 1000000 ^ a) := by
    decide +kernel
  intro r hlo hhi u hu hne
  let a := 3 * padicValNat 2 u
  change (u : ℝ) / r ^ a ≤ 4 / 5 ∨ 9 / 5 ≤ (u : ℝ) / r ^ a
  have hr : 0 < r := by linarith
  have rpow := pow_pos hr a
  have lo : ((3086130 : ℝ) / 1000000) ^ a ≤ r ^ a :=
    pow_le_pow_left₀ (by norm_num) hlo a
  have hi : r ^ a ≤ ((3086131 : ℝ) / 1000000) ^ a :=
    pow_le_pow_left₀ hr.le hhi a
  rcases endpoint u hu with he | small | large
  · exact (hne he).elim
  · left
    have h : (u : ℝ) ≤ (4 / 5 : ℝ) * ((3086130 : ℝ) / 1000000) ^ a := by
      rw [div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
      exact_mod_cast small
    exact (div_le_iff₀ rpow).2 (h.trans (mul_le_mul_of_nonneg_left lo (by norm_num)))
  · right
    have h : (9 / 5 : ℝ) * ((3086131 : ℝ) / 1000000) ^ a ≤ (u : ℝ) := by
      rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
      exact_mod_cast large
    exact (le_div_iff₀ rpow).2 ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans h)

end OMA.A126326


namespace OMA.A126326

set_option maxRecDepth 4096 in
theorem early_pairs_normalization :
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
    ∀ (r : ℝ), (3086130 : ℝ) / 1000000 ≤ r → r ≤ (3086131 : ℝ) / 1000000 →
      ∀ k : ℕ, k < 3 →
        ((3 / 5 : ℝ) < (X k : ℝ) / r ^ (3 * padicValNat 2 (X k)) ∧
          (X k : ℝ) / r ^ (3 * padicValNat 2 (X k)) < 180) ∧
        ((Y k : ℝ) / r ^ (3 * padicValNat 2 (Y k)) < 230) ∧
        (3 * padicValNat 2 (Y k) ≤ k + 9 →
          (3 / 5 : ℝ) < (Y k : ℝ) / r ^ (3 * padicValNat 2 (Y k))) := by
  intro PairState PairSeed FirstValue SecondValue PairStep q X Y
  have endpoint : ∀ k : Fin 3,
      let a := 3 * padicValNat 2 (X k)
      let b := 3 * padicValNat 2 (Y k)
      (3 * 3086131 ^ a < X k * (5 * 1000000 ^ a)) ∧
      (X k * 1000000 ^ a < 180 * 3086130 ^ a) ∧
      (Y k * 1000000 ^ b < 230 * 3086130 ^ b) ∧
      (b ≤ k.val + 9 → 3 * 3086131 ^ b < Y k * (5 * 1000000 ^ b)) := by
    decide +kernel
  intro r hlo hhi k hk
  have hr : 0 < r := by linarith
  have lower (u a : ℕ) (h : 3 * 3086131 ^ a < u * (5 * 1000000 ^ a)) :
      (3 / 5 : ℝ) < (u : ℝ) / r ^ a := by
    have hu : (3 / 5 : ℝ) * ((3086131 : ℝ) / 1000000) ^ a < (u : ℝ) := by
      rw [div_pow, div_mul_div_comm, div_lt_iff₀ (by positivity)]
      exact_mod_cast h
    apply (lt_div_iff₀ (pow_pos hr a)).2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hhi a) (by norm_num)).trans_lt hu
  have upper (u a b : ℕ) (h : u * 1000000 ^ a < b * 3086130 ^ a) :
      (u : ℝ) / r ^ a < (b : ℝ) := by
    have hu : (u : ℝ) < (b : ℝ) * ((3086130 : ℝ) / 1000000) ^ a := by
      rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
      exact_mod_cast h
    apply (div_lt_iff₀ (pow_pos hr a)).2
    exact hu.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlo a)
      (Nat.cast_nonneg b))
  obtain ⟨hlx, hux, huy, hly⟩ := endpoint ⟨k, hk⟩
  exact ⟨⟨lower _ _ hlx, upper _ _ _ hux⟩, upper _ _ _ huy,
    fun hv => lower _ _ (hly hv)⟩

end OMA.A126326

namespace OMA.A126326

/-- Modulo nine the second sequence has period six, with special values at positions three and four. -/
theorem second_residues_mod_nine (y : ℕ → ℕ)
    (hy : ∀ i, (y (i + 3) : ℤ) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (hy0 : y 0 = 19556) (hy1 : y 1 = 61552) (hy2 : y 2 = 188140)
    (n : ℕ) : (n % 6 = 3 → (y n : ZMod 9) = 5) ∧ (n % 6 = 4 → (y n : ZMod 9) = 6) := by
  let advance (p : ZMod 9 × ZMod 9 × ZMod 9) :=
    (p.2.1, p.2.2, 2 * p.2.2 + 4 * p.2.1 - 2 * p.1)
  let seed : ZMod 9 × ZMod 9 × ZMod 9 := (8, 1, 4)
  let t (i : ℕ) := advance^[i] seed
  have step (i : ℕ) : t (i + 1) = advance (t i) := Function.iterate_succ_apply' _ _ _
  have t_rec (i : ℕ) : (t (i + 3)).1 = 2 * (t (i + 2)).1 + 4 * (t (i + 1)).1 - 2 * (t i).1 := by
    rw [step (i + 2), step (i + 1), step i]
  have t_periodic : Function.Periodic t 6 := by
    intro i
    have cycle : advance^[6] seed = seed := by decide +kernel
    dsimp only [t]
    rw [Function.iterate_add_apply, cycle]
  have y_cast_rec (i : ℕ) :
      (y (i + 3) : ZMod 9) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i := by
    have h := congrArg (Int.castRingHom (ZMod 9)) (hy i)
    simpa only [map_add, map_sub, map_mul, Int.coe_castRingHom, Int.cast_natCast, Int.cast_ofNat] using h
  have eq_t (i : ℕ) : (y i : ZMod 9) = (t i).1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i < 3
      · interval_cases i
        · rw [hy0]; decide +kernel
        · rw [hy1]; decide +kernel
        · rw [hy2]; decide +kernel
      · obtain ⟨a, rfl⟩ : ∃ a, i = a + 3 := ⟨i - 3, by omega⟩
        rw [y_cast_rec, t_rec, ih (a+2) (by omega), ih (a+1) (by omega), ih a (by omega)]
  rw [eq_t n, ← t_periodic.map_mod_nat]
  constructor <;> intro h <;> rw [h] <;> decide +kernel

theorem power_ne_five_mod_nine (a : ZMod 9) {j : ℕ} (h : Even j ∨ 3 ∣ j) : a ^ j ≠ 5 := by
  have nonsquare : ∀ b : ZMod 9, b ^ 2 ≠ 5 := by decide +kernel
  have noncube : ∀ b : ZMod 9, b ^ 3 ≠ 5 := by decide +kernel
  rcases h with ⟨e, he⟩ | ⟨e, rfl⟩
  · rw [show j = e * 2 by omega, pow_mul]
    exact nonsquare _
  · rw [Nat.mul_comm, pow_mul]
    exact noncube _

theorem power_ne_six_mod_nine (a : ZMod 9) {j : ℕ} (hj : 2 ≤ j) : a ^ j ≠ 6 := by
  let projection := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  have square_zero : ∀ b : ZMod 9, projection b = 0 → b ^ 2 = 0 := by decide +kernel
  intro he
  have h := congrArg projection he
  rw [map_pow, show projection 6 = 0 by decide +kernel] at h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ha : projection a = 0 := by
    by_contra hn
    exact pow_ne_zero j hn h
  have hzero := square_zero a ha
  rw [show j = 2 + (j - 2) by omega, pow_add, hzero, zero_mul] at he
  exact (by decide : (0 : ZMod 9) ≠ 6) he

end OMA.A126326

namespace OMA.A126326

private theorem recurrence_scaled_triples (y : ℕ → ℤ)
    (hy : ∀ i, y (i + 3) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i) (k : ℕ) :
    let step (z : ℤ × ℤ × ℤ) :=
      (-z.1 + 2 * z.2.1 + z.2.2,
       -2 * z.1 + 3 * z.2.1 + 4 * z.2.2,
       -8 * z.1 + 14 * z.2.1 + 11 * z.2.2)
    let z := step^[k] (y 0, y 1, y 2)
    y (3 * k) = 2 ^ k * z.1 ∧ y (3 * k + 1) = 2 ^ k * z.2.1 ∧
      y (3 * k + 2) = 2 ^ k * z.2.2 := by
  intro step
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have h3 := hy (3 * k)
    have h4 : y (3 * k + 4) = 2 * y (3 * k + 3) + 4 * y (3 * k + 2) - 2 * y (3 * k + 1) :=
      hy (3 * k + 1)
    have h5 : y (3 * k + 5) = 2 * y (3 * k + 4) + 4 * y (3 * k + 3) - 2 * y (3 * k + 2) :=
      hy (3 * k + 2)
    dsimp only
    rw [Function.iterate_succ_apply', show 3 * (k + 1) = 3 * k + 3 by omega, pow_succ]
    change y (3 * k + 3) = _ ∧ y (3 * k + 4) = _ ∧ y (3 * k + 5) = _
    rw [h5, h4, h3, h2, h1, h0]
    simp only [step]
    exact ⟨by ring, by ring, by ring⟩

private theorem isSquare_of_square_mul_int {a b : ℤ} (ha : a ≠ 0)
    (h : IsSquare (a ^ 2 * b)) : IsSquare b := by
  obtain ⟨r, hr⟩ := h
  have hd : a ^ 2 ∣ r ^ 2 := ⟨b, by simpa [pow_two] using hr.symm⟩
  obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd
  refine ⟨u, mul_left_cancel₀ (pow_ne_zero 2 ha) ?_⟩
  rw [hr, hu]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- At an index `12 * t + 1` with even `t`, a square forces `t % 8 = 2`. -/
theorem second_pair_even_square_guard_int (y : ℕ → ℤ)
    (hy : ∀ i, y (i + 3) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (h0 : y 0 = 19556) (h1 : y 1 = 61552) (h2 : y 2 = 188140)
    (t : ℕ) (ht : Even t) (hs : IsSquare (y (12 * t + 1))) : t % 8 = 2 := by
  let step {R : Type} [Ring R] (z : R × R × R) :=
    (-z.1 + 2 * z.2.1 + z.2.2,
     -2 * z.1 + 3 * z.2.1 + 4 * z.2.2,
     -8 * z.1 + 14 * z.2.1 + 11 * z.2.2)
  let ints (k : ℕ) : ℤ × ℤ × ℤ := step^[k] (y 0, y 1, y 2)
  let mods (k : ℕ) : ZMod 128 × ZMod 128 × ZMod 128 := step^[k] (100, 112, 108)
  let reduce (z : ℤ × ℤ × ℤ) : ZMod 128 × ZMod 128 × ZMod 128 := (z.1, z.2.1, z.2.2)
  have commute (z : ℤ × ℤ × ℤ) : reduce (step z) = step (reduce z) := by simp [step, reduce]
  have bridge (k : ℕ) : reduce (ints k) = mods k := by
    induction k with
    | zero =>
      simp only [ints, mods, Function.iterate_zero, id_eq, h0, h1, h2]
      decide +kernel
    | succ k ih =>
      have hleft : ints (k + 1) = step (ints k) := Function.iterate_succ_apply' _ _ _
      have hright : mods (k + 1) = step (mods k) := Function.iterate_succ_apply' _ _ _
      rw [hleft, hright, commute, ih]
  let stride (k : ℕ) := mods (4 * k)
  have periodic : Function.Periodic stride 8 := by
    intro k
    have hcycle : step^[32] (100, 112, 108) =
        ((100, 112, 108) : ZMod 128 × ZMod 128 × ZMod 128) := by decide +kernel
    change step^[4 * (k + 8)] (100, 112, 108) =
      step^[4 * k] ((100, 112, 108) : ZMod 128 × ZMod 128 × ZMod 128)
    rw [show 4 * (k + 8) = 4 * k + 32 by omega, Function.iterate_add_apply, hcycle]
  have table (j : Fin 8) : j.val % 2 = 0 → j.val ≠ 2 →
      ∀ a : ZMod 128, (stride j).2.1 ≠ a * a := by
    fin_cases j <;> decide +kernel
  have hscaled := (recurrence_scaled_triples y hy (4 * t)).2.1
  change y (3 * (4 * t) + 1) = (2 : ℤ) ^ (4 * t) * (ints (4 * t)).2.1 at hscaled
  rw [show 3 * (4 * t) = 12 * t by omega] at hscaled
  have hsquare : IsSquare ((ints (4 * t)).2.1) := by
    apply isSquare_of_square_mul_int (a := (2 : ℤ) ^ (2 * t)) (by positivity)
    rwa [← pow_mul, show 2 * t * 2 = 4 * t by omega, ← hscaled]
  obtain ⟨w, hw⟩ := hsquare
  have hcast : ((ints (4 * t)).2.1 : ZMod 128) = (w : ZMod 128) * w := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod 128)) hw
  have hstride : stride (t % 8) = reduce (ints (4 * t)) :=
    (periodic.map_mod_nat t).trans (bridge (4 * t)).symm
  by_contra ht2
  have htEven : t % 8 % 2 = 0 := by
    obtain ⟨u, hu⟩ := ht
    omega
  have hforbid := table ⟨t % 8, Nat.mod_lt _ (by decide)⟩ htEven ht2 (w : ZMod 128)
  change (stride (t % 8)).2.1 ≠ (w : ZMod 128) * w at hforbid
  rw [hstride] at hforbid
  exact hforbid hcast


/- The second recurrence has no square at index `12 * t + 1` when an even `t`
must be congruent to two modulo eight. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem odd_prime_square_impossible (y : ℕ → ℕ)
    (hy : ∀ i, (y (i + 3) : ℤ) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (hy0 : y 0 = 19556) (hy1 : y 1 = 61552) (hy2 : y 2 = 188140)
    (t q : ℕ) (hguard : Even t → t % 8 = 2) (hq : q ^ 2 = y (12 * t + 1)) :
    False := by
  let advanceResidue (p : ℕ) (s : ZMod p × ZMod p × ZMod p) :
      ZMod p × ZMod p × ZMod p :=
    (s.2.1, s.2.2, 2 * s.2.2 + 4 * s.2.1 - 2 * s.1)
  let residueState (p n : ℕ) : ZMod p × ZMod p × ZMod p :=
    (advanceResidue p)^[n] (19556, 61552, 188140)
  let squareResidues (p : ℕ) : List ℕ :=
    (List.range p).map (fun r => r * r % p)
  let allowedResidues (p period : ℕ) : List ℕ :=
    (List.range period).filter
      (fun r => (squareResidues p).contains (residueState p (12 * r)).2.1.val)
  have residueState_eq (p n : ℕ) :
      residueState p n = ((y n : ZMod p), (y (n + 1) : ZMod p), (y (n + 2) : ZMod p)) := by
    induction n with
    | zero => simp [residueState, hy0, hy1, hy2]
    | succ n ih =>
      have h := congrArg (Int.castRingHom (ZMod p)) (hy n)
      have hcast : (y (n + 3) : ZMod p) =
          2 * (y (n + 2) : ZMod p) + 4 * (y (n + 1) : ZMod p) - 2 * (y n : ZMod p) := by
        simpa only [map_add, map_sub, map_mul, Int.coe_castRingHom, Int.cast_natCast, Int.cast_ofNat]
          using h
      change (advanceResidue p)^[n + 1] (19556, 61552, 188140) = _
      rw [Function.iterate_succ_apply']
      change advanceResidue p (residueState p n) = _
      rw [ih]
      simp only [advanceResidue, Nat.add_assoc, hcast]
  have residueState_periodic {p period : ℕ}
      (cycle : residueState p (12 * period) = residueState p 0) :
      Function.Periodic (fun r => residueState p (12 * r)) period := by
    intro r
    change (advanceResidue p)^[12 * (r + period)] (19556, 61552, 188140) = _
    rw [Nat.mul_add, Function.iterate_add_apply]
    change (advanceResidue p)^[12 * r] (residueState p (12 * period)) = _
    rw [cycle]
    rfl
  have hs (p : ℕ) : (q : ZMod p) ^ 2 = (y (12 * t + 1) : ZMod p) := by
    simpa only [Nat.cast_pow] using congrArg (fun z : ℕ => (z : ZMod p)) hq
  have residue_mem_of_square (p period : ℕ) [NeZero p] (hperiod : 0 < period)
      (cycle : residueState p (12 * period) = residueState p 0) :
      t % period ∈ allowedResidues p period := by
    have hstate := (residueState_periodic cycle).map_mod_nat t
    have hval : (residueState p (12 * (t % period))).2.1.val =
        (y (12 * t + 1) : ZMod p).val := by
      rw [hstate, residueState_eq]
    simp only [allowedResidues, List.mem_filter, List.mem_range, List.contains_iff_mem]
    refine ⟨Nat.mod_lt _ hperiod, ?_⟩
    rw [hval, ← hs p, pow_two, ZMod.val_mul]
    exact List.mem_map.mpr ⟨(q : ZMod p).val, List.mem_range.mpr (ZMod.val_lt _), rfl⟩
  have allowed7 : allowedResidues 7 57 =
      [0, 3, 8, 13, 15, 16, 17, 19, 22, 27, 32, 34, 35, 36, 38, 41, 46, 51, 53, 54, 55] := by
    decide +kernel
  have allowed11 : allowedResidues 11 95 =
      [3, 4, 6, 11, 22, 23, 25, 30, 41, 42, 44, 49, 60, 61, 63, 68, 79, 80, 82, 87] := by
    decide +kernel
  have allowed41 : allowedResidues 41 10 =
      [2, 5, 6] := by
    decide +kernel
  have allowed571 : allowedResidues 571 95 =
      [3, 7, 9, 10, 11, 12, 13, 16, 17, 21, 24, 26, 29, 30, 35, 38, 39, 41, 43, 44, 46, 48, 52,
      53, 55, 57, 63, 64, 65, 66, 67, 68, 69, 70, 71, 75, 77, 79, 80, 81, 83, 86, 87, 88, 93, 94] := by
    decide +kernel
  have combined570 : ∀ u : Fin 570,
      u.val % 57 ∈ allowedResidues 7 57 ∧
      u.val % 95 ∈ allowedResidues 11 95 ∧
      u.val % 10 ∈ allowedResidues 41 10 ∧
      u.val % 95 ∈ allowedResidues 571 95 ↔
      u.val ∈ [136, 326, 516] := by
    rw [allowed7, allowed11, allowed41, allowed571]
    decide +kernel
  have h570 : t % 570 ∈ [136, 326, 516] := by
    apply (combined570 ⟨t % 570, Nat.mod_lt _ (by decide)⟩).mp
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 57 ∣ 570)] using
        residue_mem_of_square 7 57 (by decide) (by decide +kernel)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 95 ∣ 570)] using
        residue_mem_of_square 11 95 (by decide) (by decide +kernel)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 570)] using
        residue_mem_of_square 41 10 (by decide) (by decide +kernel)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 95 ∣ 570)] using
        residue_mem_of_square 571 95 (by decide) (by decide +kernel)
  have ht : Even t := by
    rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 570)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h570
    rcases h570 with h | h | h <;> rw [h]
  have h760 : t % 760 = 706 := by
    have table : ∀ u : Fin 2280, u.val % 570 ∈ [136, 326, 516] → u.val % 8 = 2 →
        u.val % 760 = 706 := by decide +kernel
    have h := table ⟨t % 2280, Nat.mod_lt _ (by decide)⟩
    simp only [Nat.mod_mod_of_dvd _ (by decide : 570 ∣ 2280),
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2280),
      Nat.mod_mod_of_dvd _ (by decide : 760 ∣ 2280)] at h
    exact h h570 (hguard ht)
  have cycle3041 : residueState 3041 (12 * 760) = residueState 3041 0 := by
    decide +kernel
  have hstate := (residueState_periodic cycle3041).map_mod_nat t
  rw [h760, residueState_eq 3041 (12 * t)] at hstate
  have hval : (y (12 * t + 1) : ZMod 3041) = 1940 := by
    have h := congrArg (fun s : ZMod 3041 × ZMod 3041 × ZMod 3041 => s.2.1) hstate
    change (residueState 3041 (12 * 706)).2.1 = (y (12 * t + 1) : ZMod 3041) at h
    exact h.symm.trans (by decide +kernel)
  have hnonsquare : ∀ r : ZMod 3041, r ^ 2 ≠ 1940 := by decide +kernel
  exact hnonsquare _ ((hs 3041).trans hval)

/-- In the first exceptional class, the modulo 41 and modulo 61 fifth-power tests conflict. -/
theorem second_pair_not_fifth_power (y : ℕ → ℕ)
    (hy : ∀ i, (y (i + 3) : ℤ) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (hy0 : y 0 = 19556) (hy1 : y 1 = 61552) (hy2 : y 2 = 188140)
    (n : ℕ) (hn : n % 12 = 1) (u : ℕ) (hu : u ^ 5 = y n) : False := by
  let step (p : ℕ) (s : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
    (s.2.1, s.2.2, 2 * s.2.2 + 4 * s.2.1 - 2 * s.1)
  let state (p i : ℕ) : ZMod p × ZMod p × ZMod p := (step p)^[i] (19556, 61552, 188140)
  have state_eq (p i : ℕ) : state p i = ((y i : ZMod p), (y (i + 1) : ZMod p), (y (i + 2) : ZMod p)) := by
    induction i with
    | zero => simp [state, hy0, hy1, hy2]
    | succ i ih =>
      have h := congrArg (Int.castRingHom (ZMod p)) (hy i)
      have hcast : (y (i + 3) : ZMod p) =
          2 * (y (i + 2) : ZMod p) + 4 * (y (i + 1) : ZMod p) - 2 * (y i : ZMod p) := by
        simpa only [map_add, map_sub, map_mul, Int.coe_castRingHom, Int.cast_natCast, Int.cast_ofNat]
          using h
      change (step p)^[i + 1] (19556, 61552, 188140) = _
      rw [Function.iterate_succ_apply']
      change step p (state p i) = _
      rw [ih]
      simp only [step, Nat.add_assoc, hcast]
  have root (p : ℕ) (cycle : state p 120 = state p 0) :
      (u : ZMod p) ^ 5 = (state p (n % 120)).1 := by
    have periodic : Function.Periodic (state p) 120 := by
      intro i
      change (step p)^[i + 120] (19556, 61552, 188140) = _
      rw [Function.iterate_add_apply]
      change (step p)^[i] (state p 120) = _
      rw [cycle]
      rfl
    rw [periodic.map_mod_nat, state_eq, ← Nat.cast_pow, hu]
  have table : ∀ i : Fin 120, i.val % 12 = 1 →
      (∃ v : ZMod 41, v ^ 5 = (state 41 i.val).1) →
      (∃ v : ZMod 61, v ^ 5 = (state 61 i.val).1) → False := by decide +kernel
  exact table ⟨n % 120, Nat.mod_lt _ (by decide)⟩ (by change n % 120 % 12 = 1; omega)
    ⟨u, root 41 (by decide +kernel)⟩ ⟨u, root 61 (by decide +kernel)⟩

private theorem no_second_square (y : ℕ → ℕ)
    (hy : ∀ i, (y (i + 3) : ℤ) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (hy0 : y 0 = 19556) (hy1 : y 1 = 61552) (hy2 : y 2 = 188140) (n : ℕ)
    (hn : n % 12 = 1) (u : ℕ) (hu : u ^ 2 = y n) : False := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t + 1 := ⟨n / 12, by omega⟩
  apply odd_prime_square_impossible y hy hy0 hy1 hy2 t u _ hu
  intro ht
  have hs : IsSquare ((y (12 * t + 1) : ℕ) : ℤ) := by
    refine ⟨(u : ℤ), ?_⟩
    exact_mod_cast (show y (12 * t + 1) = u * u by rw [← hu, pow_two])
  exact second_pair_even_square_guard_int (fun i => (y i : ℤ)) hy
    (by exact_mod_cast hy0) (by exact_mod_cast hy1) (by exact_mod_cast hy2) t ht hs
private theorem padicValInt_two_pow_mul {z : ℤ} (hz : z ≠ 0) (k : ℕ) :
    padicValInt 2 ((2 : ℤ) ^ k * z) = k + padicValInt 2 z := by
  let primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [@padicValInt.mul 2 primeTwo _ _ (pow_ne_zero _ (by decide)) hz]
  have h : padicValInt 2 ((2 : ℤ) ^ k) = k := by
    have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
    simpa only [Int.natCast_pow, h2, padicValInt.of_nat] using
      (show padicValInt 2 ((2 ^ k : ℕ) : ℤ) = k by
        rw [padicValInt.of_nat, @padicValNat.prime_pow 2 primeTwo])
  rw [h]

private theorem high_valuation_iff_residue_zero {z w : ℤ} {k r : ℕ}
    (h : z = (2 : ℤ) ^ k * w) (hz : z ≠ 0) (hr : r < 3) :
    3 * k + r + 9 < 3 * padicValInt 2 z ↔ (w : ZMod 16) = 0 := by
  have hw : w ≠ 0 := by
    intro hzero
    apply hz
    rw [h, hzero, mul_zero]
  rw [h, padicValInt_two_pow_mul hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((16 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) ^ 4 := by decide
  rw [hcast, padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) 4 w, or_iff_right hw]
  omega

/-- In the second recurrence, a normalized triple entry is divisible by sixteen in exactly
three positions of the twelve-index cycle. -/
theorem second_pair_high_valuation_int (y : ℕ → ℤ)
    (hy : ∀ i, y (i + 3) = 2 * y (i + 2) + 4 * y (i + 1) - 2 * y i)
    (h0 : y 0 = 19556) (h1 : y 1 = 61552) (h2 : y 2 = 188140)
    (hnz : ∀ i, y i ≠ 0) (n : ℕ) :
    n + 9 < 3 * padicValInt 2 (y n) ↔ n % 12 = 1 ∨ n % 12 = 9 ∨ n % 12 = 10 := by
  let step {R : Type} [Ring R] (z : R × R × R) :=
    (-z.1 + 2 * z.2.1 + z.2.2,
     -2 * z.1 + 3 * z.2.1 + 4 * z.2.2,
     -8 * z.1 + 14 * z.2.1 + 11 * z.2.2)
  let ints (k : ℕ) : ℤ × ℤ × ℤ := step^[k] (y 0, y 1, y 2)
  let mods (k : ℕ) : ZMod 16 × ZMod 16 × ZMod 16 := step^[k] (4, 0, 12)
  let reduce (t : ℤ × ℤ × ℤ) : ZMod 16 × ZMod 16 × ZMod 16 := (t.1, t.2.1, t.2.2)
  have commute (z : ℤ × ℤ × ℤ) : reduce (step z) = step (reduce z) := by simp [step, reduce]
  have bridge (k : ℕ) : reduce (ints k) = mods k := by
    induction k with
    | zero =>
      simp only [ints, mods, Function.iterate_zero, id_eq, h0, h1, h2]
      decide +kernel
    | succ k ih =>
      have hleft : ints (k + 1) = step (ints k) := Function.iterate_succ_apply' _ _ _
      have hright : mods (k + 1) = step (mods k) := Function.iterate_succ_apply' _ _ _
      rw [hleft, hright, commute, ih]
  have periodic : Function.Periodic mods 4 := by
    intro k
    have hcycle : step^[4] (4, 0, 12) = ((4, 0, 12) : ZMod 16 × ZMod 16 × ZMod 16) := by
      decide +kernel
    unfold mods
    rw [Function.iterate_add_apply, hcycle]
  have table (j : Fin 4) :
      ((mods j).1 = 0 ↔ j.val = 3) ∧
      ((mods j).2.1 = 0 ↔ j.val = 0 ∨ j.val = 3) ∧ (mods j).2.2 ≠ 0 := by
    fin_cases j <;> decide +kernel
  let k := n / 3
  have hres := table ⟨k % 4, Nat.mod_lt _ (by decide)⟩
  have heq : mods (k % 4) = reduce (ints k) :=
    (periodic.map_mod_nat k).trans (bridge k).symm
  dsimp only at hres
  rw [heq] at hres
  change (((ints k).1 : ZMod 16) = 0 ↔ k % 4 = 3) ∧
    (((ints k).2.1 : ZMod 16) = 0 ↔ k % 4 = 0 ∨ k % 4 = 3) ∧
    ((ints k).2.2 : ZMod 16) ≠ 0 at hres
  have hscaled := recurrence_scaled_triples y hy k
  change y (3 * k) = 2 ^ k * (ints k).1 ∧ y (3 * k + 1) = 2 ^ k * (ints k).2.1 ∧
    y (3 * k + 2) = 2 ^ k * (ints k).2.2 at hscaled
  have hn : n % 3 + 3 * k = n := Nat.mod_add_div n 3
  have hr : n % 3 < 3 := Nat.mod_lt _ (by decide)
  have hm : n % 12 = 3 * (k % 4) + n % 3 := by dsimp [k]; omega
  interval_cases hj : n % 3
  · have hindex : 3 * k = n := by omega
    have hval : n + 9 < 3 * padicValInt 2 (y n) ↔ ((ints k).1 : ZMod 16) = 0 := by
      simpa only [add_zero, hindex] using
        high_valuation_iff_residue_zero (r := 0) hscaled.1 (hnz _) (by decide)
    exact hval.trans (hres.1.trans (by omega))
  · have hindex : 3 * k + 1 = n := by omega
    have hval : n + 9 < 3 * padicValInt 2 (y n) ↔ ((ints k).2.1 : ZMod 16) = 0 := by
      simpa only [hindex] using
        high_valuation_iff_residue_zero (r := 1) hscaled.2.1 (hnz _) (by decide)
    exact hval.trans (hres.2.1.trans (by omega))
  · have hindex : 3 * k + 2 = n := by omega
    have hval : n + 9 < 3 * padicValInt 2 (y n) ↔ ((ints k).2.2 : ZMod 16) = 0 := by
      simpa only [hindex] using
        high_valuation_iff_residue_zero (r := 2) hscaled.2.2 (hnz _) (by decide)
    constructor
    · exact fun h => (hres.2.2 (hval.mp h)).elim
    · omega

end OMA.A126326

namespace OMA.A126326

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem exclude_candidate_powers :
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
    ∀ k : ℕ,
      (∀ e : Fin 9, (∀ u ∈ (q k).1, u ^ (e.val + 2) ≠ X k) ∧
        (∀ u ∈ (q k).1 ++ [X k], u ^ (e.val + 2) ≠ Y k)) ∧
      (∀ u j, u ∈ (q k).1 → 11 ≤ j →
        u ^ j ≠ X k ∧ (3 * padicValNat 2 (Y k) ≤ k + 9 → u ^ j ≠ Y k)) ∧
      (∀ j, 2 ≤ j → X k ^ j ≠ Y k) ∧
      (k + 9 < 3 * padicValNat 2 (Y k) → k % 12 = 1 ∨ k % 12 = 9 ∨ k % 12 = 10) ∧
      (k % 12 = 9 → (Y k : ZMod 9) = 5) ∧ (k % 12 = 10 → (Y k : ZMod 9) = 6) ∧
      (k % 12 = 1 → (∀ u, u ^ 2 ≠ Y k) ∧ ∀ u, u ^ 5 ≠ Y k) := by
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
  have x0 : X 0 = 15620 := by decide
  have x1 : X 1 = 48364 := by decide
  have x2 : X 2 = 149028 := by decide
  have y0 : Y 0 = 19556 := by decide
  have y1 : Y 1 = 61552 := by decide
  have y2 : Y 2 = 188140 := by decide
  have xInt (n : ℕ) : (X (n + 3) : ℤ) = 2 * X (n + 2) + 4 * X (n + 1) - 2 * X n := by
    exact_mod_cast (pair_recurrences n).1
  have yInt (n : ℕ) : (Y (n + 3) : ℤ) = 2 * Y (n + 2) + 4 * Y (n + 1) - 2 * Y n := by
    exact_mod_cast (pair_recurrences n).2
  have xmono : Monotone X := monotone_nat_of_le_succ fun i =>
    ((pair_order i).1.trans (pair_order i).2).le
  have xlarge (n : ℕ) : 1 < X n :=
    (by decide : 1 < X 0).trans_le (xmono (Nat.zero_le n))
  have ylarge (n : ℕ) : 1 < Y n := (xlarge n).trans (pair_order n).1
  have vx (n : ℕ) : padicValNat 2 (X n) = n / 3 + (if n % 6 = 3 then 3 else 2) :=
    first_pair_value_valuation X xInt x0 x1 x2 n
  have vy (n : ℕ) : n / 3 + 2 ≤ padicValNat 2 (Y n) :=
    recurrence_valuation_lower Y yInt (by rw [y0]; decide) (by rw [y1]; decide)
      (by rw [y2]; decide) (fun n => (lt_trans Nat.zero_lt_one (ylarge n)).ne') n
  obtain ⟨r, hrlo, hrhi, hroot⟩ := exists_spectral_root
  have hr : 0 < r := by linarith
  let θ (u : ℕ) : ℝ := (u : ℝ) / r ^ (3 * padicValNat 2 u)
  have xBand {n : ℕ} (hn : 3 ≤ n) :
      15650 * r ^ n < (X n : ℝ) ∧ (X n : ℝ) < 19850 * r ^ n := by
    have h := cubic_x_bounds (fun k => (X k : ℝ)) hrlo hrhi hroot
      (fun k => (pair_recurrences k).1) (by exact_mod_cast x0) (by exact_mod_cast x1)
      (by exact_mod_cast x2) hn
    exact ⟨h.1, h.2.trans (mul_lt_mul_of_pos_right (by norm_num) (pow_pos hr n))⟩
  have yBand {n : ℕ} (hn : 3 ≤ n) :
      15650 * r ^ n < (Y n : ℝ) ∧ (Y n : ℝ) < 19850 * r ^ n := by
    have h := cubic_y_bounds (fun k => (Y k : ℝ)) hrlo hrhi hroot
      (fun k => (pair_recurrences k).2) (by exact_mod_cast y0) (by exact_mod_cast y1)
      (by exact_mod_cast y2) hn
    exact ⟨(mul_lt_mul_of_pos_right (by norm_num) (pow_pos hr n)).trans h.1, h.2⟩
  have first_band (n : ℕ) : 3 / 5 < θ (X n) ∧ θ (X n) < 230 := by
    dsimp only [θ]
    by_cases small : n < 3
    · have h := (early_pairs_normalization r hrlo hrhi n small).1
      exact ⟨h.1, h.2.trans (by norm_num)⟩
    · have h := xBand (by omega : 3 ≤ n)
      have hv := vx n
      have hvlo : n + 4 ≤ 3 * padicValNat 2 (X n) := by split at hv <;> omega
      have hvhi : 3 * padicValNat 2 (X n) ≤ n + 9 := by split at hv <;> omega
      exact normalized_output_band hrlo hrhi h.1 h.2 hvlo hvhi
  have second_band (n : ℕ) (normal : 3 * padicValNat 2 (Y n) ≤ n + 9) :
      3 / 5 < θ (Y n) ∧ θ (Y n) < 230 := by
    dsimp only [θ]
    by_cases small : n < 3
    · have h := (early_pairs_normalization r hrlo hrhi n small).2
      exact ⟨h.2 normal, h.1⟩
    · have h := yBand (by omega : 3 ≤ n)
      have hw := vy n
      exact normalized_output_band hrlo hrhi h.1 h.2 (by omega) normal
  have bases (k u : ℕ) (hu : u ∈ (q k).1) (hu1 : u ≠ 1) :
      θ u ≤ 4 / 5 ∨ 9 / 5 ≤ θ u := by
    rcases early_or_late k u hu with hearly | ⟨i, hi, rfl | rfl⟩
    · exact early_normalization r hrlo hrhi u hearly hu1
    · exact normalized_base_band hrlo hrhi (v := padicValNat 2 (X i)) (xBand hi).1 (xBand hi).2
    · exact normalized_base_band hrlo hrhi (v := padicValNat 2 (Y i)) (yBand hi).1 (yBand hi).2
  have excludes_high (k u j : ℕ) (hu : u ∈ (q k).1) (hj : 11 ≤ j) :
      u ^ j ≠ X k ∧ (3 * padicValNat 2 (Y k) ≤ k + 9 → u ^ j ≠ Y k) := by
    rcases eq_or_ne u 1 with rfl | hne
    · simpa only [one_pow] using
        (show 1 ≠ X k ∧ (3 * padicValNat 2 (Y k) ≤ k + 9 → 1 ≠ Y k) from
          ⟨(xlarge k).ne, fun _ => (ylarge k).ne⟩)
    · exact ⟨normalized_excludes_high_power hr hj (bases k u hu hne) (first_band k),
        fun h => normalized_excludes_high_power hr hj (bases k u hu hne) (second_band k h)⟩
  intro k
  have highY : k + 9 < 3 * padicValNat 2 (Y k) ↔ k % 12 = 1 ∨ k % 12 = 9 ∨ k % 12 = 10 := by
    have h := second_pair_high_valuation_int (fun j => (Y j : ℤ)) yInt
      (by exact_mod_cast y0) (by exact_mod_cast y1) (by exact_mod_cast y2)
      (fun j => by exact_mod_cast (lt_trans Nat.zero_lt_one (ylarge j)).ne') k
    simpa only [padicValInt.of_nat] using h
  have modNine := second_residues_mod_nine Y yInt y0 y1 y2 k
  refine ⟨?_, fun u j hu hj => excludes_high k u j hu hj, same_pair_power_avoids k,
    highY.mp, fun hk => modNine.1 (by omega), fun hk => modNine.2 (by omega),
    fun hk => ⟨no_second_square Y yInt y0 y1 y2 k hk, second_pair_not_fifth_power Y yInt y0 y1 y2 k hk⟩⟩
  intro e
  refine ⟨fun u hu => (avoid k e u hu).1, ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with hold | hnew
  · exact (avoid k e u hold).2
  · obtain rfl := List.mem_singleton.mp hnew
    exact same_pair_power_avoids k _ (by omega)

end OMA.A126326

namespace OMA.A126326

theorem finish_power_exclusion {k x y : ℕ} {l : List ℕ}
    (bounded : ∀ e : Fin 9, (∀ u ∈ l, u ^ (e.val + 2) ≠ x) ∧
      (∀ u ∈ l ++ [x], u ^ (e.val + 2) ≠ y))
    (high : ∀ u j, u ∈ l → 11 ≤ j →
      u ^ j ≠ x ∧ (3 * padicValNat 2 y ≤ k + 9 → u ^ j ≠ y))
    (same : ∀ j, 2 ≤ j → x ^ j ≠ y)
    (exceptional : k + 9 < 3 * padicValNat 2 y → k % 12 = 1 ∨ k % 12 = 9 ∨ k % 12 = 10)
    (residue_nine : k % 12 = 9 → (y : ZMod 9) = 5)
    (residue_ten : k % 12 = 10 → (y : ZMod 9) = 6)
    (square : k % 12 = 1 → ∀ u, u ^ 2 ≠ y)
    (odd : ¬∃ u ∈ l, ∃ j : ℕ, 11 ≤ j ∧ Odd j ∧
      (k % 12 = 1 ∨ (k % 12 = 9 ∧ ¬3 ∣ j)) ∧ u ^ j = y) :
    (¬∃ u ∈ l, ∃ j : ℕ, 2 ≤ j ∧ u ^ j = x) ∧
    (¬∃ u ∈ l ++ [x], ∃ j : ℕ, 2 ≤ j ∧ u ^ j = y) := by
  have equals_mod_nine {u j : ℕ} (he : u ^ j = y) : (u : ZMod 9) ^ j = (y : ZMod 9) := by
    simpa only [Nat.cast_pow] using congrArg (fun z : ℕ => (z : ZMod 9)) he
  have none_nine {u j : ℕ} (hk : k % 12 = 9) (he : Even j ∨ 3 ∣ j) : u ^ j ≠ y :=
    fun h => power_ne_five_mod_nine _ he ((equals_mod_nine h).trans (residue_nine hk))
  have none_ten {u j : ℕ} (hk : k % 12 = 10) (he : 2 ≤ j) : u ^ j ≠ y :=
    fun h => power_ne_six_mod_nine _ he ((equals_mod_nine h).trans (residue_ten hk))
  refine ⟨no_power_from_bounded_cases (fun e => (bounded e).1) ?_ ?_,
    no_power_from_bounded_cases (fun e => (bounded e).2) ?_ ?_⟩
  · rintro ⟨u, hu, j, hj, _, he⟩
    exact (high u j hu hj).1 he
  · rintro ⟨u, hu, j, hj, _, he⟩
    exact (high u j hu (by omega)).1 he
  · rintro ⟨u, hu, j, hj, hodd, he⟩
    rcases List.mem_append.mp hu with hold | hnew
    · by_cases normal : 3 * padicValNat 2 y ≤ k + 9
      · exact (high u j hold hj).2 normal he
      · rcases exceptional (by omega) with hk | hk | hk
        · exact odd ⟨u, hold, j, hj, hodd, Or.inl hk, he⟩
        · by_cases h3 : 3 ∣ j
          · exact none_nine hk (Or.inr h3) he
          · exact odd ⟨u, hold, j, hj, hodd, Or.inr ⟨hk, h3⟩, he⟩
        · exact none_ten hk (by omega) he
    · obtain rfl := List.mem_singleton.mp hnew
      exact same j (by omega) he
  · rintro ⟨u, hu, j, hj, heven, he⟩
    rcases List.mem_append.mp hu with hold | hnew
    · by_cases normal : 3 * padicValNat 2 y ≤ k + 9
      · exact (high u j hold (by omega)).2 normal he
      · rcases exceptional (by omega) with hk | hk | hk
        · obtain ⟨v, hv⟩ := heven
          have hsq : (u ^ v) ^ 2 = y := by simpa [← pow_mul, Nat.mul_two, ← hv] using he
          exact square hk _ hsq
        · exact none_nine hk (Or.inl heven) he
        · exact none_ten hk (by omega) he
    · obtain rfl := List.mem_singleton.mp hnew
      exact same j (by omega) he

end OMA.A126326

namespace OMA.R_oeis_a126326_R1_H2_R1

open OMA.A126326

/-- At indices congruent to one, the remaining odd powers have exponent prime to five. -/
def H1 : Prop :=
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l, e, h, d) => let x := 2 * e + h - d; (l ++ [x, x + h], x + h, 2 * e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594],
      6594, 3936, 1504)
  ∀ k, let (l, e, h, d) := step^[k] seed; let x := 2 * e + h - d
    k % 12 = 1 → ¬∃ u ∈ l, ∃ j : ℕ, 11 ≤ j ∧ Odd j ∧ ¬5 ∣ j ∧ u ^ j = x + h

/-- The remaining odd powers at indices congruent to nine have exponent prime to three. -/
def H2 : Prop :=
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l, e, h, d) => let x := 2 * e + h - d; (l ++ [x, x + h], x + h, 2 * e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594],
      6594, 3936, 1504)
  ∀ k, let (l, e, h, d) := step^[k] seed; let x := 2 * e + h - d
    k % 12 = 9 → ¬∃ u ∈ l, ∃ j : ℕ, 11 ≤ j ∧ Odd j ∧ ¬3 ∣ j ∧ u ^ j = x + h

theorem main : H1 → H2 → OMA.R_oeis_a126326_R1.H2 := by
  intro hodd hother k
  have less := hodd k
  have more := hother k
  obtain ⟨bounded, high, same, exceptional, r9, r10, powers⟩ := exclude_candidate_powers k
  apply finish_power_exclusion (k := k) bounded high same exceptional r9 r10 (fun hk => (powers hk).1)
  rintro ⟨u, hu, j, hj, hoddj, hk, hpow⟩
  rcases hk with h | ⟨h, h3⟩
  · by_cases h5 : 5 ∣ j
    · obtain ⟨v, hv⟩ := h5
      apply (powers h).2 (u ^ v)
      rwa [← pow_mul, Nat.mul_comm v 5, ← hv]
    · exact less h ⟨u, hu, j, hj, hoddj, h5, hpow⟩
  · exact more h ⟨u, hu, j, hj, hoddj, h3, hpow⟩

end OMA.R_oeis_a126326_R1_H2_R1
