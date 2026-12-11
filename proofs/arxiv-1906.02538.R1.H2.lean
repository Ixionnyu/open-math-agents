import OMAReductions.R_arxiv_1906_02538_R1

/-!
Square lifts of Hejda and Kala's listed ternary forms.
For each row, test one to four progression terms. A representation by the
scaled form gives one by the original form with coordinates divisible by
r, s and t. Intersect these constraints by taking coordinatewise gcds.
The certificate only enumerates representations of the original forms.
-/

open OMA.S_arxiv_1906_02538 OMA.R_arxiv_1906_02538_R1
open private listed permutations from OMAReductions.R_arxiv_1906_02538_R1

/-- Enumerate nonnegative solutions, recovering the first coordinate by square root. -/
private def reps (a b c N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range ((N / c).sqrt + 1)).flatMap fun w =>
    (List.range ((N / b).sqrt + 1)).filterMap fun v =>
      let u := ((N - (b * v^2 + c * w^2)) / a).sqrt
      if a * u^2 + b * v^2 + c * w^2 = N then some (u, v, w) else none

/-- Zero imposes no divisibility constraint, so start at (0,0,0). -/
private def common (p l a b c : ℕ) (xs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  xs.foldr (fun x prev =>
    (reps a b c (p * x + l)).flatMap fun u =>
      prev.map fun v =>
        (u.1.gcd v.1, u.2.1.gcd v.2.1, u.2.2.gcd v.2.2)) [(0, 0, 0)]

private def positiveDivisors (m : ℕ) : List ℕ :=
  (List.range (m+1)).filter fun i => decide (0 < i ∧ i ∣ m)

private def inTable (p l a b c : ℕ) : Bool :=
  table.any fun (q, k, d, e, f) =>
    decide (p = q ∧ l = k ∧ (a, b, c) ∈ permutations d e f)

private def test (p l a b c : ℕ) (xs : List ℕ) : Bool :=
  decide (0 < a ∧ 0 < b ∧ 0 < c) &&
  (common p l a b c xs).all fun (i, j, k) =>
    decide (0 < i ∧ 0 < j ∧ 0 < k) &&
    (positiveDivisors i).all fun r =>
      (positiveDivisors j).all fun s =>
        (positiveDivisors k).all fun t =>
          inTable p l (a * r^2) (b * s^2) (c * t^2)

/-- Progression indices in the order of the 22 rows of the conjecture. -/
private def indices : List (List ℕ) :=
  [[1,2], [0,2], [1,2],
   [2,3], [2,4,11], [0,3], [2,3], [2,4], [0,3], [0,3], [5,12],
   [2,4,9], [1,2], [1,2,12], [0,2], [2,3,8], [0,3,4,10],
   [0,2,3], [1,2], [0,3,5], [1], [1,2,12]]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem certificate :
    (table.zip indices).all (fun ((p, l, a, b, c), xs) => test p l a b c xs) = true := by
  decide +kernel

private theorem mem_reps {a b c N u v w : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * u^2 + b * v^2 + c * w^2 = N) :
    (u, v, w) ∈ reps a b c N := by
  have bound {d x : ℕ} (hd : 0 < d) (hx : d * x^2 ≤ N) :
      x ∈ List.range ((N / d).sqrt + 1) := by
    apply List.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm]))
  refine List.mem_flatMap.mpr ⟨w, bound hc (by omega), ?_⟩
  refine List.mem_filterMap.mpr ⟨v, bound hb (by omega), ?_⟩
  have hu : ((N - (b * v^2 + c * w^2)) / a).sqrt = u := by
    rw [show N - (b * v^2 + c * w^2) = a * u^2 by omega,
        Nat.mul_div_cancel_left _ ha, Nat.sqrt_eq']
  simp [hu, h]

private theorem common_dvd {p l a b c r s t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsUniversal p l (a * r^2) (b * s^2) (c * t^2)) (xs : List ℕ) :
    ∃ q ∈ common p l a b c xs, r ∣ q.1 ∧ s ∣ q.2.1 ∧ t ∣ q.2.2 := by
  induction xs with
  | nil => exact ⟨(0,0,0), by simp [common], dvd_zero _, dvd_zero _, dvd_zero _⟩
  | cons x xs ih =>
    obtain ⟨q, hq, hr, hs, ht⟩ := ih
    obtain ⟨u, v, w, hsum⟩ := h x
    have hm : (r * u.natAbs, s * v.natAbs, t * w.natAbs) ∈ reps a b c (p * x + l) := by
      apply mem_reps ha hb hc
      apply Int.natCast_inj.mp
      push_cast at hsum ⊢
      simpa only [mul_pow, Int.natCast_natAbs, sq_abs, mul_assoc] using hsum
    refine ⟨((r * u.natAbs).gcd q.1, (s * v.natAbs).gcd q.2.1, (t * w.natAbs).gcd q.2.2),
      ?_, Nat.dvd_gcd (dvd_mul_right _ _) hr, Nat.dvd_gcd (dvd_mul_right _ _) hs,
      Nat.dvd_gcd (dvd_mul_right _ _) ht⟩
    exact List.mem_flatMap.mpr ⟨_, hm, List.mem_map.mpr ⟨q, hq, rfl⟩⟩

private theorem mem_positiveDivisors {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (h : d ∣ m) :
    d ∈ positiveDivisors m :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm h)),
    decide_eq_true ⟨hd, h⟩⟩

private theorem listed_of_true {p l a b c : ℕ} (h : inTable p l a b c = true) :
    listed p l a b c := by
  obtain ⟨⟨q, k, d, e, f⟩, hmem, hcheck⟩ := List.any_eq_true.mp h
  obtain ⟨rfl, rfl, hperm⟩ := of_decide_eq_true hcheck
  exact ⟨d, e, f, hmem, hperm⟩

theorem OMA.solution : OMA.R_arxiv_1906_02538_R1.H2 := by
  intro p l a b c r s t hrow hr hs ht h
  have hz : (p, l, a, b, c) ∈ (table.zip indices).map Prod.fst := by
    rw [List.map_fst_zip (by decide : table.length ≤ indices.length)]
    exact hrow
  obtain ⟨⟨row, xs⟩, hmem, heq⟩ := List.mem_map.mp hz
  change row = (p,l,a,b,c) at heq
  subst row
  have htst : test p l a b c xs = true := List.all_eq_true.mp certificate _ hmem
  unfold test at htst
  obtain ⟨hpos, hall⟩ := Bool.and_eq_true_iff.mp htst
  obtain ⟨ha, hb, hc⟩ := of_decide_eq_true hpos
  obtain ⟨⟨i, j, k⟩, hijk, hi, hj, hk⟩ := common_dvd ha hb hc h xs
  obtain ⟨hpos', hds⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall _ hijk)
  obtain ⟨hi', hj', hk'⟩ := of_decide_eq_true hpos'
  have hrs := List.all_eq_true.mp hds r (mem_positiveDivisors hi' hr hi)
  have hst := List.all_eq_true.mp hrs s (mem_positiveDivisors hj' hs hj)
  exact listed_of_true (List.all_eq_true.mp hst t (mem_positiveDivisors hk' ht hk))
