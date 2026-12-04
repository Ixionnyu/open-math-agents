import Mathlib

/-!
# OEIS A397826: greedy coprime-neighbor numbers on a hexagon spiral, starting with 2

Source: https://oeis.org/A397826
OEIS sequence author: Scott R. Shannon.
Upstream Lean statement credit: Sudharsan Rajendiran.

A397826: `a(1) = 2`; for `n > 1`, `a(n)` is the smallest unused number greater than 2, placed on a
hexagon spiral, that is coprime to every earlier term adjacent to it on the spiral (the entry's
example: a(10) = 8 is the smallest unused number coprime to all of its earlier neighbors 3, 5, 17).
The coverage conjecture asks whether every integer at least 2 occurs. Since `1` can never occur
(every term after the first exceeds 2), we state the conjecture for the numbers `m ≥ 2`: every
`m ≥ 2` is a term. This added hypothesis `m ≥ 2` only excludes the trivial counterexample `1`.

Conventions: cells are axial coordinates `(q, r) : ℤ × ℤ` with the six unit steps
`E = (1, 0)`, `NE = (0, 1)`, `NW = (-1, 1)`, `W = (-1, 0)`, `SW = (0, -1)`, `SE = (1, -1)`; two cells
are adjacent iff their difference is one of these steps. The spiral (matching the illustration in
the entry) puts the first term at the origin and the second at `E`, then runs counterclockwise:
after ring `k - 1` it steps `E` once and traces ring `k` by the steps
`NE^(k-1), NW^k, W^k, SW^k, SE^k, E^k`. Internally terms are indexed from `0`, so `b i = a(i + 1)`.
-/

namespace OMA.S_oeis_a397826

/-- The steps of ring `k ≥ 1` of the spiral, followed by the step `E` into ring `k + 1`. -/
def ringMoves (k : ℕ) : List (ℤ × ℤ) :=
  List.replicate (k - 1) (0, 1) ++ List.replicate k (-1, 1) ++ List.replicate k (-1, 0) ++
    List.replicate k (0, -1) ++ List.replicate k (1, -1) ++ List.replicate k (1, 0) ++ [(1, 0)]

/-- All spiral steps from the center through ring `K` (the step from cell `n` to cell `n + 1` is
entry `n`; this list has more than `K` entries). -/
def moves (K : ℕ) : List (ℤ × ℤ) :=
  (1, 0) :: (List.range K).flatMap (fun k => ringMoves (k + 1))

/-- The cell of the `n`-th term of the spiral (0-based; the first term at the origin). -/
def pos (n : ℕ) : ℤ × ℤ :=
  ((moves n).take n).sum

/-- Two cells of the hexagonal grid are adjacent. -/
def Adj (c d : ℤ × ℤ) : Prop :=
  (d.1 - c.1, d.2 - c.2) ∈
    ([(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : List (ℤ × ℤ))

/-- The first `n` terms, 0-based: the first is `2`; each later term is the least unused `m > 2`
coprime to every earlier term in an adjacent cell. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    tab n ++ [if n = 0 then 2 else
      sInf {m : ℕ | 2 < m ∧ m ∉ tab n ∧
        ∀ j < n, Adj (pos j) (pos n) → Nat.Coprime m ((tab n).getD j 0)}]

/-- `b i = A397826(i + 1)`. -/
noncomputable def b (i : ℕ) : ℕ :=
  (tab (i + 1)).getD i 0

end OMA.S_oeis_a397826


-- Credit: @Brean0
namespace OMA.R_oeis_a397826_R1
open OMA.S_oeis_a397826

/-- Some term at least k is divisible by every prime up to k. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ i : ℕ, k ≤ b i ∧ ∀ p : ℕ, p.Prime → p ≤ k → p ∣ b i

/-- Every smaller integer supported on the same primes, or a subset of them,
has already been placed by the time the larger label is placed. -/
def H2 : Prop :=
  ∀ i m : ℕ, 2 ≤ m → m ≤ b i → (∀ p : ℕ, p.Prime → p ∣ m → p ∣ b i) →
    ∃ j ≤ i, b j = m

end OMA.R_oeis_a397826_R1

namespace OMA.A397826

open OMA.S_oeis_a397826

private lemma ringMoves_sum {k : ℕ} (hk : 1 ≤ k) : (ringMoves k).sum = (1, -1) := by
  have cast_sub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk
  simp only [ringMoves, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, add_zero,
    nsmul_eq_mul]
  apply Prod.ext
  · simp
  · simp [cast_sub]
    ring

private lemma moves_succ (k : ℕ) : moves (k + 1) = moves k ++ ringMoves (k + 1) := by
  simp [moves, List.range_succ, List.flatMap_append]

private lemma moves_length (k : ℕ) : k + 1 ≤ (moves k).length := by
  induction k with
  | zero => simp [moves]
  | succ k ih =>
    rw [moves_succ, List.length_append]
    have nonempty : 1 ≤ (ringMoves (k + 1)).length := by
      simp [ringMoves]
      omega
    omega

lemma moves_lower (k : ℕ) : k ≤ (moves k).length := (Nat.le_succ k).trans (moves_length k)

private lemma moves_prefix {j k : ℕ} (h : j ≤ k) : moves j <+: moves k := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    apply ih.trans
    exact ⟨ringMoves _, (moves_succ _).symm⟩

private lemma moves_sum (k : ℕ) : (moves k).sum = ((k : ℤ) + 1, -(k : ℤ)) := by
  induction k with
  | zero => simp [moves]
  | succ k ih =>
    rw [moves_succ, List.sum_append, ih, ringMoves_sum (Nat.succ_pos k)]
    simp
    omega

/-- At the start of ring `k+1`, the first coordinate in the encoded walk is `k+1`. -/
lemma ring_start_fst (k : ℕ) : (pos ((moves k).length)).1 = (k : ℤ) + 1 := by
  have hprefix := List.prefix_iff_eq_take.mp (moves_prefix (moves_lower k))
  exact congrArg Prod.fst ((congrArg List.sum hprefix.symm).trans (moves_sum k))

end OMA.A397826



open OMA.S_oeis_a397826

private def eligible (i : ℕ) : Set ℕ := {m | 2 < m ∧ m ∉ tab i ∧
  ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime m ((tab i).getD j 0)}

private noncomputable def nextLabel (i : ℕ) : ℕ :=
  if i = 0 then 2 else sInf (eligible i)

private theorem tab_succ (i : ℕ) : tab (i + 1) = tab i ++ [nextLabel i] := rfl

private theorem length_tab (i : ℕ) : (tab i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [tab_succ, ih]

private theorem label_eq (i : ℕ) : b i = nextLabel i := by
  rw [b, tab_succ, List.getD_append_right _ _ _ _ (by simp [length_tab]), length_tab]
  simp

private theorem occurs_lt {i m : ℕ} (hm : m ∈ tab i) : ∃ j < i, b j = m := by
  induction i with
  | zero => simp [tab] at hm
  | succ i ih =>
      rw [tab_succ, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨j, hj, hjm⟩ := ih hm
        exact ⟨j, hj.trans (Nat.lt_succ_self i), hjm⟩
      · exact ⟨i, Nat.lt_succ_self i, (label_eq i).trans (List.mem_singleton.mp hm).symm⟩

private theorem eligible_nonempty {i : ℕ} (hpos : ∀ x ∈ tab i, 0 < x) :
    (eligible i).Nonempty := by
  let maxLabel := (tab i).max?.getD 0
  obtain ⟨p, hlarge, hprime⟩ := Nat.exists_infinite_primes (maxLabel + 3)
  have smaller {x : ℕ} (hx : x ∈ tab i) : x < p := by
    have hb : x ≤ maxLabel := List.le_max?_getD_of_mem hx
    omega
  refine ⟨p, by omega, fun h => (smaller h).false, ?_⟩
  intro j hj _
  have hidx : j < (tab i).length := by simpa [length_tab] using hj
  have hmem : (tab i).getD j 0 ∈ tab i := by
    rw [List.getD_eq_getElem _ _ hidx]
    exact List.mem_of_getElem rfl
  exact hprime.coprime_iff_not_dvd.mpr fun h =>
    (Nat.le_of_dvd (hpos _ hmem) h).not_gt (smaller hmem)

private theorem tab_pos (i : ℕ) : ∀ x ∈ tab i, 0 < x := by
  induction i with
  | zero => simp [tab]
  | succ i ih =>
      intro x hx
      rw [tab_succ, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton.mp hx, nextLabel]
        split
        · decide
        · exact Nat.zero_lt_of_lt (show 2 < sInf (eligible i) from
            (isLeast_csInf (eligible_nonempty ih)).1.1)

private theorem b_zero : b 0 = 2 := by
  rw [label_eq]
  simp [nextLabel]


private theorem label_isLeast {i : ℕ} (hi : i ≠ 0) : IsLeast (eligible i) (b i) := by
  rw [label_eq, nextLabel, if_neg hi]
  exact isLeast_csInf (eligible_nonempty (tab_pos i))

private theorem tab_getD_eq_label {i j : ℕ} (hj : j < i) : (tab i).getD j 0 = b j := by
  induction i with
  | zero => omega
  | succ i ih =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · rw [tab_succ, List.getD_append _ _ _ _ (by simpa [length_tab] using hj')]
        exact ih hj'
      · rfl

private theorem labels_injective : Function.Injective b := by
  have different {i j : ℕ} (hij : i < j) : b i ≠ b j := by
    have hi : i < (tab j).length := by simpa [length_tab] using hij
    have hmem : b i ∈ tab j := by
      rw [← tab_getD_eq_label hij, List.getD_eq_getElem _ _ hi]
      exact List.mem_of_getElem rfl
    intro h
    exact (label_isLeast (by omega : j ≠ 0)).1.2.1 (h ▸ hmem)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (different hij h).elim
  · exact hij
  · exact (different hij h.symm).elim

private theorem labels_eventually_gt (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, m < b i := by
  have hf : (b ⁻¹' Set.Iic m).Finite :=
    Set.Finite.preimage labels_injective.injOn (Set.finite_Iic m)
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨N + 1, fun i hi => ?_⟩
  by_contra! h
  have hsmall : i ∈ b ⁻¹' Set.Iic m := h
  have hil := hN hsmall
  omega

private theorem adj_fst_sub_le_one {c d : ℤ × ℤ} (h : Adj c d) : d.1 - c.1 ≤ 1 := by
  simp only [Adj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  omega

/-- The greedy rule covers every positive power of a prime, given the unbounded ring starts. -/
theorem OMA.prime_power_occurs
    (closure : OMA.R_oeis_a397826_R1.H2)
    (ring_start : ∀ k : ℕ, (pos (moves k).length).1 = (k : ℤ) + 1)
    (moves_lower : ∀ k : ℕ, k ≤ (moves k).length)
    (p e : ℕ) (hp : p.Prime) (he : 0 < e) : ∃ j : ℕ, b j = p ^ e := by
  have hm : 2 ≤ p ^ e := hp.two_le.trans (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p he.ne'))
  by_cases hm2 : p ^ e = 2
  · exact ⟨0, b_zero.trans hm2.symm⟩
  by_contra habsent
  obtain ⟨N, hlarge⟩ := labels_eventually_gt (p ^ e)
  have earlier {j : ℕ} (hdvd : p ∣ b j) : j < N := by
    by_contra! hj
    obtain ⟨t, _, ht⟩ := closure j (p ^ e) hm (hlarge j hj).le (fun q hq hqdiv => by
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hqdiv
      exact (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp ▸ hdvd)
    exact habsent ⟨t, ht⟩
  obtain ⟨X, hX⟩ : BddAbove ((fun j : ℕ => (pos j).1) '' Set.Iio N) :=
    ((Set.finite_Iio N).image _).bddAbove
  let k := N + X.toNat + 1
  let i := (moves k).length
  have hki : k ≤ i := moves_lower k
  have hNi : N ≤ i := (show N ≤ k by dsimp [k]; omega).trans hki
  have hi : i ≠ 0 := by dsimp [k] at hki; omega
  have hx : X < (pos i).1 - 1 := by
    change X < (pos (moves k).length).1 - 1
    rw [ring_start k]
    dsimp [k]
    omega
  have heligible : p ^ e ∈ eligible i := by
    refine ⟨by omega, ?_, ?_⟩
    · intro hmem
      obtain ⟨j, _, hj⟩ := occurs_lt hmem
      exact habsent ⟨j, hj⟩
    · intro j hj hadj
      rw [tab_getD_eq_label hj]
      apply Nat.Coprime.pow_left
      apply hp.coprime_iff_not_dvd.mpr
      intro hpj
      have hj' : j ∈ Set.Iio N := earlier hpj
      have hpos : (pos j).1 ≤ X := hX ⟨j, hj', rfl⟩
      have hdiff := adj_fst_sub_le_one hadj
      omega
  exact ((label_isLeast hi).2 heligible).not_gt (hlarge i hNi)


theorem OMA.prime_support_closure : OMA.R_oeis_a397826_R1.H2 := by
  intro i m hm hmi hsupport
  by_cases hm2 : m = 2
  · exact ⟨0, Nat.zero_le _, b_zero.trans hm2.symm⟩
  have hm' : 2 < m := by omega
  have hi : i ≠ 0 := by
    rintro rfl
    rw [b_zero] at hmi
    omega
  by_cases hmem : m ∈ tab i
  · obtain ⟨j, hj, he⟩ := occurs_lt hmem
    exact ⟨j, hj.le, he⟩
  have hb : IsLeast (eligible i) (b i) := by
    rw [label_eq, nextLabel, if_neg hi]
    exact isLeast_csInf (eligible_nonempty (tab_pos i))
  have hcop : ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime m ((tab i).getD j 0) := by
    intro j hj ha
    by_contra hc
    obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hsupport p hp hpm, hpj⟩) (hb.1.2.2 j hj ha)
  exact ⟨i, le_rfl, le_antisymm (hb.2 ⟨hm', hmem, hcop⟩) hmi⟩


/-- Every positive prime power occurs in the encoded greedy hexagonal spiral. -/
theorem OMA.every_prime_power_occurs (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ∃ j : ℕ, b j = p ^ e :=
  OMA.prime_power_occurs OMA.prime_support_closure
    OMA.A397826.ring_start_fst OMA.A397826.moves_lower p e hp he

#print axioms OMA.prime_support_closure
#print axioms OMA.every_prime_power_occurs

namespace OMA.A397826

private lemma two_le_label (i : ℕ) : 2 ≤ b i := by
  by_cases hi : i = 0
  · simp [hi, b_zero]
  · exact (label_isLeast hi).1.1.le

/-- Every prime divisor of a selected label has already occurred. -/
lemma factor_has_occurred {i p : ℕ} (hp : p.Prime) (hdvd : p ∣ b i) :
    ∃ j ≤ i, b j = p := by
  have hpi := Nat.le_of_dvd (by have := two_le_label i; omega) hdvd
  refine OMA.prime_support_closure i p hp.two_le hpi ?_
  intro q hq hqp
  exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm ▸ hdvd

/-- An unused prime places an upper bound on the next greedy label. -/
lemma label_le_unused_prime {i p : ℕ} (hp : p.Prime)
    (unused : ∀ j < i, b j ≠ p) : b i ≤ p := by
  by_cases hi : i = 0
  · simpa [hi, b_zero] using hp.two_le
  have hp2 : 2 < p := by
    have hne := unused 0 (Nat.pos_of_ne_zero hi)
    rw [b_zero] at hne
    have := hp.two_le
    omega
  refine (label_isLeast hi).2 ⟨hp2, ?_, ?_⟩
  · intro hm
    obtain ⟨j, hj, hjp⟩ := occurs_lt hm
    exact unused j hj hjp
  · intro j hj _
    rw [tab_getD_eq_label hj]
    apply hp.coprime_iff_not_dvd.mpr
    intro hdvd
    obtain ⟨t, ht, htp⟩ := factor_has_occurred hp hdvd
    exact unused t (ht.trans_lt hj) htp

lemma primes_appear_in_order {i p q : ℕ} (hp : p.Prime) (hld : b i = q) (hpq : p < q) :
    ∃ j < i, b j = p := by
  by_contra! h
  exact hpq.not_ge (hld ▸ label_le_unused_prime hp h)

/-- The prime p appears in the first p−1 labels, with zero-based index at most p−2. -/
lemma prime_index_le {p : ℕ} (hp : p.Prime) : ∃ j ≤ p - 2, b j = p := by
  by_contra! h
  have hsubset :
      (Finset.range (p - 1)).image b ⊆ Finset.Ico 2 p := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjp : j ≤ p - 2 := by have := Finset.mem_range.mp hj; omega
    have unused : ∀ t < j, b t ≠ p := fun t ht => h t (ht.le.trans hjp)
    exact Finset.mem_Ico.mpr ⟨two_le_label j,
      (label_le_unused_prime hp unused).lt_of_ne (h j hjp)⟩
  have hcount := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ labels_injective, Finset.card_range, Nat.card_Ico] at hcount
  have := hp.two_le
  omega

lemma label_le_of_many_primes {i B : ℕ}
    (hcount : i < ((Finset.range (B + 1)).filter Nat.Prime).card) : b i ≤ B := by
  by_contra! hlarge
  have hsub : ((Finset.range (B + 1)).filter Nat.Prime) ⊆ (tab i).toFinset := by
    intro p hp
    obtain ⟨hrange, hprime⟩ := Finset.mem_filter.mp hp
    rw [List.mem_toFinset]
    by_contra hm
    have unused : ∀ j < i, b j ≠ p := by
      intro j hj hjp
      have hindex : j < (tab i).length := by simpa [length_tab] using hj
      have hmem : (tab i).getD j 0 ∈ tab i := by
        rw [List.getD_eq_getElem _ _ hindex]
        exact List.mem_of_getElem rfl
      rw [tab_getD_eq_label hj, hjp] at hmem
      exact hm hmem
    have hle := label_le_unused_prime hprime unused
    have := Finset.mem_range.mp hrange
    omega
  exact hcount.not_ge ((Finset.card_le_card hsub).trans (by simpa [length_tab] using (List.toFinset_card_le (tab i))))

end OMA.A397826

#print axioms OMA.A397826.prime_index_le
#print axioms OMA.A397826.label_le_of_many_primes

namespace OMA.A397826

private lemma succ_le_two_pow (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ]
    omega

private lemma centralBinom_le_prime_bound {n : ℕ} (hn : 0 < n) :
    n.centralBinom ≤ (2 * n) ^ (2 * n).primesLE.card := by
  have hproduct :
      (∏ p ∈ (2 * n).primesLE, p ^ n.centralBinom.factorization p) = n.centralBinom := by
    trans (∏ p ∈ Finset.range (2 * n + 1), p ^ n.centralBinom.factorization p)
    · apply Finset.prod_subset
      · rw [Nat.primesLE_eq_filter_range]
        exact Finset.filter_subset _ _
      · intro p hp hnot
        have hnp : ¬ p.Prime := by
          intro hprime
          exact hnot (Nat.mem_primesLE.mpr ⟨by have := Finset.mem_range.mp hp; omega, hprime⟩)
        simp [Nat.factorization_eq_zero_of_not_prime _ hnp]
    · exact Nat.prod_pow_factorization_centralBinom n
  calc
    n.centralBinom = ∏ p ∈ (2 * n).primesLE, p ^ n.centralBinom.factorization p := hproduct.symm
    _ ≤ ∏ _p ∈ (2 * n).primesLE, 2 * n := by
      apply Finset.prod_le_prod'
      intro p _
      exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * n) ^ (2 * n).primesLE.card := by simp

private lemma two_pow_lt_centralBinom {n : ℕ} (hn : 4 ≤ n) : 2 ^ n < n.centralBinom := by
  by_contra! h
  have hn' : n ≤ 2 ^ n := (Nat.le_succ n).trans (succ_le_two_pow n)
  have hproduct : n * n.centralBinom ≤ 4 ^ n := by
    calc
      n * n.centralBinom ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn' h
      _ = 4 ^ n := (mul_pow (2 : ℕ) 2 n).symm
  exact (Nat.four_pow_lt_mul_centralBinom n hn).not_ge hproduct

private lemma many_primes_of_exponential_bound {i n e : ℕ} (hn : 4 ≤ n)
    (hbase : 2 * n ≤ 2 ^ e) (hexp : e * i ≤ n) : i < (2 * n).primesLE.card := by
  by_contra! hcnt
  let c := (2 * n).primesLE.card
  change c ≤ i at hcnt
  have he := (Nat.mul_le_mul_left e hcnt).trans hexp
  have hcontr :=
    calc
      2 ^ n < n.centralBinom := two_pow_lt_centralBinom hn
      _ ≤ (2 * n) ^ c := centralBinom_le_prime_bound (by omega)
      _ ≤ (2 ^ e) ^ c := Nat.pow_le_pow_left hbase _
      _ = 2 ^ (e * c) := (pow_mul (2 : ℕ) e c).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) he
  exact hcontr.false

private lemma many_primes_le_quadratic (i : ℕ) : i < (8 * (i + 1) ^ 2).primesLE.card := by
  let j := i + 1
  let n := 4 * j * j
  have hn : 4 ≤ n := by dsimp [n, j]; nlinarith
  have hB : 2 * n = 8 * (i + 1) ^ 2 := by dsimp [n, j]; ring
  rw [← hB]
  have hj : j ≤ 2 ^ i := succ_le_two_pow i
  have hbase : 2 * n ≤ 2 ^ (4 * j) := by
    calc
      2 * n = 8 * j ^ 2 := by dsimp [n]; ring
      _ ≤ 8 * (2 ^ i) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)
      _ = 2 ^ (2 * i + 3) := by
        rw [← pow_mul, mul_comm i 2, pow_add, mul_comm]
        rfl
      _ ≤ 2 ^ (4 * j) := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp [j]
        omega
  exact many_primes_of_exponential_bound hn hbase (Nat.mul_le_mul_left _ (by dsimp [j]; omega))

/-- Every selected label is bounded by an explicit quadratic in its zero-based index. -/
lemma label_le_quadratic (i : ℕ) : b i ≤ 8 * (i + 1) ^ 2 := by
  apply label_le_of_many_primes
  rw [← Nat.primesLE_eq_filter_range]
  exact many_primes_le_quadratic i

/-- The first unused prime bounds the greedy labels by an explicit (i\log i) expression. -/
lemma label_le_logarithmic (i : ℕ) : b i ≤ 8 * (i + 1) * (Nat.log 2 (i + 1) + 1) := by
  let j := i + 1
  let L := Nat.log 2 j + 1
  let n := 4 * L * j
  have hL : 0 < L := by dsimp [L]; omega
  have hj : 0 < j := by dsimp [j]; omega
  have hn : 4 ≤ n := by dsimp [n]; nlinarith
  have hjpow : j ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) j).le
  have hLpow : L ≤ 2 ^ (L - 1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ L)] using (succ_le_two_pow (L - 1))
  have heq : 2 * n = 8 * j * L := by dsimp [n]; ring
  have hbase : 2 * n ≤ 2 ^ (4 * L) := by
    calc
      2 * n = 8 * j * L := heq
      _ ≤ 8 * (2 ^ L) * (2 ^ (L - 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hjpow) hLpow
      _ = 2 ^ (3 + L + (L - 1)) := by
        conv_lhs => congr; congr; change 2 ^ (3 : ℕ)
        rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hexp : 4 * L * i ≤ n := Nat.mul_le_mul_left _ (by dsimp [j]; omega)
  apply label_le_of_many_primes
  rw [← Nat.primesLE_eq_filter_range]
  change i < (8 * j * L).primesLE.card
  rw [← heq]
  exact many_primes_of_exponential_bound hn hbase hexp

end OMA.A397826

#print axioms OMA.A397826.label_le_quadratic
#print axioms OMA.A397826.label_le_logarithmic

namespace OMA.A397826

open OMA.S_oeis_a397826

/-- Ring coordinates, starting just above the lower-right corner. -/
def ringCell (k : ℤ) (side : Fin 6) (j : ℤ) : ℤ × ℤ :=
  ![(k, 1-k+j), (k-1-j, 1+j), (-1-j, k), (-k, k-1-j), (-k+1+j, -1-j), (1+j, -k)] side

private lemma ring_length (k : ℕ) : (ringMoves (k + 1)).length = 6 * (k + 1) := by
  simp [ringMoves]
  omega

lemma ring_start_index (k : ℕ) : (moves k).length = 1 + 3 * k * (k + 1) := by
  induction k with
  | zero => simp [moves]
  | succ k ih =>
      rw [moves_succ, List.length_append, ih, ring_length]
      ring

private lemma pos_after_prefix {k j : ℕ} (hj : j ≤ 6 * (k + 1)) :
    pos ((moves k).length + j) = (moves k).sum + ((ringMoves (k + 1)).take j).sum := by
  have hlower : k + 1 ≤ (moves k).length + j := (moves_length k).trans (Nat.le_add_right _ _)
  have hp := List.prefix_iff_eq_take.mp (moves_prefix hlower)
  have ht := congrArg (List.take ((moves k).length + j)) hp
  have hupper : (moves k).length + j ≤ (moves (k + 1)).length := by
    rw [moves_succ, List.length_append, ring_length]
    omega
  rw [List.take_take, Nat.min_eq_left hupper, moves_succ, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at ht
  exact (congrArg List.sum ht.symm).trans List.sum_append

private lemma take_last_step_sum (i : ℕ) :
    (([(1, 0)] : List (ℤ × ℤ)).take i).sum = if i = 0 then (0, 0) else (1, 0) := by
  cases i <;> simp <;> rfl

set_option maxHeartbeats 1500000 in
/-- The declared Lean walk lands on the explicit half-open ring sides. -/
lemma pos_ring_cell (k : ℕ) (s : Fin 6) (j : Fin (k + 1)) :
    pos ((moves k).length + s.val * (k + 1) + j.val) = ringCell (k + 1 : ℤ) s j.val := by
  have hs : s.val < 6 := s.isLt
  have hj : j.val < k + 1 := j.isLt
  have hbound : s.val * (k + 1) + j.val ≤ 6 * (k + 1) := by
    have hmul := Nat.mul_le_mul_right (k + 1) (show s.val ≤ 5 by omega)
    omega
  rw [Nat.add_assoc, pos_after_prefix hbound, moves_sum]
  fin_cases s <;> apply Prod.ext <;>
    simp [ringCell, ringMoves, List.take_append, List.sum_append, take_last_step_sum] <;>
    split_ifs <;> omega

/-- The boundary of the axial hexagon cut out by `|q|, |r|, |q+r| ≤ k`. -/
def onShell (k : ℤ) (c : ℤ × ℤ) : Prop :=
  -k ≤ c.1 ∧ c.1 ≤ k ∧ -k ≤ c.2 ∧ c.2 ≤ k ∧ -k ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ k ∧
    (c.1 = k ∨ c.1 + c.2 = k ∨ c.2 = k ∨ c.1 = -k ∨ c.1 + c.2 = -k ∨ c.2 = -k)

lemma ringCell_onShell {k j : ℤ} (s : Fin 6) (hj : 0 ≤ j) (hj' : j < k) :
    onShell k (ringCell k s j) := by
  fin_cases s <;> simp [onShell, ringCell] <;> omega

lemma ringCell_eq_iff {k j l : ℤ} {s t : Fin 6} (hj : 0 ≤ j) (hj' : j < k) (hl : 0 ≤ l)
    (hl' : l < k) (h : ringCell k s j = ringCell k t l) : s = t ∧ j = l := by
  fin_cases s <;> fin_cases t <;> simp [ringCell] at h ⊢ <;> omega

lemma onShell_exists_ringCell {k : ℤ} {c : ℤ × ℤ} (hk : 0 < k) (hc : onShell k c) :
    ∃ (s : Fin 6) (j : ℤ), 0 ≤ j ∧ j < k ∧ ringCell k s j = c := by
  obtain ⟨q, r⟩ := c
  simp only [onShell] at hc
  by_cases h0 : q = k ∧ 1 - k ≤ r
  · refine ⟨0, r+k-1, by omega, by omega, ?_⟩
    simp [ringCell, h0.1] <;> omega
  by_cases h1 : q + r = k ∧ 1 ≤ r
  · refine ⟨1, r-1, by omega, by omega, ?_⟩
    simp [ringCell] <;> omega
  by_cases h2 : r = k ∧ q ≤ -1
  · refine ⟨2, -q-1, by omega, by omega, ?_⟩
    simp [ringCell, h2.1] <;> omega
  by_cases h3 : q = -k ∧ r ≤ k-1
  · refine ⟨3, k-1-r, by omega, by omega, ?_⟩
    simp [ringCell, h3.1] <;> omega
  by_cases h4 : q + r = -k ∧ r ≤ -1
  · refine ⟨4, -r-1, by omega, by omega, ?_⟩
    simp [ringCell] <;> omega
  · refine ⟨5, q-1, by omega, by omega, ?_⟩
    simp [ringCell] <;> omega

private lemma onShell_radius_eq {k l : ℤ} {c : ℤ × ℤ} (hk : onShell k c) (hl : onShell l c) : k = l := by
  simp only [onShell] at hk hl
  omega

private lemma ring_index {index : ℕ} (hindex : 0 < index) :
    ∃ (k : ℕ) (s : Fin 6) (j : Fin (k + 1)), index = (moves k).length + s.val * (k + 1) + j.val := by
  let inEarlierRings (k : ℕ) : Prop := index < (moves (k + 1)).length
  have hex : ∃ k, inEarlierRings k := ⟨index, (Nat.lt_succ_self index).trans_le (moves_lower (index + 1))⟩
  let k := Nat.find hex
  have hupper : index < (moves (k + 1)).length := Nat.find_spec hex
  have hlower : (moves k).length ≤ index := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simpa [hk, moves] using (Nat.succ_le_of_lt hindex)
    · have hlt : k - 1 < Nat.find hex := by change k - 1 < k; omega
      have hnext : k - 1 + 1 = k := by omega
      exact Nat.le_of_not_gt fun h => (Nat.find_min hex hlt) (by simpa only [inEarlierRings, hnext] using h)
  rw [moves_succ, List.length_append, ring_length] at hupper
  let offset := index - (moves k).length
  have hsize : offset < 6 * (k + 1) := by dsimp [offset]; omega
  let s : Fin 6 := ⟨offset / (k + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).2 hsize⟩
  let j : Fin (k + 1) := ⟨offset % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  refine ⟨k, s, j, ?_⟩
  change index = (moves k).length + (offset / (k + 1)) * (k + 1) + offset % (k + 1)
  rw [mul_comm (offset / (k + 1)) (k + 1)]
  have hdivision := Nat.mod_add_div offset (k + 1)
  dsimp [offset] at *
  omega

private lemma pos_ne_origin {index : ℕ} (hindex : 0 < index) : pos index ≠ (0, 0) := by
  obtain ⟨k, s, j, h⟩ := ring_index hindex
  rw [h, pos_ring_cell]
  intro heq
  have hs := ringCell_onShell s (by positivity : 0 ≤ (j.val : ℤ)) (by exact_mod_cast j.isLt : (j.val : ℤ) < k + 1)
  rw [heq] at hs
  simp [onShell] at hs
  omega

/-- No two indices of the declared spiral use the same axial cell. -/
lemma pos_injective : Function.Injective pos := by
  intro i j h
  have hzero : pos 0 = (0, 0) := rfl
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · exact (pos_ne_origin hj (h.symm.trans hzero)).elim
  · exact (pos_ne_origin hi (h.trans hzero)).elim
  · obtain ⟨k, s, a, hi⟩ := ring_index hi
    obtain ⟨l, t, b, hj⟩ := ring_index hj
    rw [hi, hj, pos_ring_cell, pos_ring_cell] at h
    have ha_lt : (a.val : ℤ) < k + 1 := by exact_mod_cast a.isLt
    have hb_lt : (b.val : ℤ) < l + 1 := by exact_mod_cast b.isLt
    have hs := ringCell_onShell s (by positivity : 0 ≤ (a.val : ℤ)) ha_lt
    have ht := ringCell_onShell t (by positivity : 0 ≤ (b.val : ℤ)) hb_lt
    have hkl := onShell_radius_eq hs (h.symm ▸ ht)
    have hkl' : k = l := by omega
    subst l
    obtain ⟨rfl, hab⟩ := ringCell_eq_iff (by positivity) ha_lt (by positivity) hb_lt h
    have hab' : a = b := Fin.ext (by exact_mod_cast hab)
    subst b
    exact hi.trans hj.symm

end OMA.A397826

#print axioms OMA.A397826.pos_ring_cell
#print axioms OMA.A397826.ringCell_eq_iff
#print axioms OMA.A397826.onShell_exists_ringCell
#print axioms OMA.A397826.pos_injective

namespace OMA.A397826

open OMA.S_oeis_a397826

set_option maxHeartbeats 1500000 in
/-- Every axial cell lies on the declared spiral. -/
lemma pos_surjective : Function.Surjective pos := by
  rintro ⟨q, r⟩
  by_cases hzero : (q, r) = (0, 0)
  · exact ⟨0, hzero.symm⟩
  let radius := max q (max (q + r) (max r (max (-q) (max (-(q + r)) (-r)))))
  have hshell : onShell radius (q, r) := by
    simp only [onShell, radius, max_def]
    split_ifs <;> omega
  have hpos : 0 < radius := by
    by_contra! h
    simp only [onShell] at hshell
    exact hzero (Prod.ext (by omega) (by omega))
  obtain ⟨s, j, hj, hj', hcell⟩ := onShell_exists_ringCell hpos hshell
  let k := radius.toNat - 1
  have hcast : (k : ℤ) + 1 = radius := by dsimp [k]; omega
  let offset : Fin (k + 1) := ⟨j.toNat, by omega⟩
  refine ⟨(moves k).length + s.val * (k + 1) + offset.val, ?_⟩
  rw [pos_ring_cell, hcast]
  change ringCell radius s (j.toNat : ℤ) = (q, r)
  rwa [Int.toNat_of_nonneg hj]

/-- The encoded A397826 spiral enumerates every axial cell exactly once. -/
lemma pos_bijective : Function.Bijective pos := ⟨pos_injective, pos_surjective⟩

end OMA.A397826

#print axioms OMA.A397826.pos_bijective


namespace OMA.A397826

open OMA.S_oeis_a397826

private def earlierDisplacements (s : Fin 6) : Finset (ℤ × ℤ) :=
  ![{(-1, 1), (-1, 0), (0, -1)},
    {(-1, 0), (0, -1), (1, -1)},
    {(0, -1), (1, -1), (1, 0)},
    {(1, -1), (1, 0), (0, 1)},
    {(1, 0), (0, 1), (-1, 1)},
    {(0, 1), (-1, 1), (-1, 0)}] s

private def toward (x y : ℤ × ℤ) : ℤ × ℤ :=
  (y.1 - x.1, y.2 - x.2)

/-- Inward neighbors use three possible directions determined by the ring side. -/
private lemma inward_displacement {r a : ℤ} {old : ℤ × ℤ} (s : Fin 6)
    (hx : -r < old.1 ∧ old.1 < r)
    (hy : -r < old.2 ∧ old.2 < r)
    (hz : -r < old.1 + old.2 ∧ old.1 + old.2 < r)
    (hadj : Adj old (ringCell r s a)) :
    toward (ringCell r s a) old ∈ earlierDisplacements s := by
  fin_cases s <;>
    simp [Adj, toward, earlierDisplacements, ringCell, Prod.mk.injEq] at hadj ⊢ <;> omega

set_option maxHeartbeats 3000000 in
/-- On the same ring, the earlier neighbors use the same allowed directions. -/
private lemma same_ring_displacement (k : ℕ) (s t : Fin 6) (a b : Fin (k + 1))
    (hbefore : t.val * (k + 1) + b.val < s.val * (k + 1) + a.val)
    (hadj : Adj (ringCell (k + 1 : ℤ) t b.val) (ringCell (k + 1 : ℤ) s a.val)) :
    toward (ringCell (k + 1 : ℤ) s a.val) (ringCell (k + 1 : ℤ) t b.val) ∈
      earlierDisplacements s := by
  have ha0 : 0 ≤ (a.val : ℤ) := by positivity
  have hb0 : 0 ≤ (b.val : ℤ) := by positivity
  have ha : (a.val : ℤ) < k + 1 := by exact_mod_cast a.isLt
  have hb : (b.val : ℤ) < k + 1 := by exact_mod_cast b.isLt
  fin_cases s <;> fin_cases t <;>
    simp [Adj, toward, earlierDisplacements, ringCell, Prod.mk.injEq] at hadj hbefore ⊢ <;>
    try omega
  all_goals
    simp only [← Fin.val_eq_zero_iff]
    omega

private lemma ring_position_before_next (k : ℕ) (s : Fin 6) (a : Fin (k + 1)) :
    (moves k).length + s.val * (k + 1) + a.val < (moves (k + 1)).length := by
  rw [moves_succ, List.length_append, ring_length]
  have hs : s.val ≤ 5 := by have := s.isLt; omega
  have hmul := Nat.mul_le_mul_right (k + 1) hs
  have ha := a.isLt
  omega

private lemma earlier_displacement_of_index {i j k : ℕ} (s : Fin 6) (a : Fin (k + 1))
    (hi : i = (moves k).length + s.val * (k + 1) + a.val)
    (hji : j < i) (hadj : Adj (pos j) (pos i)) :
    toward (pos i) (pos j) ∈ earlierDisplacements s := by
  have hiPos : pos i = ringCell (k + 1 : ℤ) s a.val := by rw [hi, pos_ring_cell]
  by_cases hj0 : j = 0
  · have hjPos : pos j = (0, 0) := by rw [hj0]; rfl
    rw [hiPos, hjPos] at hadj ⊢
    have hinside : -(k + 1 : ℤ) < 0 ∧ 0 < (k + 1 : ℤ) := by omega
    exact inward_displacement s hinside hinside hinside hadj
  have hj : 0 < j := Nat.zero_lt_of_ne_zero hj0
  obtain ⟨l, t, b, hjIndex⟩ := ring_index hj
  have hjPos : pos j = ringCell (l + 1 : ℤ) t b.val := by rw [hjIndex, pos_ring_cell]
  have hlk : l ≤ k := by
    by_contra! hkl
    have hprefix := (moves_prefix (show k + 1 ≤ l by omega)).length_le
    have hupper : i < (moves (k + 1)).length := by
      rw [hi]
      exact ring_position_before_next k s a
    omega
  rw [hiPos, hjPos] at hadj ⊢
  rcases lt_or_eq_of_le hlk with hlt | heq
  · have hb : (b.val : ℤ) < l + 1 := by exact_mod_cast b.isLt
    have hcell := ringCell_onShell t (by positivity : 0 ≤ (b.val : ℤ)) hb
    simp only [onShell] at hcell
    exact inward_displacement s (by omega) (by omega) (by omega) hadj
  · subst l
    have hbefore : t.val * (k + 1) + b.val < s.val * (k + 1) + a.val := by omega
    exact same_ring_displacement k s t a b hbefore hadj

/-- Every index in the encoded spiral has at most three adjacent earlier cells. -/
theorem card_earlier_neighbors_le_three (i : ℕ) (neighbors : Finset ℕ)
    (hmem : ∀ j ∈ neighbors, j < i ∧ Adj (pos j) (pos i)) :
    neighbors.card ≤ 3 := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hEmpty : neighbors ⊆ (∅ : Finset ℕ) := by
      intro j hj
      exact ((Nat.not_lt_zero j) (hmem j hj).1).elim
    exact (Finset.card_le_card hEmpty).trans (by decide)
  obtain ⟨k, s, a, hindex⟩ := ring_index hi
  calc
    _ ≤ (earlierDisplacements s).card := by
      apply Finset.card_le_card_of_injOn (fun j => toward (pos i) (pos j))
      · intro j hj
        exact earlier_displacement_of_index s a hindex (hmem j hj).1 (hmem j hj).2
      · intro j _ l _ heq
        apply pos_injective
        apply Prod.ext
        · have hx := congrArg Prod.fst heq
          dsimp [toward] at hx
          omega
        · have hy := congrArg Prod.snd heq
          dsimp [toward] at hy
          omega
    _ = 3 := by fin_cases s <;> decide

end OMA.A397826

#print axioms OMA.A397826.card_earlier_neighbors_le_three

private theorem two_le_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : 2 ≤ p ^ a :=
  hp.two_le.trans (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p ha.ne'))

private theorem four_le_product {p q a c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hc : 0 < c) : 4 ≤ p ^ a * q ^ c :=
  Nat.mul_le_mul (two_le_prime_pow hp ha) (two_le_prime_pow hq hc)

/-- A large enough label divisible by `p` certifies occurrence of `p^a*q^c`
provided none of its earlier neighbors is divisible by `q`. -/
theorem OMA.two_prime_power_occurs_by {p q a c i : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hc : 0 < c) (hlarge : p ^ a * q ^ c ≤ b i) (hpi : p ∣ b i)
    (hqfree : ∀ j < i, Adj (pos j) (pos i) → ¬ q ∣ b j) :
    ∃ j ≤ i, b j = p ^ a * q ^ c := by
  have hm := four_le_product hp hq ha hc
  have hi : i ≠ 0 := by rintro rfl; rw [b_zero] at hlarge; omega
  by_cases hmem : p ^ a * q ^ c ∈ tab i
  · obtain ⟨j, hj, he⟩ := occurs_lt hmem
    exact ⟨j, hj.le, he⟩
  have hleast := label_isLeast hi
  have heligible : p ^ a * q ^ c ∈ eligible i := by
    refine ⟨by omega, hmem, ?_⟩
    intro j hj hadj
    have hvalid := hleast.1.2.2 j hj hadj
    rw [tab_getD_eq_label hj] at hvalid ⊢
    have hpj : ¬ p ∣ b j := fun hd => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpi hd hvalid
    exact (Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpj)).mul_left
      (Nat.Coprime.pow_left c (hq.coprime_iff_not_dvd.mpr (hqfree j hj hadj)))
  exact ⟨i, le_rfl, le_antisymm (hleast.2 heligible) hlarge⟩

/-- The certificate above characterizes occurrence through a single local condition. -/
theorem OMA.two_prime_power_occurs_iff {p q a c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hc : 0 < c) :
    (∃ i : ℕ, b i = p ^ a * q ^ c) ↔
      ∃ i : ℕ, p ^ a * q ^ c ≤ b i ∧ p ∣ b i ∧
        ∀ j < i, Adj (pos j) (pos i) → ¬ q ∣ b j := by
  constructor
  · rintro ⟨i, he⟩
    have hm := four_le_product hp hq ha hc
    have hi : i ≠ 0 := by rintro rfl; rw [b_zero] at he; omega
    have hpi : p ∣ b i := he.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') _
    have hqi : q ∣ b i := he.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self q hc.ne') _
    refine ⟨i, he.ge, hpi, ?_⟩
    intro j hj hadj hqj
    have hcop := (label_isLeast hi).1.2.2 j hj hadj
    rw [tab_getD_eq_label hj] at hcop
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqi hqj hcop
  · rintro ⟨i, hi, hpi, hfree⟩
    obtain ⟨j, _, he⟩ := OMA.two_prime_power_occurs_by hp hq ha hc hi hpi hfree
    exact ⟨j, he⟩

/-- If the product is absent, sufficiently late labels in either prime class
have an earlier neighbor in the opposite class. The classes are then disjoint. -/
theorem OMA.missing_two_prime_power_forces_predecessors
    (closure : OMA.R_oeis_a397826_R1.H2) {p q a c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hc : 0 < c)
    (hmissing : ¬ ∃ i : ℕ, b i = p ^ a * q ^ c) :
    ∃ N : ℕ, ∀ i ≥ N,
      ¬ (p ∣ b i ∧ q ∣ b i) ∧
      (p ∣ b i → ∃ j < i, Adj (pos j) (pos i) ∧ q ∣ b j) ∧
      (q ∣ b i → ∃ j < i, Adj (pos j) (pos i) ∧ p ∣ b j) := by
  obtain ⟨N, hl⟩ := labels_eventually_gt (p ^ a * q ^ c)
  refine ⟨N, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨hpi, hqi⟩
    have hm : 2 ≤ p ^ a * q ^ c := (by decide : 2 ≤ 4).trans (four_le_product hp hq ha hc)
    obtain ⟨j, _, hj⟩ := closure i (p ^ a * q ^ c) hm (hl i hi).le (fun r hr hd => by
      rcases hr.dvd_mul.mp hd with hd | hd
      · have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
        exact he ▸ hpi
      · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd)
        exact he ▸ hqi)
    exact hmissing ⟨j, hj⟩
  · intro hpi
    by_contra hblocked
    have hfree : ∀ j < i, Adj (pos j) (pos i) → ¬ q ∣ b j :=
      fun j hj hadj hqj => hblocked ⟨j, hj, hadj, hqj⟩
    obtain ⟨j, _, hj⟩ := OMA.two_prime_power_occurs_by hp hq ha hc (hl i hi).le hpi hfree
    exact hmissing ⟨j, hj⟩
  · intro hqi
    by_contra hblocked
    have hfree : ∀ j < i, Adj (pos j) (pos i) → ¬ p ∣ b j :=
      fun j hj hadj hpj => hblocked ⟨j, hj, hadj, hpj⟩
    have hlarge : q ^ c * p ^ a ≤ b i := by simpa [Nat.mul_comm] using (hl i hi).le
    obtain ⟨j, _, hj⟩ := OMA.two_prime_power_occurs_by hq hp hc ha hlarge hqi hfree
    exact hmissing ⟨j, by simpa [Nat.mul_comm] using hj⟩

#print axioms OMA.two_prime_power_occurs_iff
#print axioms OMA.missing_two_prime_power_forces_predecessors


/-- In the greedy sequence, assuming distinct spiral cells, the first occurrence of
`p ^ e` has 0-based index at most `(p ^ e - 2) + 6 * (p ^ e / p - 1)`. -/
theorem OMA.prime_power_occurs_by
    (hpos : Function.Injective pos) (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ∃ i ≤ (p ^ e - 2) + 6 * (p ^ e / p - 1), b i = p ^ e := by
  classical
  let m := p ^ e
  let bound := (m - 2) + 6 * (m / p - 1)
  let N := bound + 1
  change ∃ i ≤ bound, b i = m
  have hpm : p ∣ m := dvd_pow_self p he.ne'
  have hm : 2 ≤ m := hp.two_le.trans (Nat.le_of_dvd (pow_pos hp.pos _) hpm)
  by_cases hm2 : m = 2
  · exact ⟨0, Nat.zero_le _, b_zero.trans hm2.symm⟩
  by_contra habsent
  have missing {i : ℕ} (hi : i < N) : b i ≠ m :=
    fun h => habsent ⟨i, by omega, h⟩
  have label_min (i : ℕ) : 2 ≤ b i := by
    by_cases hi : i = 0
    · simp [hi, b_zero]
    · exact (label_isLeast hi).1.1.le
  let small := (Finset.range N).filter (fun i => b i < m)
  let large := (Finset.range N).filter (fun i => m ≤ b i)
  let blockers := (Finset.range N).filter (fun j => p ∣ b j)
  have blocker_dvd {j : ℕ} (hj : j ∈ blockers) : p ∣ b j :=
    (Finset.mem_filter.mp hj).2
  have blocker_small {j : ℕ} (hj : j ∈ blockers) : b j < m := by
    have hjN := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    by_contra! hlarge
    obtain ⟨i, hij, hi⟩ := OMA.prime_support_closure j m hm hlarge (fun q hq hqm => by
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hqm
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ blocker_dvd hj)
    exact missing (hij.trans_lt hjN) hi
  have card_small : small.card ≤ m - 2 := by
    rw [← Nat.card_Ico]
    apply Finset.card_le_card_of_injOn b _ labels_injective.injOn
    intro i hi
    exact Finset.mem_Ico.mpr ⟨label_min i, (Finset.mem_filter.mp hi).2⟩
  have card_blockers : blockers.card ≤ m / p - 1 := by
    rw [← Nat.card_Ico]
    apply Finset.card_le_card_of_injOn (fun i => b i / p)
    · intro i hi
      have hdiv := Nat.div_mul_cancel (blocker_dvd hi)
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · by_contra! hzero
        have hquot : b i / p = 0 := Nat.lt_one_iff.mp hzero
        rw [hquot, zero_mul] at hdiv
        have := label_min i
        omega
      · apply Nat.lt_of_mul_lt_mul_right (a := p)
        rw [hdiv, Nat.div_mul_cancel hpm]
        exact blocker_small hi
    · intro i hi j hj hij
      exact labels_injective
        ((Nat.div_mul_cancel (blocker_dvd hi)).symm.trans
          ((congrArg (· * p) hij).trans (Nat.div_mul_cancel (blocker_dvd hj))))
  let steps : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}
  let target : ℕ × (ℤ × ℤ) → ℤ × ℤ := fun (j, d) => ((pos j).1 + d.1, (pos j).2 + d.2)
  let neighborhood := (blockers ×ˢ steps).image target
  have card_large : large.card ≤ neighborhood.card := by
    apply Finset.card_le_card_of_injOn pos _ hpos.injOn
    intro i hi
    have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have him := (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [b_zero] at him
      omega
    have blocked : ∃ j < i, Adj (pos j) (pos i) ∧ p ∣ b j := by
      by_contra! hunblocked
      have heligible : m ∈ eligible i := by
        refine ⟨by omega, ?_, ?_⟩
        · intro hmem
          obtain ⟨j, hji, hj⟩ := occurs_lt hmem
          exact missing (hji.trans hiN) hj
        · intro j hji hadj
          rw [tab_getD_eq_label hji]
          apply Nat.Coprime.pow_left
          exact hp.coprime_iff_not_dvd.mpr (hunblocked j hji hadj)
      exact missing hiN (le_antisymm ((label_isLeast hi0).2 heligible) him)
    obtain ⟨j, hji, hAdj, hjp⟩ := blocked
    let d := ((pos i).1 - (pos j).1, (pos i).2 - (pos j).2)
    have hd : d ∈ steps := by
      simpa [Adj, d, steps] using hAdj
    apply Finset.mem_image.mpr
    refine ⟨(j, d), Finset.mem_product.mpr ⟨?_, hd⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hji.trans hiN), hjp⟩
    · apply Prod.ext <;> dsimp [target, d] <;> omega
  have steps_card : steps.card = 6 := by decide
  have card_neighborhood : neighborhood.card ≤ blockers.card * 6 := by
    calc
      neighborhood.card ≤ (blockers ×ˢ steps).card := Finset.card_image_le
      _ = blockers.card * 6 := by rw [Finset.card_product, steps_card]
  have card_all : small.card + large.card = N := by
    simpa [small, large, not_lt] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => b i < m)
  omega

#print axioms OMA.prime_power_occurs_by

namespace OMA.A397826

noncomputable def earlierNeighbors (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range i).filter (fun j => Adj (pos j) (pos i))

lemma mem_earlierNeighbors {i j : ℕ} :
    j ∈ earlierNeighbors i ↔ j < i ∧ Adj (pos j) (pos i) := by
  classical
  simp [earlierNeighbors]

private lemma card_earlierNeighbors_le_six (hpos : Function.Injective pos) (i : ℕ) :
    (earlierNeighbors i).card ≤ 6 := by
  let directions : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
  let delta := fun j : ℕ => ((pos i).1 - (pos j).1, (pos i).2 - (pos j).2)
  have hcard : directions.toFinset.card = 6 := by decide
  rw [← hcard]
  apply Finset.card_le_card_of_injOn delta
  · intro j hj
    change delta j ∈ directions.toFinset
    rw [List.mem_toFinset]
    exact (mem_earlierNeighbors.mp hj).2
  · intro j _ k _ h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    dsimp [delta] at hfst hsnd
    exact hpos (Prod.ext (by omega) (by omega))

/-- Every finite set of exceptional primes below the label threshold divides the product
of the same earlier-neighbor labels. -/
lemma exceptional_prime_product_dvd_of_witnesses {i p : ℕ} (hp : p.Prime)
    (hpi : p ∣ b i) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ∃ a c : ℕ,
      0 < a ∧ 0 < c ∧ p ^ a * q ^ c ≤ b i ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    (∏ q ∈ S, q) ∣ ∏ j ∈ earlierNeighbors i, b j := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro q hq r hr hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS q hq).1 (hS r hr).1).mpr hne)
  · intro q hq
    obtain ⟨hprime, a, c, ha, hc, hlarge, hmiss⟩ := hS q hq
    have hblock : ∃ j < i, Adj (pos j) (pos i) ∧ q ∣ b j := by
      by_contra! hfree
      obtain ⟨j, _, hj⟩ := OMA.two_prime_power_occurs_by hp hprime ha hc hlarge hpi hfree
      exact hmiss j hj
    obtain ⟨j, hji, hadj, hdvd⟩ := hblock
    exact hdvd.trans (Finset.dvd_prod_of_mem b (mem_earlierNeighbors.mpr ⟨hji, hadj⟩))

lemma exceptional_prime_product_dvd {i p a c : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : 0 < c)
    (hpi : p ∣ b i) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ p ^ a * q ^ c ≤ b i ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    (∏ q ∈ S, q) ∣ ∏ j ∈ earlierNeighbors i, b j := by
  apply exceptional_prime_product_dvd_of_witnesses hp hpi S
  intro q hq
  obtain ⟨hprime, hlarge, hmiss⟩ := hS q hq
  exact ⟨hprime, a, c, ha, hc, hlarge, hmiss⟩

private lemma exceptional_prime_product_le_of_label_bound
    {i p B degree : ℕ} (hp : p.Prime) (hpi : p ∣ b i)
    (hB : 0 < B) (hlabels : ∀ j < i, b j ≤ B) (hdegree : (earlierNeighbors i).card ≤ degree)
    (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ∃ a c : ℕ,
      0 < a ∧ 0 < c ∧ p ^ a * q ^ c ≤ b i ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    (∏ q ∈ S, q) ≤ B ^ degree := by
  have hpositive : 0 < ∏ j ∈ earlierNeighbors i, b j := by
    apply Finset.prod_pos
    intro j _
    have := two_le_label j
    omega
  calc
    (∏ q ∈ S, q) ≤ ∏ j ∈ earlierNeighbors i, b j :=
      Nat.le_of_dvd hpositive (exceptional_prime_product_dvd_of_witnesses hp hpi S hS)
    _ ≤ ∏ _j ∈ earlierNeighbors i, B := by
      apply Finset.prod_le_prod'
      intro j hj
      exact hlabels j (mem_earlierNeighbors.mp hj).1
    _ = B ^ (earlierNeighbors i).card := by simp
    _ ≤ B ^ degree := Nat.pow_le_pow_right hB hdegree

private lemma prime_power_witness_for_threshold (hpos : Function.Injective pos)
    {p T : ℕ} (hp : p.Prime) (hT : 1 < T) :
    ∃ i : ℕ, i + 1 ≤ 8 * (p * T) ∧ p ∣ b i ∧ T ≤ b i := by
  let e := Nat.clog p T
  let M := p ^ e
  have he : 0 < e := Nat.clog_pos hp.one_lt hT
  have hTM : T ≤ M := Nat.le_pow_clog hp.one_lt T
  have hMC : M ≤ p * T := by
    have hpred := Nat.pow_pred_clog_lt_self hp.one_lt hT
    calc
      M = p ^ (e - 1) * p := by
        change p ^ e = p ^ (e - 1) * p
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
      _ ≤ T * p := Nat.mul_le_mul_right _ hpred.le
      _ = p * T := Nat.mul_comm T p
  obtain ⟨i, hi, hib⟩ := OMA.prime_power_occurs_by hpos p e hp he
  have hquot : M / p ≤ M := Nat.div_le_self _ _
  change i ≤ (M - 2) + 6 * (M / p - 1) at hi
  have hindex : i + 1 ≤ 8 * (p * T) := by omega
  have hpi : p ∣ b i := hib.symm ▸ dvd_pow_self p he.ne'
  exact ⟨i, hindex, hpi, hib.symm ▸ hTM⟩

private lemma mixed_power_threshold {p a c X : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hX : 2 ≤ X) : 1 < p ^ a * X ^ c := by
  have hXpos : 0 < X := by omega
  have hXpow : 1 ≤ X ^ c := pow_pos hXpos c
  exact (two_le_prime_pow hp ha).trans (by simpa using Nat.mul_le_mul_left (p ^ a) hXpow)

/-- A polynomial bound on the product of exceptional primes through any threshold. -/
lemma exceptional_prime_product_le (hpos : Function.Injective pos)
    {p a c X : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : 0 < c) (hX : 2 ≤ X) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≤ X ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    (∏ q ∈ S, q) ≤ (512 * (p ^ (a + 1) * X ^ c) ^ 2) ^ 6 := by
  let C := p ^ (a + 1) * X ^ c
  have hC : p * (p ^ a * X ^ c) = C := by dsimp [C]; rw [pow_succ]; ring
  obtain ⟨i, hindex, hpi, hlarge⟩ :=
    prime_power_witness_for_threshold hpos hp (mixed_power_threshold (c := c) hp ha hX)
  rw [hC] at hindex
  calc
    (∏ q ∈ S, q) ≤ (8 * (i + 1) ^ 2) ^ 6 := by
      refine exceptional_prime_product_le_of_label_bound hp hpi (by positivity) ?_
        (card_earlierNeighbors_le_six hpos i) S ?_
      · intro j hj
        exact (label_le_quadratic j).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      · intro q hq
        obtain ⟨hqprime, hqX, hmiss⟩ := hS q hq
        exact ⟨hqprime, a, c, ha, hc,
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqX _)).trans hlarge, hmiss⟩
    _ ≤ (8 * (8 * C) ^ 2) ^ 6 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hindex _)) _
    _ = (512 * (p ^ (a + 1) * X ^ c) ^ 2) ^ 6 := by dsimp [C]; ring

/-- A bound for the product of primes with any missing mixed power below a common threshold. -/
lemma exceptional_prime_product_before (hpos : Function.Injective pos)
    {degree : ℕ} (hdegree : ∀ i, (earlierNeighbors i).card ≤ degree)
    {p T : ℕ} (hp : p.Prime) (hT : 1 < T) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ∃ a c : ℕ,
      0 < a ∧ 0 < c ∧ p ^ a * q ^ c ≤ T ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    let C := p * T
    (∏ q ∈ S, q) ≤ (64 * C * (Nat.log 2 (8 * C) + 1)) ^ degree := by
  let C := p * T
  change (∏ q ∈ S, q) ≤ (64 * C * (Nat.log 2 (8 * C) + 1)) ^ degree
  obtain ⟨i, hindex, hpi, hlarge⟩ := prime_power_witness_for_threshold hpos hp hT
  have hC : 0 < C := Nat.mul_pos hp.pos (by omega)
  refine exceptional_prime_product_le_of_label_bound hp hpi (by positivity) ?_
    (hdegree i) S ?_
  · intro j hj
    have hjC : j + 1 ≤ 8 * C := by omega
    calc
      b j ≤ 8 * (j + 1) * (Nat.log 2 (j + 1) + 1) := label_le_logarithmic j
      _ ≤ 8 * (8 * C) * (Nat.log 2 (8 * C) + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hjC)
          (Nat.add_le_add_right (Nat.log_mono_right hjC) _)
      _ = 64 * C * (Nat.log 2 (8 * C) + 1) := by ring
  · intro q hq
    obtain ⟨hqprime, a, c, ha, hc, hqa, hmiss⟩ := hS q hq
    exact ⟨hqprime, a, c, ha, hc, hqa.trans hlarge, hmiss⟩

/-- The common-threshold bound specialized to a fixed pair of exponents. -/
lemma exceptional_prime_product_le_logarithmic (hpos : Function.Injective pos)
    {degree : ℕ} (hdegree : ∀ i, (earlierNeighbors i).card ≤ degree)
    {p a c X : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : 0 < c) (hX : 2 ≤ X) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≤ X ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    let C := p ^ (a + 1) * X ^ c
    (∏ q ∈ S, q) ≤ (64 * C * (Nat.log 2 (8 * C) + 1)) ^ degree := by
  have hC : p ^ (a + 1) * X ^ c = p * (p ^ a * X ^ c) := by rw [pow_succ]; ring
  dsimp only
  rw [hC]
  apply exceptional_prime_product_before hpos hdegree hp (mixed_power_threshold (c := c) hp ha hX) S
  intro q hq
  obtain ⟨hqprime, hqX, hmiss⟩ := hS q hq
  exact ⟨hqprime, a, c, ha, hc, Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqX _), hmiss⟩

end OMA.A397826

#print axioms OMA.A397826.exceptional_prime_product_dvd
#print axioms OMA.A397826.exceptional_prime_product_le
#print axioms OMA.A397826.exceptional_prime_product_le_logarithmic


namespace OMA.A397826

/-- An explicit first-occurrence bound in the declared A397826 spiral. -/
theorem prime_power_index_le {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∃ i ≤ (p ^ e - 2) + 6 * (p ^ e / p - 1), b i = p ^ e :=
  OMA.prime_power_occurs_by pos_injective p e hp he

/-- If all mixed powers in the hypotheses are missing, their distinct prime
bases have a polynomially bounded product. -/
theorem bounded_exceptional_product {p a c X : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : 0 < c)
    (hX : 2 ≤ X) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≤ X ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    (∏ q ∈ S, q) ≤ (512 * (p ^ (a + 1) * X ^ c) ^ 2) ^ 6 :=
  exceptional_prime_product_le pos_injective hp ha hc hX S hS

/-- An explicit bound with a cubic power from the exact predecessor count. -/
theorem logarithmic_exceptional_product {p a c X : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : 0 < c)
    (hX : 2 ≤ X) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≤ X ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    let C := p ^ (a + 1) * X ^ c
    (∏ q ∈ S, q) ≤ (64 * C * (Nat.log 2 (8 * C) + 1)) ^ 3 :=
  exceptional_prime_product_le_logarithmic pos_injective
    (fun i => card_earlier_neighbors_le_three i (earlierNeighbors i)
      (fun _ hj => mem_earlierNeighbors.mp hj)) hp ha hc hX S hS

/-- Every finite set of primes having a missing mixed power below a common threshold
has a single cubic product bound, even when the exponents vary across the set. -/
theorem exceptional_product_before {p T : ℕ} (hp : p.Prime) (hT : 1 < T) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ∃ a c : ℕ,
      0 < a ∧ 0 < c ∧ p ^ a * q ^ c ≤ T ∧ ∀ j, b j ≠ p ^ a * q ^ c) :
    let C := p * T
    (∏ q ∈ S, q) ≤ (64 * C * (Nat.log 2 (8 * C) + 1)) ^ 3 :=
  exceptional_prime_product_before pos_injective
    (fun i => card_earlier_neighbors_le_three i (earlierNeighbors i)
      (fun _ hj => mem_earlierNeighbors.mp hj)) hp hT S hS

end OMA.A397826

#print axioms OMA.A397826.exceptional_product_before
#print axioms OMA.A397826.prime_power_index_le
#print axioms OMA.A397826.bounded_exceptional_product
#print axioms OMA.A397826.logarithmic_exceptional_product


namespace OMA.A397826

/-- A positive integer bounded by `2^K` omits some prime below any cutoff
having more than `K` primes. -/
lemma exists_prime_le_not_dvd_of_power_bound {B n K : ℕ} (hB : K < B.primesLE.card)
    (hn : 0 < n) (hD : n ≤ 2 ^ K) : ∃ q ≤ B, q.Prime ∧ ¬ q ∣ n := by
  by_contra habsent
  have hdiv : (∏ q ∈ B.primesLE, q) ∣ n := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro q hq r hr hne
      have hqPrime := (Nat.mem_primesLE.mp hq).2
      have hrPrime := (Nat.mem_primesLE.mp hr).2
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hqPrime hrPrime).mpr hne)
    · intro q hq
      obtain ⟨hqB, hqPrime⟩ := Nat.mem_primesLE.mp hq
      by_contra hqNotDvd
      exact habsent ⟨q, hqB, hqPrime, hqNotDvd⟩
  have hLower : 2 ^ B.primesLE.card ≤ ∏ q ∈ B.primesLE, q := by
    calc
      2 ^ B.primesLE.card = ∏ _q ∈ B.primesLE, 2 := by simp
      _ ≤ ∏ q ∈ B.primesLE, q := by
        apply Finset.prod_le_prod'
        intro q hq
        exact (Nat.mem_primesLE.mp hq).2.two_le
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hB).not_ge
    (hLower.trans ((Nat.le_of_dvd hn hdiv).trans hD))

/-- Explicit prime supply for the distinct prime-factor growth construction. -/
lemma many_primes_for_distinct_factor_growth (r : ℕ) :
    let t := 32 * (r + 1)
    let E := (r + 1) * t + 1
    36 + 8 * E < (2 ^ t).primesLE.card := by
  let t := 32 * (r + 1)
  let E := (r + 1) * t + 1
  let K := 36 + 8 * E
  change K < (2 ^ t).primesLE.card
  have hK : K + 1 ≤ 512 * (r + 1) ^ 2 := by
    dsimp [K, E, t]
    nlinarith
  have hR : r + 1 ≤ 2 ^ r := succ_le_two_pow r
  have hForm : (512 : ℕ) * (2 ^ r) ^ 2 = 2 ^ (9 + r * 2) := by
    rw [pow_add, pow_mul]
    rfl
  have hbound : 8 * (K + 1) ^ 2 ≤ 2 ^ t := by
    calc
      8 * (K + 1) ^ 2 ≤ 8 * (512 * (r + 1) ^ 2) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)
      _ ≤ 8 * (512 * (2 ^ r) ^ 2) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _)) _)
      _ = 2 ^ (3 + (9 + r * 2) * 2) := by
        calc
          8 * (512 * (2 ^ r) ^ 2) ^ 2 = (2 : ℕ) ^ 3 * (2 ^ (9 + r * 2)) ^ 2 :=
            congrArg (fun x : ℕ => 8 * x ^ 2) hForm
          _ = 2 ^ (3 + (9 + r * 2) * 2) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ t := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp [t]
        omega
  exact (many_primes_le_quadratic K).trans_le
    (Finset.card_le_card (Nat.primesLE_mono hbound))

end OMA.A397826

#print axioms OMA.A397826.exists_prime_le_not_dvd_of_power_bound
#print axioms OMA.A397826.many_primes_for_distinct_factor_growth

namespace OMA.A397826

private lemma occurs_by_of_prime_support_extension {i m q : ℕ} (hm : 2 ≤ m)
    (hle : m ≤ b i)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ b i ∨ p = q)
    (hfree : ∀ j < i, Adj (pos j) (pos i) → ¬ q ∣ b j) :
    ∃ j ≤ i, b j = m := by
  by_cases hm2 : m = 2
  · exact ⟨0, Nat.zero_le _, b_zero.trans hm2.symm⟩
  have hi : i ≠ 0 := by
    rintro rfl
    rw [b_zero] at hle
    omega
  by_cases hmem : m ∈ tab i
  · obtain ⟨j, hj, hjm⟩ := occurs_lt hmem
    exact ⟨j, hj.le, hjm⟩
  have hleast := label_isLeast hi
  have heligible : m ∈ eligible i := by
    refine ⟨by omega, hmem, ?_⟩
    intro j hj hadj
    rw [tab_getD_eq_label hj]
    by_contra hcop
    obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    rcases hs p hp hpm with hpi | rfl
    · have hvalid := hleast.1.2.2 j hj hadj
      rw [tab_getD_eq_label hj] at hvalid
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpi, hpj⟩) hvalid
    · exact hfree j hj hadj hpj
  exact ⟨i, le_rfl, le_antisymm (hleast.2 heligible) hle⟩

private lemma occurrences_extend_support {i e t q : ℕ} {S : Finset ℕ}
    (he : 0 < e) (hq : q.Prime) (hqS : q ∉ S) (hqt : q ≤ 2 ^ t)
    (hS : ∀ r ∈ S, r.Prime) (hlabel : b i = 2 ^ (e + t) * ∏ r ∈ S, r)
    (hfree : ∀ j < i, Adj (pos j) (pos i) → ¬ q ∣ b j) :
    ∃ j ≤ i, b j = 2 ^ e * ∏ r ∈ insert q S, r := by
  let base := 2 ^ e * ∏ r ∈ S, r
  have hc : b i = base * 2 ^ t := by rw [hlabel, pow_add]; dsimp [base]; ring
  have hprod_pos : 0 < ∏ r ∈ S, r := Finset.prod_pos fun r hr => (hS r hr).pos
  have hbase : 2 ≤ base := by
    have hpow : 2 ≤ 2 ^ e := two_le_prime_pow Nat.prime_two he
    exact hpow.trans (by dsimp [base]; simpa using Nat.mul_le_mul_left (2 ^ e) hprod_pos)
  have hmin : 2 ≤ base * q :=
    hbase.trans (by simpa using Nat.mul_le_mul_left base hq.pos)
  have hle : base * q ≤ b i := hc ▸ Nat.mul_le_mul_left base hqt
  rw [Finset.prod_insert hqS]
  have htarget : 2 ^ e * (q * ∏ r ∈ S, r) = base * q := by dsimp [base]; ring
  rw [htarget]
  apply occurs_by_of_prime_support_extension hmin hle _ hfree
  intro r hr hrm
  rcases hr.dvd_mul.mp hrm with hrd | hrq
  · exact Or.inl (hrd.trans (hc.symm ▸ Nat.dvd_mul_right base _))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq)

private lemma prefix_label_power_bound {E j : ℕ} (hj : j ≤ 4 * (2 : ℕ) ^ E) :
    b j ≤ 2 ^ (2 * E + 9) := by
  let M := (2 : ℕ) ^ E
  have hM : 0 < M := by dsimp [M]; positivity
  have hindex : j + 1 ≤ 8 * M := by omega
  calc
    b j ≤ 8 * (j + 1) ^ 2 := label_le_quadratic j
    _ ≤ 8 * (8 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hindex _)
    _ = 2 ^ (9 : ℕ) * ((2 : ℕ) ^ E) ^ 2 := by dsimp [M]; ring
    _ = 2 ^ (2 * E + 9) := by rw [← pow_mul, ← pow_add]; congr 1; omega

private lemma blocker_product_power_bound {E i : ℕ} (hi : i ≤ 4 * (2 : ℕ) ^ E) :
    (∏ j ∈ earlierNeighbors i, b j) * b i ≤ 2 ^ (36 + 8 * E) := by
  let B := (2 : ℕ) ^ (2 * E + 9)
  have hB : 0 < B := by dsimp [B]; positivity
  have hcard := card_earlier_neighbors_le_three i (earlierNeighbors i)
    (fun _ hj => mem_earlierNeighbors.mp hj)
  have hprod : (∏ j ∈ earlierNeighbors i, b j) ≤ B ^ 3 := by
    calc
      (∏ j ∈ earlierNeighbors i, b j) ≤ ∏ _j ∈ earlierNeighbors i, B := by
        apply Finset.prod_le_prod'
        intro j hj
        exact prefix_label_power_bound ((mem_earlierNeighbors.mp hj).1.le.trans hi)
      _ = B ^ (earlierNeighbors i).card := by simp
      _ ≤ B ^ 3 := Nat.pow_le_pow_right hB hcard
  calc
    (∏ j ∈ earlierNeighbors i, b j) * b i ≤ B ^ 3 * B :=
      Nat.mul_le_mul hprod (prefix_label_power_bound hi)
    _ = B ^ 4 := (pow_succ B 3).symm
    _ = 2 ^ (36 + 8 * E) := by dsimp [B]; rw [← pow_mul]; congr 1; omega

end OMA.A397826

namespace OMA.A397826

/-- Every sufficient pool of small primes allows repeated support extension starting
from an occurrence of `2^E`. -/
theorem many_prime_factors_by {r E t : ℕ} (hreserve : r * t < E)
    (hcount : 36 + 8 * E < ((2 : ℕ) ^ t).primesLE.card) :
    ∃ i ≤ 4 * (2 : ℕ) ^ E, r + 1 ≤ (b i).primeFactors.card := by
  have hE : 0 < E := by omega
  obtain ⟨i0, hi0, hi0eq⟩ := prime_power_index_le Nat.prime_two hE
  let M := (2 : ℕ) ^ E
  have hi0_bound : i0 ≤ 4 * M := by
    change i0 ≤ (M - 2) + 6 * (M / 2 - 1) at hi0
    have hdiv := Nat.div_mul_le_self M 2
    omega
  have construct : ∀ k ≤ r, ∃ i ≤ i0, ∃ S : Finset ℕ,
      (∀ q ∈ S, q.Prime) ∧ 2 ∉ S ∧ S.card = k ∧
      b i = 2 ^ (E - k * t) * ∏ q ∈ S, q := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨i0, le_rfl, ∅, by simp, by simp, by simp, ?_⟩
      simpa using hi0eq
    | succ k ih =>
      intro hk
      obtain ⟨i, hii0, S, hS, hS2, hScard, hlabel⟩ := ih (by omega)
      let D := (∏ j ∈ earlierNeighbors i, b j) * b i
      have hDpos : 0 < D := by
        apply Nat.mul_pos
        · apply Finset.prod_pos
          intro j _
          have := two_le_label j
          omega
        · have := two_le_label i
          omega
      have hD : D ≤ 2 ^ (36 + 8 * E) := blocker_product_power_bound (hii0.trans hi0_bound)
      obtain ⟨q, hqt, hq, havoid⟩ := exists_prime_le_not_dvd_of_power_bound hcount hDpos hD
      have hqbi : ¬ q ∣ b i := fun h => havoid (h.trans (Nat.dvd_mul_left _ _))
      have hqS : q ∉ S := by
        intro hqmem
        apply hqbi
        rw [hlabel]
        exact (Finset.dvd_prod_of_mem id hqmem).trans (Nat.dvd_mul_left _ _)
      have hq2 : q ≠ 2 := by
        intro heq
        apply hqbi
        rw [heq, hlabel]
        apply (dvd_pow_self 2 _).trans (Nat.dvd_mul_right _ _)
        have hkt := Nat.mul_le_mul_right t (show k ≤ r by omega)
        omega
      have hfree : ∀ j < i, Adj (pos j) (pos i) → ¬ q ∣ b j := by
        intro j hj hadj hdvd
        apply havoid
        exact (hdvd.trans (Finset.dvd_prod_of_mem b
          (mem_earlierNeighbors.mpr ⟨hj, hadj⟩))).trans (Nat.dvd_mul_right _ _)
      have hnext_mul := Nat.mul_le_mul_right t hk
      have hnext : 0 < E - (k + 1) * t := by omega
      have hsplit : E - k * t = (E - (k + 1) * t) + t := by
        have hsum : k * t + t ≤ r * t := by
          simpa only [Nat.succ_mul] using hnext_mul
        rw [Nat.add_mul, one_mul]
        omega
      rw [hsplit] at hlabel
      obtain ⟨j, hji, hjlabel⟩ := occurrences_extend_support hnext hq hqS hqt hS hlabel hfree
      refine ⟨j, hji.trans hii0, insert q S, ?_, ?_, ?_, hjlabel⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hq
        · exact hS p hp
      · simp [hq2.symm, hS2]
      · rw [Finset.card_insert_of_notMem hqS, hScard]
  obtain ⟨i, hii0, S, hS, hS2, hScard, hlabel⟩ := construct r le_rfl
  have hbi : b i ≠ 0 := by have := two_le_label i; omega
  have hsubset : insert 2 S ⊆ (b i).primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors_of_ne_zero hbi]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · refine ⟨Nat.prime_two, ?_⟩
      rw [hlabel]
      exact (dvd_pow_self 2 (by omega : E - r * t ≠ 0)).trans (Nat.dvd_mul_right _ _)
    · refine ⟨hS q hq, ?_⟩
      rw [hlabel]
      exact (Finset.dvd_prod_of_mem id hq).trans (Nat.dvd_mul_left _ _)
  refine ⟨i, hii0.trans hi0_bound, ?_⟩
  calc
    r + 1 = (insert 2 S).card := by rw [Finset.card_insert_of_notMem hS2, hScard]
    _ ≤ (b i).primeFactors.card := Finset.card_le_card hsubset

/-- Every prescribed number of distinct prime factors has an explicit prefix witness. -/
theorem arbitrarily_many_prime_factors (r : ℕ) :
    ∃ i ≤ 4 * (2 : ℕ) ^ (32 * (r + 1) ^ 2 + 1), r + 1 ≤ (b i).primeFactors.card := by
  let t := 32 * (r + 1)
  let E := (r + 1) * t + 1
  have hr : r * t < E := by dsimp [E]; rw [Nat.add_mul, one_mul]; omega
  have hcount : 36 + 8 * E < ((2 : ℕ) ^ t).primesLE.card :=
    many_primes_for_distinct_factor_growth r
  have hE : E = 32 * (r + 1) ^ 2 + 1 := by dsimp [E, t]; ring
  obtain ⟨i, hi, hcard⟩ := many_prime_factors_by hr hcount
  exact ⟨i, hE ▸ hi, hcard⟩

private lemma factorial_card_le_prod_of_positive (S : Finset ℕ) :
    (∀ p ∈ S, 0 < p) → S.card.factorial ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlarge ih =>
    intro hpositive
    have hnot : p ∉ S := fun hp => (hlarge p hp).false
    have hsubset : insert p S ⊆ Finset.Icc 1 p := by
      intro q hq
      refine Finset.mem_Icc.mpr ⟨hpositive q hq, ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact le_rfl
      · exact (hlarge q hq').le
    have hcard : S.card + 1 ≤ p := by
      simpa [Finset.card_insert_of_notMem hnot] using (Finset.card_le_card hsubset)
    rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot, Nat.factorial_succ]
    exact Nat.mul_le_mul hcard (ih fun q hq => hpositive q (Finset.mem_insert_of_mem hq))

/-- The factorial of the number of distinct prime divisors is at most the label. -/
theorem factorial_prime_factor_count_le_label (i : ℕ) : (b i).primeFactors.card.factorial ≤ b i := by
  have hlabel : 0 < b i := by have := two_le_label i; omega
  exact (factorial_card_le_prod_of_positive _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)).trans
    (Nat.le_of_dvd hlabel (Nat.prod_primeFactors_dvd _))

end OMA.A397826

#print axioms OMA.A397826.many_prime_factors_by
#print axioms OMA.A397826.arbitrarily_many_prime_factors
#print axioms OMA.A397826.factorial_prime_factor_count_le_label
