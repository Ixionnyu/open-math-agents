import Mathlib

/-!
# A363938: Every positive integer occurs in the coprime hexagonal spiral

Source: https://oeis.org/A363938 (Carole Dubois, conjecture by Scott R. Shannon)
Credit: @Alienchisel

The central cell contains 1. Each subsequent cell of the hexagonal spiral
takes the least unused positive integer coprime to every already filled
adjacent cell. Indices below start at zero.
-/

namespace OMA.S_oeis_a363938

/-- One step on the spiral in axial coordinates for the hexagonal grid. -/
def nextPosition (x y : ℤ) : ℤ × ℤ :=
  if 0 < x ∧ -x < y ∧ y < 0 then (x, y + 1)
  else if 0 < x ∧ 0 ≤ y then (x - 1, y + 1)
  else if x ≤ 0 ∧ 0 < x + y then (x - 1, y)
  else if x < 0 ∧ 0 < y then (x, y - 1)
  else if x < 0 then (x + 1, y - 1)
  else (x + 1, y)

/-- The lattice position of a cell at a zero-based index. -/
def position : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let (x, y) := position n
    nextPosition x y

/-- The six neighbors differ by one axial step. -/
def Adjacent (u v : ℤ × ℤ) : Prop :=
  let dx := u.1 - v.1
  let dy := u.2 - v.2
  (dx = 0 ∧ dy.natAbs = 1) ∨ (dy = 0 ∧ dx.natAbs = 1) ∨
    (dx + dy = 0 ∧ dx.natAbs = 1)

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  0 < v ∧ (∀ j < n, a j ≠ v) ∧
    ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

end OMA.S_oeis_a363938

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


end OMA.S_oeis_a397826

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
open OMA.S_oeis_a363938 (nextPosition)

set_option maxHeartbeats 1500000 in
private lemma next_within_side (s : Fin 6) {r j : ℤ} (hj : 0 ≤ j) (hj' : j + 1 < r) :
    nextPosition (ringCell r s j).1 (ringCell r s j).2 = ringCell r s (j + 1) := by
  fin_cases s
  case «5» =>
    change nextPosition (1 + j) (-r) = (1 + (j + 1), -r)
    have hfirst : ¬ (0 < 1 + j ∧ -(1 + j) < -r ∧ -r < 0) := by omega
    have hsecond : ¬ (0 < 1 + j ∧ 0 ≤ -r) := by omega
    have hthird : ¬ (1 + j ≤ 0 ∧ 0 < 1 + j + -r) := by omega
    have hfourth : ¬ (1 + j < 0 ∧ 0 < -r) := by omega
    have hfifth : ¬ 1 + j < 0 := by omega
    simp only [nextPosition, if_neg hfirst, if_neg hsecond, if_neg hthird,
      if_neg hfourth, if_neg hfifth]
    rw [add_assoc]
  all_goals
    simp [ringCell, nextPosition, Prod.ext_iff] <;> (try split_ifs) <;> simp_all <;> omega

set_option maxHeartbeats 1500000 in
private lemma next_between_sides (s : Fin 5) {r : ℤ} (hr : 0 < r) :
    nextPosition (ringCell r s.castSucc (r - 1)).1 (ringCell r s.castSucc (r - 1)).2 =
      ringCell r s.succ 0 := by
  fin_cases s <;> simp [ringCell, nextPosition, Prod.ext_iff] <;>
    (try split_ifs) <;> simp_all <;> omega

private lemma next_between_rings {r : ℤ} (hr : 0 < r) :
    nextPosition (ringCell r 5 (r - 1)).1 (ringCell r 5 (r - 1)).2 =
      ringCell (r + 1) 0 0 := by
  have hlast : ringCell r 5 (r - 1) = (r, -r) := by
    simp [ringCell]
  have hstart : ringCell (r + 1) 0 0 = (r + 1, -r) := by
    simp [ringCell]
  rw [hlast, hstart]
  simp [nextPosition, hr, show ¬ r ≤ 0 by omega, show ¬ r < 0 by omega]

lemma nextPosition_eq_pos_succ (n : ℕ) :
    nextPosition (pos n).1 (pos n).2 = pos (n + 1) := by
  by_cases hn0 : n = 0
  · subst n
    decide
  obtain ⟨k, s, j, hn⟩ := ring_index (Nat.pos_of_ne_zero hn0)
  have hpos : pos n = ringCell (k + 1 : ℤ) s j.val := by rw [hn, pos_ring_cell]
  rw [hpos]
  by_cases hj : j.val + 1 < k + 1
  · let step : Fin (k + 1) := ⟨j.val + 1, hj⟩
    have hindex : n + 1 = (moves k).length + s.val * (k + 1) + step.val := by
      dsimp [step]
      omega
    rw [hindex, pos_ring_cell]
    have hj' : (j.val : ℤ) + 1 < (k : ℤ) + 1 := by exact_mod_cast hj
    have hstep : (step.val : ℤ) = (j.val : ℤ) + 1 := by simp [step]
    rw [hstep]
    exact next_within_side s (by positivity) hj'
  have hjk : j.val = k := by have := j.isLt; omega
  by_cases hs : s.val + 1 < 6
  · let previous : Fin 5 := ⟨s.val, by omega⟩
    let start : Fin (k + 1) := ⟨0, by omega⟩
    have hindex : n + 1 = (moves k).length + previous.succ.val * (k + 1) + start.val := by
      change n + 1 = (moves k).length + (s.val + 1) * (k + 1) + 0
      rw [Nat.add_mul, one_mul]
      omega
    rw [hindex, pos_ring_cell, hjk]
    change nextPosition (ringCell (k + 1 : ℤ) previous.castSucc k).1
      (ringCell (k + 1 : ℤ) previous.castSucc k).2 = ringCell (k + 1 : ℤ) previous.succ 0
    have hcast : ((k : ℤ) + 1) - 1 = (k : ℤ) := by omega
    simpa only [hcast] using next_between_sides previous (by positivity : 0 < (k : ℤ) + 1)
  have hs5 : s = 5 := Fin.ext (by have := s.isLt; omega)
  rw [hs5, hjk]
  let start : Fin (k + 2) := ⟨0, by omega⟩
  have hindex : n + 1 = (moves (k + 1)).length + (0 : Fin 6).val * (k + 2) + start.val := by
    rw [moves_succ, List.length_append, ring_length]
    simp [start]
    rw [hs5, hjk] at hn
    norm_num at hn
    omega
  rw [hindex, pos_ring_cell]
  have hcast : ((k : ℤ) + 1) - 1 = (k : ℤ) := by omega
  simpa only [Nat.cast_add, Nat.cast_one, hcast, show start.val = 0 by rfl, Nat.cast_zero] using
    next_between_rings (by positivity : 0 < (k : ℤ) + 1)

/-- The two independently encoded hex spirals enumerate the same cells in the same order. -/
theorem a363938_position_eq (n : ℕ) : OMA.S_oeis_a363938.position n = pos n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nextPosition (OMA.S_oeis_a363938.position n).1
      (OMA.S_oeis_a363938.position n).2 = pos (n + 1)
    rw [ih, nextPosition_eq_pos_succ]

private lemma int_eq_or_neg_of_natAbs_one {z : ℤ} (hz : z.natAbs = 1) : z = 1 ∨ z = -1 := by
  cases z with
  | ofNat n =>
    change n = 1 at hz
    subst n
    exact Or.inl rfl
  | negSucc n =>
    change n + 1 = 1 at hz
    have hn : n = 0 := by omega
    subst n
    exact Or.inr rfl

private lemma a363938_neighbor_is_axial {c d : ℤ × ℤ}
    (h : OMA.S_oeis_a363938.Adjacent c d) : Adj c d := by
  unfold OMA.S_oeis_a363938.Adjacent at h
  simp only [Adj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  obtain ⟨hd, ha⟩ | ⟨hd, ha⟩ | ⟨hd, ha⟩ := h <;>
    rcases int_eq_or_neg_of_natAbs_one ha with hs | hs <;> omega

lemma a363938_neighbors_le_six (j : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, OMA.S_oeis_a363938.Adjacent
      (OMA.S_oeis_a363938.position j) (OMA.S_oeis_a363938.position i)) :
    S.card ≤ 6 := by
  let directions : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
  let delta := fun i : ℕ => ((pos i).1 - (pos j).1, (pos i).2 - (pos j).2)
  have hcard : directions.toFinset.card = 6 := by decide
  rw [← hcard]
  apply Finset.card_le_card_of_injOn delta
  · intro i hi
    change delta i ∈ directions.toFinset
    rw [List.mem_toFinset]
    have hadj := h i hi
    rw [a363938_position_eq, a363938_position_eq] at hadj
    exact a363938_neighbor_is_axial hadj
  · intro i _ k _ heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    dsimp [delta] at hx hy
    exact pos_injective (Prod.ext (by omega) (by omega))

private lemma a363938_adjacent_symm {c d : ℤ × ℤ}
    (h : OMA.S_oeis_a363938.Adjacent c d) : OMA.S_oeis_a363938.Adjacent d c := by
  unfold OMA.S_oeis_a363938.Adjacent at h ⊢
  have hx : d.1 - c.1 = -(c.1 - d.1) := by omega
  have hy : d.2 - c.2 = -(c.2 - d.2) := by omega
  simp only [hx, hy, Int.natAbs_neg]
  obtain ⟨hd, ha⟩ | ⟨hd, ha⟩ | ⟨hd, ha⟩ := h
  · exact Or.inl ⟨by omega, ha⟩
  · exact Or.inr (Or.inl ⟨by omega, ha⟩)
  · exact Or.inr (Or.inr ⟨by omega, ha⟩)

private lemma a363938_adjacent_next (x y : ℤ) :
    OMA.S_oeis_a363938.Adjacent (x, y) (nextPosition x y) := by
  unfold nextPosition
  split_ifs <;>
    norm_num [OMA.S_oeis_a363938.Adjacent, show x - (x - 1) = 1 by omega,
      show x - (x + 1) = -1 by omega, show y - (y - 1) = 1 by omega,
      show y - (y + 1) = -1 by omega]

private lemma a363938_adjacent_succ (j : ℕ) :
    OMA.S_oeis_a363938.Adjacent (OMA.S_oeis_a363938.position j)
      (OMA.S_oeis_a363938.position (j + 1)) := by
  change OMA.S_oeis_a363938.Adjacent (OMA.S_oeis_a363938.position j)
    (nextPosition (OMA.S_oeis_a363938.position j).1 (OMA.S_oeis_a363938.position j).2)
  exact a363938_adjacent_next _ _

lemma a363938_later_neighbors_le_five (j : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, j < i ∧ 0 < j ∧ OMA.S_oeis_a363938.Adjacent
      (OMA.S_oeis_a363938.position j) (OMA.S_oeis_a363938.position i)) :
    S.card ≤ 5 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hj : 0 < j := (h i hi).2.1
  have hnot : j - 1 ∉ S := fun hs => by have := (h (j - 1) hs).1; omega
  have hsome : OMA.S_oeis_a363938.Adjacent (OMA.S_oeis_a363938.position j)
      (OMA.S_oeis_a363938.position (j - 1)) := by
    have hadj := a363938_adjacent_succ (j - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hadj
    exact a363938_adjacent_symm hadj
  have hbound := a363938_neighbors_le_six j (insert (j - 1) S) (fun k hk => by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hsome
    · exact (h k hk).2.2)
  rw [Finset.card_insert_of_notMem hnot] at hbound
  omega

#print axioms a363938_position_eq
#print axioms a363938_later_neighbors_le_five

end OMA.A397826


namespace OMA.GreedyCoprime

/-- Unused positive labels that are coprime to every earlier neighbor. -/
def eligible (adj : ℕ → ℕ → Prop) (b : ℕ → ℕ) (i : ℕ) : Set ℕ :=
  {v | 0 < v ∧ (∀ j < i, b j ≠ v) ∧
    ∀ j < i, adj j i → Nat.Coprime v (b j)}

/-- For a greedy coprime sequence starting at one, a bound on later neighbors
gives an explicit zero-based occurrence bound for each positive prime power. -/
theorem prime_power_occurs_by {adj : ℕ → ℕ → Prop} {b : ℕ → ℕ} {d : ℕ}
    (hzero : b 0 = 1) (hgreedy : ∀ i, 0 < i → IsLeast (eligible adj b i) (b i))
    (hdegree : ∀ j (S : Finset ℕ), (∀ i ∈ S, j < i ∧ adj j i) → S.card ≤ d)
    (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ∃ i ≤ (p ^ e - 1) + d * (p ^ e / p - 1), b i = p ^ e := by
  classical
  let m := p ^ e
  let bound := (m - 1) + d * (m / p - 1)
  let N := bound + 1
  change ∃ i ≤ bound, b i = m
  have hpm : p ∣ m := dvd_pow_self p he.ne'
  have hm : 2 ≤ m := hp.two_le.trans (Nat.le_of_dvd (pow_pos hp.pos _) hpm)
  have hbmin (i : ℕ) : 1 ≤ b i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hzero]
    · exact (hgreedy i hi).1.1
  have hbinj : Function.Injective b := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (((hgreedy j (Nat.zero_lt_of_lt hij)).1.2.1 i hij) h).elim
    · exact hij
    · exact (((hgreedy i (Nat.zero_lt_of_lt hij)).1.2.1 j hij) h.symm).elim
  by_contra habsent
  have missing {i : ℕ} (hi : i < N) : b i ≠ m :=
    fun h => habsent ⟨i, Nat.lt_succ_iff.mp hi, h⟩
  have eligible_of_unblocked {i : ℕ} (hi : i < N)
      (hfree : ∀ j < i, adj j i → ¬ p ∣ b j) : m ∈ eligible adj b i := by
    refine ⟨by omega, fun j hj => missing (hj.trans hi), ?_⟩
    intro j hj hadj
    exact (hp.coprime_iff_not_dvd.mpr (hfree j hj hadj)).pow_left _
  let small := (Finset.range N).filter (fun i => b i < m)
  let large := (Finset.range N).filter (fun i => m ≤ b i)
  let blockers := (Finset.range N).filter (fun j => p ∣ b j)
  have hblocker_dvd {j : ℕ} (hj : j ∈ blockers) : p ∣ b j :=
    (Finset.mem_filter.mp hj).2
  have hblocker_small {j : ℕ} (hj : j ∈ blockers) : b j < m := by
    have hjN := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    by_contra! hlarge
    have hjpos : 0 < j := by
      by_contra! hj0
      have h : j = 0 := by omega
      rw [h, hzero] at hlarge
      omega
    have hleast := hgreedy j hjpos
    have hfree (k : ℕ) (hk : k < j) (hadj : adj k j) : ¬ p ∣ b k := by
      intro hpk
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hblocker_dvd hj, hpk⟩)
        (hleast.1.2.2 k hk hadj)
    exact missing hjN (le_antisymm (hleast.2 (eligible_of_unblocked hjN hfree)) hlarge)
  have hcardSmall : small.card ≤ m - 1 := by
    rw [← Nat.card_Ico]
    apply Finset.card_le_card_of_injOn b _ hbinj.injOn
    intro i hi
    exact Finset.mem_Ico.mpr ⟨hbmin i, (Finset.mem_filter.mp hi).2⟩
  have hcardBlockers : blockers.card ≤ m / p - 1 := by
    rw [← Nat.card_Ico]
    apply Finset.card_le_card_of_injOn (fun i => b i / p)
    · intro i hi
      have hdiv := Nat.div_mul_cancel (hblocker_dvd hi)
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · by_contra! hzeroDiv
        rw [Nat.lt_one_iff.mp hzeroDiv, zero_mul] at hdiv
        have := hbmin i
        omega
      · apply Nat.lt_of_mul_lt_mul_right (a := p)
        rw [hdiv, Nat.div_mul_cancel hpm]
        exact hblocker_small hi
    · intro i hi j hj hij
      exact hbinj ((Nat.div_mul_cancel (hblocker_dvd hi)).symm.trans
        ((congrArg (· * p) hij).trans (Nat.div_mul_cancel (hblocker_dvd hj))))
  let later (j : ℕ) := (Finset.range N).filter (fun i => j < i ∧ adj j i)
  have hlargeSub : large ⊆ blockers.biUnion later := by
    intro i hi
    have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have him := (Finset.mem_filter.mp hi).2
    have hipos : 0 < i := by
      by_contra! hi0
      have h : i = 0 := by omega
      rw [h, hzero] at him
      omega
    have hblocked : ∃ j < i, adj j i ∧ p ∣ b j := by
      by_contra! hfree
      exact missing hiN (le_antisymm ((hgreedy i hipos).2 (eligible_of_unblocked hiN hfree)) him)
    obtain ⟨j, hji, hadj, hjp⟩ := hblocked
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hji.trans hiN), hjp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hji, hadj⟩⟩
  have hcardLarge : large.card ≤ (m / p - 1) * d := by
    calc
      large.card ≤ (blockers.biUnion later).card := Finset.card_le_card hlargeSub
      _ ≤ blockers.card * d :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun j _ =>
          hdegree j (later j) (fun i hi => (Finset.mem_filter.mp hi).2))
      _ ≤ (m / p - 1) * d := Nat.mul_le_mul_right _ hcardBlockers
  have hcardAll : small.card + large.card = N := by
    simpa [small, large, not_lt] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => b i < m)
  apply Nat.not_succ_le_self bound
  calc
    N = small.card + large.card := hcardAll.symm
    _ ≤ (m - 1) + (m / p - 1) * d := Nat.add_le_add hcardSmall hcardLarge
    _ = bound := by dsimp [bound]; rw [Nat.mul_comm]

#print axioms prime_power_occurs_by

end OMA.GreedyCoprime

namespace OMA.GreedyCoprime

private noncomputable def greedyLabel (adj : ℕ → ℕ → Prop) : ℕ → ℕ :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) fun i earlier =>
    if i = 0 then 1
    else sInf {v : ℕ | 0 < v ∧ (∀ j (hj : j < i), earlier j hj ≠ v) ∧
      ∀ j (hj : j < i), adj j i → Nat.Coprime v (earlier j hj)}

private theorem greedyLabel_eq (adj : ℕ → ℕ → Prop) (i : ℕ) :
    greedyLabel adj i = if i = 0 then 1 else sInf (eligible adj (greedyLabel adj) i) := by
  unfold greedyLabel
  rw [WellFounded.fix_eq]
  rfl

private theorem eligible_nonempty {adj : ℕ → ℕ → Prop} {b : ℕ → ℕ} {i : ℕ}
    (hpos : ∀ j < i, 0 < b j) : (eligible adj b i).Nonempty := by
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes ((Finset.range i).sup b + 1)
  have below {j : ℕ} (hj : j < i) : b j < p := by
    have hb : b j ≤ (Finset.range i).sup b := Finset.le_sup (Finset.mem_range.mpr hj)
    omega
  refine ⟨p, hp.pos, fun j hj => (below hj).ne, ?_⟩
  intro j hj _
  exact hp.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd (hpos j hj) h).not_gt (below hj)

/-- Every relation on the indices admits greedy coprime labels starting at one. -/
theorem exists_greedy_labeling (adj : ℕ → ℕ → Prop) :
    ∃ b : ℕ → ℕ, b 0 = 1 ∧ ∀ i > 0, IsLeast (eligible adj b i) (b i) := by
  have hpos (i : ℕ) : 0 < greedyLabel adj i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [greedyLabel_eq]
      split
      · decide
      · exact (isLeast_csInf (eligible_nonempty ih)).1.1
  refine ⟨greedyLabel adj, by simp [greedyLabel_eq], ?_⟩
  intro i hi
  rw [greedyLabel_eq, if_neg hi.ne']
  exact isLeast_csInf (eligible_nonempty (fun j _ => hpos j))

end OMA.GreedyCoprime

namespace OMA.A363938

open OMA.S_oeis_a363938

/-- Every greedy labeling of the exact hex spiral starting from one contains each
positive prime power within the stated zero-based index bound. -/
theorem prime_power_occurs_by {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ∃ i ≤ (p ^ e - 1) + 5 * (p ^ e / p - 1), a i = p ^ e := by
  let adj := fun j i => 0 < j ∧ Adjacent (position j) (position i)
  apply OMA.GreedyCoprime.prime_power_occurs_by (adj := adj)
    hzero
  · intro i hi
    have heq : OMA.GreedyCoprime.eligible adj a i = {v : ℕ | Eligible a i v} := by
      ext v
      constructor
      · intro ⟨hv, hunused, hcoprime⟩
        refine ⟨hv, hunused, ?_⟩
        intro j hj hadj
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · rw [hzero]
          exact Nat.coprime_one_right _
        · exact hcoprime j hj ⟨hj', hadj⟩
      · intro ⟨hv, hunused, hcoprime⟩
        exact ⟨hv, hunused, fun j hj hadj => hcoprime j hj hadj.2⟩
    rw [heq]
    exact hgreedy i hi
  · exact OMA.A397826.a363938_later_neighbors_le_five
  · exact hp
  · exact he

#print axioms prime_power_occurs_by

/-- The starting-at-one spiral has a greedy labeling and every positive prime power
appears within the explicit bound. -/
theorem exists_greedy_with_prime_power_bounds :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) ∧
      ∀ p e : ℕ, p.Prime → 0 < e →
        ∃ i ≤ (p ^ e - 1) + 5 * (p ^ e / p - 1), a i = p ^ e := by
  obtain ⟨a, hzero, hgreedy⟩ :=
    OMA.GreedyCoprime.exists_greedy_labeling (fun j i => Adjacent (position j) (position i))
  exact ⟨a, hzero, hgreedy, fun p e hp he => prime_power_occurs_by hzero hgreedy p e hp he⟩

#print axioms exists_greedy_with_prime_power_bounds

end OMA.A363938
