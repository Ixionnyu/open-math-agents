import Mathlib

namespace OMA.A397826.TreeCounterexample

/-- In the counterexample, cells are the integers `n ≥ 2` with `6 ∤ n`,
ordered increasingly. A nonroot cell has a single edge to an earlier cell. -/
def parent (n : ℕ) : ℕ :=
  if n % 6 = 1 then n - 3
  else if n % 6 = 2 then
    let k := n / 6
    if k % 2 = 1 then 3 * k else 3 * (k + 1)
  else n - 1

theorem parent_properties {n : ℕ} (hn : 3 ≤ n) (h6 : n % 6 ≠ 0) :
    2 ≤ parent n ∧ parent n < n ∧ parent n % 6 ≠ 0 ∧
      (2 ∣ parent n ∨ 3 ∣ parent n) ∧ Nat.Coprime n (parent n) := by
  by_cases h1 : n % 6 = 1
  · rw [parent, if_pos h1]
    refine ⟨by omega, by omega, by omega, Or.inl (Nat.dvd_iff_mod_eq_zero.mpr (by omega)), ?_⟩
    by_contra hC
    obtain ⟨p, hp, hpn, hpf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hC
    have hp3 := Nat.dvd_sub hpn hpf
    rw [show n - (n - 3) = 3 by omega] at hp3
    have hpEq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hp3
    have hm := Nat.mod_eq_zero_of_dvd (hpEq ▸ hpn : 3 ∣ n)
    omega
  by_cases h2 : n % 6 = 2
  · let k := n / 6
    let a := if k % 2 = 1 then k else k + 1
    have hnEq : n = 6 * k + 2 := by dsimp [k]; omega
    have hag : a % 2 = 1 := by dsimp [a]; split <;> omega
    have hal : a ≤ k + 1 := by dsimp [a]; split <;> omega
    have hparent : parent n = 3 * a := by
      simp [parent, h2, a, k, mul_ite]
    rw [hparent]
    refine ⟨by omega, by omega, by omega, Or.inr (dvd_mul_right 3 a), ?_⟩
    by_contra hC
    obtain ⟨p, hp, hpn, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hC
    have hd := dvd_mul_of_dvd_right hpa 2
    have hp2 : p ∣ 2 := by
      by_cases hk : k % 2 = 1
      · have ha : a = k := if_pos hk
        have hdiff := Nat.dvd_sub hpn hd
        rwa [show n - 2 * (3 * a) = 2 by omega] at hdiff
      · have ha : a = k + 1 := if_neg hk
        have hdiff := Nat.dvd_sub hd hpn
        rw [show 2 * (3 * a) - n = 4 by omega] at hdiff
        exact hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 2 from hdiff)
    have hpEq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    have hm := Nat.mod_eq_zero_of_dvd (hpEq ▸ hpa : 2 ∣ 3 * a)
    omega
  · rw [parent, if_neg h1, if_neg h2]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · by_cases hr : n % 6 = 4
      · exact Or.inr (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      · exact Or.inl (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    · have h := (Nat.coprime_add_self_left (m := 1) (n := n - 1)).mpr (Nat.coprime_one_left _)
      rwa [show 1 + (n - 1) = n by omega] at h

theorem child_possibilities {n v : ℕ} (hn : 3 ≤ n) (h6 : n % 6 ≠ 0) (h : parent n = v) :
    (v % 6 = 2 ∧ n = v + 1) ∨
    (v % 6 = 3 ∧ (n = v + 1 ∨ n = 2 * v + 2 ∨ n = 2 * v - 4)) ∨
    (v % 6 = 4 ∧ (n = v + 1 ∨ n = v + 3)) := by
  unfold parent at h
  split at h
  · omega
  · split at h
    · dsimp only at h
      split at h <;> omega
    · omega

theorem card_children_le_three (v : ℕ) (vertices : Finset ℕ)
    (h : ∀ n ∈ vertices, 3 ≤ n ∧ n % 6 ≠ 0 ∧ parent n = v) : vertices.card ≤ 3 := by
  have child {n : ℕ} (hn : n ∈ vertices) :=
    child_possibilities (h n hn).1 (h n hn).2.1 (h n hn).2.2
  by_cases h3 : v % 6 = 3
  · have hsub : vertices ⊆ {v + 1, 2 * v + 2, 2 * v - 4} := by
      intro n hn
      have hN := child hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  · have hsub : vertices ⊆ {v + 1, v + 3} := by
      intro n hn
      have hN := child hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by decide))

/-- If the earlier labels are exactly the earlier vertex numbers, the greedy
choice at this cell is its own number. -/
theorem greedy_label_isLeast {n : ℕ} (hn : 3 ≤ n) (h6 : n % 6 ≠ 0) :
    IsLeast {m : ℕ | 2 < m ∧ ¬ (m < n ∧ m % 6 ≠ 0) ∧ Nat.Coprime m (parent n)} n := by
  obtain ⟨_, _, _, hd, hc⟩ := parent_properties hn h6
  refine ⟨⟨by omega, fun h => (Nat.lt_irrefl n) h.1, hc⟩, ?_⟩
  intro m hm
  obtain ⟨_, hunused, hcop⟩ := hm
  by_contra! hmn
  have hdiv : 6 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases hd with h2 | h3
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨2, Nat.prime_two, (by decide : 2 ∣ 6).trans hdiv, h2⟩) hcop
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨3, by decide, (by decide : 3 ∣ 6).trans hdiv, h3⟩) hcop

#print axioms parent_properties
#print axioms card_children_le_three
#print axioms greedy_label_isLeast

end OMA.A397826.TreeCounterexample

namespace OMA.A397826.TreeCounterexample

/-- Increasing zero-based enumeration of the labels at least two that are
not divisible by six. -/
def cell (i : ℕ) : ℕ := i + 2 + (i + 1) / 5

@[simp] theorem cell_zero : cell 0 = 2 := rfl

theorem two_le_cell (i : ℕ) : 2 ≤ cell i := by unfold cell; omega

theorem cell_mod_six_ne_zero (i : ℕ) : cell i % 6 ≠ 0 := by unfold cell; omega

theorem not_six_dvd_cell (i : ℕ) : ¬ 6 ∣ cell i :=
  fun h => cell_mod_six_ne_zero i (Nat.mod_eq_zero_of_dvd h)

theorem cell_strictMono : StrictMono cell := by
  intro i j hij
  unfold cell
  omega

theorem cell_inverse {n : ℕ} (hn : 2 ≤ n) (h6 : n % 6 ≠ 0) :
    cell (n - 2 - n / 6) = n := by
  unfold cell
  omega

private theorem earlier_label_iff {i m : ℕ} (hm : 2 ≤ m) :
    (∃ j < i, cell j = m) ↔ m < cell i ∧ m % 6 ≠ 0 := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨cell_strictMono hj, cell_mod_six_ne_zero j⟩
  · rintro ⟨hlt, h6⟩
    have hcell := cell_inverse hm h6
    refine ⟨m - 2 - m / 6, cell_strictMono.lt_iff_lt.mp ?_, hcell⟩
    rwa [hcell]

/-- Ignore the parent value of the root. All other edges join a cell to its
parent, with the smaller index identifying the parent endpoint. -/
def adjacent (j i : ℕ) : Prop :=
  (j < i ∧ cell j = parent (cell i)) ∨ (i < j ∧ cell i = parent (cell j))

def graph : SimpleGraph ℕ where
  Adj := adjacent
  symm := ⟨by intro j i h; exact Or.symm h⟩
  loopless := ⟨by intro i h; rcases h with h | h <;> omega⟩

theorem adjacent_earlier_iff {j i : ℕ} (hji : j < i) :
    adjacent j i ↔ cell j = parent (cell i) := by
  unfold adjacent
  simp [hji, Nat.not_lt_of_ge hji.le]

theorem parent_occurs_earlier {i : ℕ} (hi : 0 < i) :
    ∃ j < i, cell j = parent (cell i) := by
  have hi' := cell_strictMono hi
  rw [cell_zero] at hi'
  have hp := parent_properties hi' (cell_mod_six_ne_zero i)
  exact (earlier_label_iff hp.1).mpr ⟨hp.2.1, hp.2.2.1⟩

/-- Starting with the label two, every later term is exactly the least
unused label greater than two coprime to all its earlier neighbors. -/
theorem cell_greedy_isLeast {i : ℕ} (hi : 0 < i) :
    IsLeast {m : ℕ | 2 < m ∧ (∀ j < i, cell j ≠ m) ∧
      (∀ j < i, graph.Adj j i → Nat.Coprime m (cell j))} (cell i) := by
  obtain ⟨p, hpi, hp⟩ := parent_occurs_earlier hi
  have hi' := cell_strictMono hi
  rw [cell_zero] at hi'
  have hset : {m : ℕ | 2 < m ∧ (∀ j < i, cell j ≠ m) ∧
      (∀ j < i, graph.Adj j i → Nat.Coprime m (cell j))} =
      {m : ℕ | 2 < m ∧ ¬ (m < cell i ∧ m % 6 ≠ 0) ∧ Nat.Coprime m (parent (cell i))} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    by_cases hm : 2 < m
    · have hused : (∀ j < i, cell j ≠ m) ↔ ¬ (m < cell i ∧ m % 6 ≠ 0) := by
        rw [← earlier_label_iff hm.le]
        simp only [not_exists, not_and]
      have hcop : (∀ j < i, graph.Adj j i → Nat.Coprime m (cell j)) ↔
          Nat.Coprime m (parent (cell i)) := by
        constructor
        · intro h
          rw [← hp]
          exact h p hpi ((adjacent_earlier_iff hpi).mpr hp)
        · intro h j hj hadj
          rw [(adjacent_earlier_iff hj).mp hadj]
          exact h
      simp only [hused, hcop]
    · simp [hm]
  rw [hset]
  exact greedy_label_isLeast hi' (cell_mod_six_ne_zero i)

theorem graph_connected : graph.Connected := by
  have reach : ∀ i, graph.Reachable 0 i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact SimpleGraph.Reachable.rfl
        · obtain ⟨j, hji, hj⟩ := parent_occurs_earlier hi
          have hadj : graph.Adj j i := (adjacent_earlier_iff hji).mpr hj
          exact (ih j hji).trans hadj.reachable
  exact SimpleGraph.Connected.mk fun u v => (reach u).symm.trans (reach v)

/-- Every finite set of neighbors has cardinality at most four. -/
theorem card_neighbors_le_four (i : ℕ) (neighbors : Finset ℕ)
    (h : ∀ j ∈ neighbors, graph.Adj j i) : neighbors.card ≤ 4 := by
  let earlier := neighbors.filter (fun j => j < i)
  let later := neighbors.filter (fun j => ¬ j < i)
  have earlier_label {j : ℕ} (hj : j ∈ earlier) : cell j = parent (cell i) := by
    obtain ⟨hjN, hji⟩ := Finset.mem_filter.mp hj
    exact (adjacent_earlier_iff hji).mp (h j hjN)
  have hearlier : earlier.card ≤ 1 := Finset.card_le_one.mpr fun j hj k hk =>
    cell_strictMono.injective ((earlier_label hj).trans (earlier_label hk).symm)
  have hlater : later.card ≤ 3 := by
    rw [← Finset.card_image_of_injective later cell_strictMono.injective]
    refine card_children_le_three (cell i) _ fun n hn => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hjN, hji⟩ := Finset.mem_filter.mp hj
    have hadj : adjacent j i := h j hjN
    rcases hadj with ⟨hlt, _⟩ | ⟨hij, hp⟩
    · exact (hji hlt).elim
    · have hpos : 0 < j := by omega
      have hthree := cell_strictMono hpos
      rw [cell_zero] at hthree
      exact ⟨hthree, cell_mod_six_ne_zero j, hp.symm⟩
  have hcard : earlier.card + later.card = neighbors.card :=
    Finset.card_filter_add_card_filter_not (s := neighbors) (fun j => j < i)
  omega

end OMA.A397826.TreeCounterexample

#print axioms OMA.A397826.TreeCounterexample.cell_inverse
#print axioms OMA.A397826.TreeCounterexample.not_six_dvd_cell
#print axioms OMA.A397826.TreeCounterexample.cell_greedy_isLeast
#print axioms OMA.A397826.TreeCounterexample.graph_connected
#print axioms OMA.A397826.TreeCounterexample.card_neighbors_le_four

namespace OMA.A397826.TreeCounterexample

theorem graph_acyclic : graph.IsAcyclic := by
  intro v c hc
  let vertices := c.support.toFinset
  have hv : v ∈ vertices := by simpa [vertices] using c.start_mem_support
  let m := vertices.max' ⟨v, hv⟩
  have hm : m ∈ c.support := by
    simpa [vertices, m] using Finset.max'_mem vertices ⟨v, hv⟩
  let w := c.rotate m hm
  have hw : w.IsCycle := (SimpleGraph.Walk.isCycle_rotate hm).mpr hc
  have hfirst : graph.Adj w.snd m := (w.adj_snd hw.not_nil).symm
  have hlast : graph.Adj w.penultimate m := w.adj_penultimate hw.not_nil
  have before {x : ℕ} (hx : x ∈ w.support) (hne : x ≠ m) : x < m := by
    have hcx := (c.mem_support_rotate_iff m hm).mp hx
    have hxv : x ∈ vertices := by simpa [vertices] using hcx
    exact lt_of_le_of_ne (Finset.le_max' vertices x hxv) hne
  have hs := (adjacent_earlier_iff (before (w.getVert_mem_support 1) hfirst.ne)).mp hfirst
  have hp := (adjacent_earlier_iff (before (w.getVert_mem_support (w.length - 1)) hlast.ne)).mp hlast
  exact hw.snd_ne_penultimate (cell_strictMono.injective (hs.trans hp.symm))

theorem graph_isTree : graph.IsTree := ⟨graph_connected, graph_acyclic⟩

end OMA.A397826.TreeCounterexample

#print axioms OMA.A397826.TreeCounterexample.graph_isTree
