import OMAReductions.R_oeis_a397826_R1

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

theorem OMA.solution : OMA.R_oeis_a397826_R1.H2 := by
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
