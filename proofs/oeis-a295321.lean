import OMAStatements.S_oeis_a295321
-- Earlier proof by @iakovnv (#20222).
-- https://github.com/lefttosolve2/open-math-agents/blob/03b7b8edbf2a7be48432cf9d90d8a0984c36654a/proofs/oeis-a295321.lean

open OMA.S_oeis_a295321 Finset

-- Each step of four introduces two indices, exactly one of which contributes.
private def B (n : ℕ) := ∑ i ∈ Icc 1 ((n-1)/2), i * ((n-i+1)%2)

private def u (n : ℕ) := (n-1)/2 + 1 + ((n-(n-1)/2+1)%2)

private theorem step (n : ℕ) (hn : 0 < n) :
    B (n+4) = B n + u n ∧
    a (n+4) = a n + 4*B n + u n*(n+4-u n) := by
  have shift : ((n+4)-1)/2 = (n-1)/2 + 1 + 1 := by omega
  have same (i : ℕ) (hi : i ∈ Icc 1 ((n-1)/2)) : n+4-i = n-i+4 := by
    rw [mem_Icc] at hi
    omega
  have lift : ∑ i ∈ Icc 1 ((n-1)/2), i*(n+4-i)*((n+4-i+1)%2) = a n + 4*B n := by
    unfold a B
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [same i hi, show (n-i+4+1)%2=(n-i+1)%2 by omega]
    ring
  have keep : ∑ i ∈ Icc 1 ((n-1)/2), i*((n+4-i+1)%2) = B n := by
    apply sum_congr rfl
    intro i hi
    rw [same i hi, show (n-i+4+1)%2=(n-i+1)%2 by omega]
  unfold B at keep
  unfold a B at lift
  unfold a B
  rw [shift, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), keep,
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), lift]
  unfold u
  generalize he : (n-1)/2 = m
  have h : (n-m+1)%2 = 0 ∨ (n-m+1)%2 = 1 := by omega
  rw [show (n+4-(m+1)+1)%2 = 1 - ((n-m+1)%2) by omega, show (n+4-(m+1+1)+1)%2 = (n-m+1)%2 by omega]
  rcases h with h | h <;> simp [h]

private theorem diff (n : ℕ) (hn : 0 < n) :
    a (n+12) + 3*a (n+4) = a n + 3*a (n+8) + 16 := by
  obtain ⟨b₀,s₀⟩ := step n hn
  obtain ⟨b₁,s₁⟩ := step (n+4) (by omega)
  have s₂ := (step (n+8) (by omega)).2
  have hu : u (n+4) = u n + 2 ∧ u (n+8) = u n + 4 ∧ u n ≤ n+4 := by
    unfold u
    omega
  obtain ⟨d,hd⟩ : ∃ d, n+4=u n+d := ⟨n+4-u n, by omega⟩
  rw [hu.1, show n+4+4-(u n+2)=d+2 by omega] at s₁
  rw [hu.1] at b₁
  rw [hu.2.1, show n+8+4-(u n+4)=d+4 by omega] at s₂
  rw [show n+4-u n=d by omega] at s₀
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a295321.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+13 := ⟨n-13,by omega⟩
  have h₀ := diff m (by omega)
  have h₁ := diff (m+1) (by omega)
  simp only [Nat.reduceSubDiff, Nat.add_assoc, Nat.reduceAdd] at *
  zify at h₀ h₁
  linarith
