import OMAStatements.S_mo_504147

-- Earlier proof by @DanielZagaynov, PR #74498.
-- https://github.com/lefttosolve2/open-math-agents/blob/6ab77ea5fa86eed83bb5ee5228485cd0ebc939d0/proofs/mo-504147.lean
open OMA.S_mo_504147

-- Extend the quotient by one decimal block at a time. This gives
-- the factorization, size comparison and digit restriction together.
private lemma blocks (d c : ℕ) (hd : 0 < d) :
    ∃ r : ℕ, 0 < r ∧ (10^d-1)*r + 1 = 10^(d*(c+1)) ∧
      9 ∉ Nat.digits 10 r ∧ (0 < c → 10^d-1 < r) := by
  have he := Nat.sub_add_cancel (Nat.one_le_pow d 10 (by decide))
  induction c with
  | zero => exact ⟨1,by simp [he]⟩
  | succ c ih =>
    obtain ⟨r,hr,h,hn,_⟩ := ih
    refine ⟨1+10^d*r,by positivity,?_,?_,?_⟩
    · rw [Nat.mul_succ, pow_add, ← h]
      generalize 10^d - 1 = a at *
      rw [← he]
      ring
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ', mul_assoc, Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide)),
        Nat.digits_base_pow_mul (by decide) hr]
      simp [hn,List.mem_replicate]
    · have := Nat.le_mul_of_pos_right (10^d) hr
      omega

private lemma nines (d : ℕ) : ∀ a ∈ Nat.digits 10 (10^d-1), a = 9 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.one_le_pow d 10 (by decide)
    rw [show 10^(d+1)-1 = 9+10*(10^d-1) by rw [pow_succ]; omega,
      Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide))]
    simpa using ih

theorem OMA.solution : type_of% @OMA.S_mo_504147.main := by
  intro k
  refine ⟨10^(2^k)-1,?_⟩
  unfold cuteness
  apply Finset.le_card_of_inj_on_range (fun i => 10^(2^i)-1)
  · intro i hi
    have hc : 2 ≤ 2^(k-i) := Nat.le_self_pow (by omega) _
    obtain ⟨r,hr,h,hn,hs⟩ := blocks (2^i) (2^(k-i)-1) (by positivity)
    rw [Nat.sub_add_cancel (by omega),← pow_add,Nat.add_sub_of_le (by omega)] at h
    have hd : 10 ≤ 10^(2^i) := Nat.le_self_pow (by positivity) _
    have eq : 10^(2^k)-1 = (10^(2^i)-1)*r := by omega
    rw [Finset.mem_filter,Nat.mem_divisors,eq,Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨⟨dvd_mul_right _ _, Nat.mul_ne_zero (by omega) hr.ne'⟩,by omega,hs (by omega),?_⟩
    simp only [Finset.disjoint_left,List.mem_toFinset]
    exact fun a ha => (nines _ a ha).symm ▸ hn
  · intro i _ j _ h
    change 10^(2^i)-1 = 10^(2^j)-1 at h
    apply Nat.pow_right_injective (le_refl 2)
    apply Nat.pow_right_injective (by decide : 2 ≤ 10)
    change 10^(2^i) = 10^(2^j)
    have hi := Nat.one_le_pow (2^i) 10 (by decide)
    have hj := Nat.one_le_pow (2^j) 10 (by decide)
    omega
