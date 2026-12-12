import OMAStatements.S_oeis_a356492
-- Earlier proof by @bnb9001 (#26938).
-- https://github.com/lefttosolve2/open-math-agents/blob/03b7b8edbf2a7be48432cf9d90d8a0984c36654a/proofs/oeis-a356492.lean

open Matrix OMA.S_oeis_a356492

-- Subtract one odd row from another and extract a factor of two.
private lemma peel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (ne : j ≠ i)
    (hi : ∀ c, A i c % 2 = 1) (hj : ∀ c, A j c % 2 = 1) :
    ∃ v, A.det = 2 * (A.updateRow j v).det := by
  have even (c) : (2:ℤ) ∣ A j c - A i c := by have := hi c; have := hj c; omega
  choose v hv using even
  refine ⟨v,?_⟩
  rw [← det_updateRow_add_smul_self A ne (-1 : ℤ),
    show A j + (-1:ℤ) • A i = (2:ℤ) • v by
      ext c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hv c],det_updateRow_smul]

private lemma small (n : ℕ) (h : n < 5) : a n = ([1,2,5,51,264] : List ℤ)[n]! := by
  have tab (i : ℕ) (hi : i < 4) :
      Nat.nth Nat.Prime i = [2,3,5,7][i]! := by
    interval_cases i <;> first | exact Nat.nth_prime_zero_eq_two |
      exact Nat.nth_prime_one_eq_three | exact Nat.nth_prime_two_eq_five |
      exact Nat.nth_prime_three_eq_seven
  have E : toep n = Matrix.of (fun i j : Fin n =>
      (([2,3,5,7] : List ℕ)[n-1-Int.natAbs ((i:ℤ)-j)]! : ℤ)) := by
    ext i j
    simp only [toep, of_apply]
    rw [tab _ (by omega)]
  rw [a,E]
  interval_cases n <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a356492.main := by
  intro n
  by_cases hn : n < 5
  · rw [small n hn]
    have test (q : ℤ) (hq : 0 ≤ q) :
        (∃ p : ℕ, Nat.Prime p ∧ q = p) ↔ Nat.Prime q.toNat := by
      exact ⟨by rintro ⟨p,hp,rfl⟩; simpa, fun h => ⟨_,h,(Int.toNat_of_nonneg hq).symm⟩⟩
    rw [test _ (by interval_cases n <;> decide)]
    interval_cases n <;> norm_num <;> decide +kernel
  have odd (r : Fin n) (hr : 1 ≤ r.val) (hr' : r.val ≤ 3) (c : Fin n) :
      toep n r c % 2 = 1 := by
    let m := n-1-Int.natAbs ((r:ℤ)-c)
    have h : 2 < Nat.nth Nat.Prime m := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by unfold m; omega)
    change ((Nat.nth Nat.Prime m : ℤ) % 2 = 1)
    have := (Nat.prime_nth_prime m).eq_two_or_odd.resolve_left h.ne'
    omega
  let i : Fin n := ⟨1,by omega⟩
  let j : Fin n := ⟨2,by omega⟩
  let k : Fin n := ⟨3,by omega⟩
  obtain ⟨v,hv⟩ := peel (toep n) i j (by simp [i,j,Fin.ext_iff])
    (odd i (by simp [i]) (by simp [i])) (odd j (by simp [j]) (by simp [j]))
  obtain ⟨w,hw⟩ := peel ((toep n).updateRow j v) i k (by simp [i,k,Fin.ext_iff])
    (by rw [updateRow_ne (by simp [i,j,Fin.ext_iff])]; exact odd i (by simp [i]) (by simp [i]))
    (by rw [updateRow_ne (by simp [k,j,Fin.ext_iff])]; exact odd k (by simp [k]) (by simp [k]))
  refine ⟨?_,by omega⟩
  rintro ⟨p,hp,e⟩
  rw [a,hv,hw] at e
  have d : 4 ∣ p := by omega
  have := hp.eq_one_or_self_of_dvd 2 ((show 2 ∣ 4 by decide).trans d)
  omega
