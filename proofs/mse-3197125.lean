import OMAStatements.S_mse_3197125

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/1f8c294eb8ce89a1ed00aa916a383fe6b47cfc4a/proofs/mse-3197125.lean

open OMA.S_mse_3197125

/-- On a palindrome a final digit d preceded by j zeros is equivalent to
an initial d followed by j zeros. -/
private theorem mirror {n : ℕ} (pal : IsPal n) (j k d : ℕ) (hd : d < 10)
    (len : (Nat.digits 10 n).length = k + (j+1)) :
    n % 10^(j+1) = d ↔ n / 10^k = 10^j*d := by
  let L := (Nat.digits 10 n).take (j+1)
  let A := d :: List.replicate j 0
  have hL : L.length = A.length := by simp [L, A, len]
  have bL : ∀ a ∈ L, a < 10 :=
    fun _ h => Nat.digits_lt_base (by decide) (List.mem_of_mem_take h)
  have bA : ∀ a ∈ A, a < 10 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hd
    · rw [(List.mem_replicate.mp ha).2]; decide
  have hr : L.reverse = (Nat.digits 10 n).drop k := by
    unfold IsPal at pal
    simp [L, List.reverse_take, pal, len]
  rw [Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide),
    Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide), ← hr]
  change Nat.ofDigits 10 L = d ↔ _
  have ea : Nat.ofDigits 10 A = d := by simp [A, Nat.ofDigits_cons]
  have er : Nat.ofDigits 10 A.reverse = 10^j*d := by
    simp [A, Nat.ofDigits_append]
  constructor
  · intro h
    rwa [Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) hL bL bA (h.trans ea.symm)]
  · intro h
    have e := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10)
      (show L.reverse.length = A.reverse.length by simp [hL])
      (by simpa using bL) (by simpa using bA) (h.trans er.symm)
    rwa [List.reverse_injective e]

private theorem bounds {n : ℕ} (pal : IsPal n) (k : ℕ)
    (len : (Nat.digits 10 n).length = k+1) :
    10^k * (n%10) ≤ n ∧ n < 10^k * (n%10+1) := by
  have hd := (mirror pal 0 k (n%10) (by omega) len).mp (by simp)
  simp only [pow_zero, one_mul] at hd
  rw [← hd]
  exact ⟨Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by positivity)⟩

theorem OMA.solution : type_of% @OMA.S_mse_3197125.main := by
  intro p hp h1 pal sqpal
  by_cases h : p < 10
  · unfold IsPal at sqpal
    interval_cases p <;> simp_all [Nat.Prime]
  exfalso
  have no_one (i : ℕ) : p / 10^i % 10 ≠ 1 := by
    rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide)]
    cases e : (Nat.digits 10 p).drop i with
    | nil => decide
    | cons d l =>
      have hd : d ∈ Nat.digits 10 p := List.mem_of_mem_drop (e ▸ List.mem_cons_self)
      have := Nat.digits_lt_base (by decide : 1 < 10) hd
      rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
      exact fun he => h1 (he ▸ hd)
  have last : p%10=3 ∨ p%10=7 ∨ p%10=9 := by
    have := hp.eq_one_or_self_of_dvd 2
    have := hp.eq_one_or_self_of_dvd 5
    have h0 := no_one 0
    simp at h0
    omega
  obtain ⟨L, len⟩ : ∃ L, (Nat.digits 10 p).length = L+1 := by
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).mpr (show 10^1 ≤ p by omega)
    exact ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have lo : 10^(2*L) ≤ p^2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.lt_digits_length_iff (by decide) p).mp (by omega)) 2
  have hi : p^2 < 10^(2*L+2) := by
    rw [show 2*L+2 = (L+1)*2 by omega, pow_mul]
    exact Nat.pow_lt_pow_left ((Nat.digits_length_le_iff (by decide) p).mp len.le) (by decide)
  have low := (Nat.lt_digits_length_iff (by decide) (p^2)).mpr lo
  have high := (Nat.digits_length_le_iff (by decide) (p^2)).mpr hi
  -- The only compatible ends are 3...3 and 9...9.
  have ends : p%10 = 3 ∧ (Nat.digits 10 (p^2)).length = 2*L+1 := by
    obtain ⟨a,b⟩ := bounds pal L len
    have hlen : (Nat.digits 10 (p^2)).length = 2*L+1 ∨
        (Nat.digits 10 (p^2)).length = 2*L+1+1 := by omega
    rcases hlen with hl|hl <;> obtain ⟨c,e⟩ := bounds sqpal _ hl <;>
      rw [Nat.pow_mod] at c e <;>
      rcases last with h3|h3|h3 <;> norm_num [h3, pow_add, two_mul] at a b c e ⊢
    all_goals nlinarith
  -- Each additional zero forced at the high end of p² leaves room for
  -- only zero or one in the next place of p. One is forbidden.
  have block (j : ℕ) (hj : j ≤ L) : p % 10^(j+1) = 3 := by
    induction j with
    | zero => simpa using ends.1
    | succ j ih =>
      let k := L - (j+1)
      have kL : k + (j+1) = L := by unfold k; omega
      have hmod : p^2 % 10^(j+1) = 9 := by
        rw [Nat.pow_mod, ih (by omega), Nat.mod_eq_of_lt]
        have : 0 < 10^j := by positivity
        rw [pow_succ]; omega
      have hs := (mirror sqpal j (L+k+1) 9 (by decide) (by omega)).mp hmod
      have hu := Nat.lt_mul_div_succ (p^2) (by positivity : 0 < 10^(L+k+1))
      rw [hs] at hu
      have hsq : p^2 < 9*(10^L)^2 + 10*10^L*10^k := by
        convert hu using 1
        simp only [← kL, pow_add]
        ring
      have hpup : p < 3*10^L + 2*10^k := by
        by_contra! hge
        nlinarith only [hsq, Nat.pow_le_pow_left hge 2, Nat.zero_le (10^L*10^k), Nat.zero_le ((10^k)^2)]
      have hplo := (bounds pal L len).1
      rw [ends.1] at hplo
      have hd : p / 10^k = 10^(j+1)*3 := by
        have bd : p / 10^k < 10^(j+1)*3+2 := by
          apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
          rw [← kL, pow_add] at hpup
          nlinarith
        have bl : 10^(j+1)*3 ≤ p / 10^k := by
          apply (Nat.le_div_iff_mul_le (by positivity)).mpr
          rw [← kL, pow_add] at hplo
          nlinarith
        have := no_one k
        rw [pow_succ] at *
        omega
      exact (mirror pal (j+1) k 3 (by decide) (by omega)).mpr hd
  have hlast := block L le_rfl
  rw [Nat.mod_eq_of_lt ((Nat.digits_length_le_iff (by decide) p).mp len.le)] at hlast
  omega
