import OMAStatements.S_oeis_a349958
import Mathlib
-- Earlier proof by @justusklocke-cloud (#7189).
-- https://github.com/lefttosolve2/open-math-agents/blob/db58017638aed85dbb8fb400aa88fb85b8a3220d/proofs/oeis-a349958.lean

open OMA.S_oeis_a349958

-- The two CRT roots of x(x−1) ≡ 0 are complementary about n+1/2.
-- At least one of the corresponding second entries must occur before row n.
private theorem split_row {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (cop : Nat.Coprime (2*a) b)
    (h : IsLeast {r : ℕ | containsMultiple (a*b) r} (a*b)) : False := by
  let m := (Nat.chineseRemainder cop 0 1 : ℕ)
  have lt : m < 2*(a*b) := by
    rw [← mul_assoc]
    exact Nat.chineseRemainder_lt_mul cop 0 1 (by omega) (by omega)
  have hm : 2*a ∣ m := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder cop 0 1).2.1
  have em : m ≡ 1 [MOD b] := (Nat.chineseRemainder cop 0 1).2.2
  have pos : 1 ≤ m := by
    unfold Nat.ModEq at em
    rw [Nat.mod_eq_of_lt hb] at em
    have := Nat.mod_le m b
    omega
  have km : b ∣ m-1 := (Nat.modEq_iff_dvd' pos).mp em.symm
  have bound (r : ℕ) (hr : 2 ≤ r) (d : 2*a*b ∣ r*(r-1)) : a*b ≤ r := by
    apply h.2
    refine ⟨2,hr,?_⟩
    rw [Nat.choose_two_right]
    obtain ⟨c,hc⟩ := d
    rw [hc,mul_assoc 2,mul_assoc 2,Nat.mul_div_cancel_left _ (by decide)]
    exact dvd_mul_right _ _
  have low := bound m (by have := Nat.le_of_dvd pos hm; omega) (mul_dvd_mul hm km)
  have high := bound (2*(a*b)+1-m) (by omega) (by
    rw [mul_comm (2*(a*b)+1-m),show 2*(a*b)+1-m-1=2*(a*b)-m by omega,
      show 2*(a*b)+1-m=2*(a*b)-(m-1) by omega,← mul_assoc]
    exact mul_dvd_mul (Nat.dvd_sub (dvd_mul_right _ _) hm) (Nat.dvd_sub (dvd_mul_left _ _) km))
  rcases show m = a*b ∨ m = a*b+1 by omega with he|he
  · have d := Nat.dvd_sub (dvd_mul_left b a) km
    rw [show a*b-(m-1)=1 by omega] at d
    exact hb.ne' (Nat.dvd_one.mp d)
  · rw [he] at hm
    have d := (Nat.dvd_add_right (dvd_mul_right a b)).mp ((dvd_mul_left a 2).trans hm)
    exact ha.ne' (Nat.dvd_one.mp d)

theorem OMA.solution : type_of% @OMA.S_oeis_a349958.main := by
  intro n hn
  constructor
  · intro h
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => exact False.elim (by have : 1 ≤ 0 := h.2 ⟨0,le_rfl,one_dvd _⟩; omega)
    | prime_pow p k hp hk => exact (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
    | coprime a b ha hb cop _ _ =>
      exfalso
      by_cases d : 2 ∣ b
      · rw [mul_comm a b] at h
        exact split_row hb ha ((Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun e => Nat.prime_two.coprime_iff_not_dvd.mp (cop.symm.of_dvd_left d) e)).mul_left
          cop.symm) h
      · exact split_row ha hb ((Nat.prime_two.coprime_iff_not_dvd.mpr d).mul_left cop) h
  · intro h
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
    refine ⟨⟨1,hn,by rw [Nat.choose_one_right]⟩,?_⟩
    rintro m ⟨j,hj,hd⟩
    have le := ((hp.pow_dvd_iff_le_factorization (Nat.choose_pos hj).ne').mp hd).trans
      Nat.factorization_choose_le_log
    by_contra! hlt
    cases m with
    | zero => simp at le; omega
    | succ m => exact (Nat.log_lt_of_lt_pow (by omega) hlt).not_ge le
