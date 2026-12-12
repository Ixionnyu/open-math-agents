import OMAStatements.S_oeis_a007820
import Mathlib

-- Earlier proof by @grp06 (#30211), statement by @divmxnd0x.
-- https://github.com/lefttosolve2/open-math-agents/blob/b273f86e39841457267b841f48beae73b1eb0004/proofs/oeis-a007820.lean
-- Peter Bala's conjecture on OEIS A007820.
open Finset PowerSeries

-- A recurrence for complete homogeneous polynomials determines the reciprocal
-- of the product of linear factors, independently of their order.
private lemma reciprocal {R : Type} [CommRing R] (f : ℕ → R) (A : ℕ → ℕ → R)
    (base : ∀ i, A i 0 = 1)
    (step : ∀ i n, A i (n+1) = f i * A i n + if i = 0 then 0 else A (i-1) (n+1))
    (m : ℕ) :
    (∏ i ∈ range (m+1), (1 - C (f i) * X)) * PowerSeries.mk (A m) = 1 := by
  induction m with
  | zero =>
    rw [prod_range_one]
    ext n
    cases n <;> simp [sub_mul, mul_assoc, coeff_succ_X_mul, base, step, coeff_one]
  | succ m ih =>
    rw [prod_range_succ, mul_assoc]
    refine Eq.trans ?_ ih
    congr 1
    ext n
    cases n <;> simp [sub_mul, mul_assoc, coeff_succ_X_mul, base, step (m+1)]

-- Reverse the variables 0,...,m by replacing i with m-i. Modulo m², only
-- the linear term in the translation survives. Its multiplier in degree n
-- is m+n, so it too vanishes in degree m.
private lemma reflection {R : Type} [CommRing R] (m : ℕ) (hm : (m : R)^2 = 0) :
    (Nat.stirlingSecond (2*m) m : R) =
      (-1 : R)^m * (Nat.stirlingSecond (2*m) m : R) := by
  let A (i n : ℕ) := (Nat.stirlingSecond (i+n) i : R)
  have base (i : ℕ) : A i 0 = 1 := by simp [A, Nat.stirlingSecond_self]
  have step (i n : ℕ) : A i (n+1) = i * A i n + if i = 0 then 0 else A (i-1) (n+1) := by
    cases i with
    | zero => simp [A]
    | succ i =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, A,
        ← Nat.add_assoc, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul]
      rw [show i+1+n = i+n+1 by omega]
  let B (i n : ℕ) := (-1 : R)^n * (A i n -
    m * ((i : R) + n) * if n = 0 then 0 else A i (n-1))
  have bstep (i n : ℕ) :
      B i (n+1) = ((m : R) - i) * B i n + if i = 0 then 0 else B (i-1) (n+1) := by
    cases i with
    | zero =>
      cases n with
      | zero => simp [B, A]
      | succ n =>
        simp only [B, A, zero_add, Nat.stirlingSecond_succ_zero, Nat.cast_zero,
          Nat.add_sub_cancel, sub_zero, if_true, Nat.succ_ne_zero, if_false, add_zero]
        ring_nf
        simp [hm]
    | succ i =>
      cases n <;> simp only [B, pow_succ, Nat.succ_ne_zero, if_false, if_true,
        Nat.add_sub_cancel, Nat.cast_succ, Nat.cast_zero, base]
      · rw [step (i+1) 0]
        simp [base]
        ring
      · rw [step (i+1) (_+1), step (i+1) _]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_succ]
        ring_nf
        simp [hm]
  have ha := reciprocal (fun i => (i : R)) A base step m
  have hb := reciprocal (fun i => (m : R) - i) B (by simp [B, base]) bstep m
  rw [← prod_range_reflect] at ha
  have he : (∏ i ∈ range (m+1), (1 - C ((↑(m+1-1-i) : R)) * X)) =
      ∏ i ∈ range (m+1), (1 - C ((m : R)-i) * X) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [he, mul_comm] at ha
  have h := congrArg (coeff m) (left_inv_eq_right_inv ha hb)
  rw [coeff_mk, coeff_mk] at h
  have h0 : (m : R) * (m + m : R) = 0 := by rw [mul_add, ← sq, hm, zero_add]
  simpa [B, h0, A, two_mul] using h

theorem OMA.solution : type_of% @OMA.S_oeis_a007820.main := by
  intro r
  let m := 2*r+1
  have ho : Odd m := odd_two_mul_add_one r
  have h := reflection (R := ZMod (m^2)) m (by rw [← Nat.cast_pow, ZMod.natCast_self])
  rw [ho.neg_one_pow, neg_one_mul] at h
  apply (Nat.coprime_two_right.mpr ho |>.pow_left 2).dvd_of_dvd_mul_left
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, two_mul]
  exact eq_neg_iff_add_eq_zero.mp h
