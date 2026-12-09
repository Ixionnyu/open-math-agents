import OMAStatements.S_mo_483654
import Mathlib

/- Uses homogeneous AM–GM without dividing by the total mass.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/810865eacec5a2b245abcc985a8be8f7115639ee/proofs/mo-483654.lean -/

open Finset
open scoped Matrix

private theorem amgm_three {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (h : a*b*c=t^3) : 3*t ≤ a+b+c := by
  have hg := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  rw [← Real.mul_rpow ha hb, ← Real.mul_rpow (mul_nonneg ha hb) hc, h, ← Real.rpow_natCast_mul ht 3] at hg
  norm_num at hg
  linarith

private theorem sum_normalized_le {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f i j/(∑ k, f i k)) ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [← Finset.sum_div]
      exact div_self_le_one _
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_483654.main := by
  intro n A hA
  let R : Fin n → ℝ := fun i => ∑ j, A i j
  let C : Fin n → ℝ := fun j => ∑ i, A i j
  let S : ℝ := ∑ i, R i
  let B : ℝ := ∑ i, ∑ j, A i j * R i * C j
  have hr (i : Fin n) : 0 ≤ R i := sum_nonneg (fun j _ => hA i j)
  have hc (j : Fin n) : 0 ≤ C j := sum_nonneg (fun i _ => hA i j)
  have hs0 : 0 ≤ S := sum_nonneg (fun i _ => hr i)
  have hS : (1 : Fin n → ℝ) ⬝ᵥ (A *ᵥ 1) = S := by
    simp [dotProduct,Matrix.mulVec,S,R]
  have hB : (1 : Fin n → ℝ) ⬝ᵥ ((Aᵀ * A * Aᵀ) *ᵥ 1) = B := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    simp only [dotProduct,Matrix.mulVec,Pi.one_apply,mul_one,Matrix.transpose_apply,B,R,C]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hS,hB]
  by_cases hn : n = 0
  · subst n
    simp [S, R]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsumR : (∑ i, ∑ j, A i j / R i) ≤ (n : ℝ) := sum_normalized_le A
  have hsumC : (∑ i, ∑ j, A i j / C j) ≤ (n : ℝ) := by
    rw [Finset.sum_comm]
    exact sum_normalized_le (fun j i => A i j)
  have cell (i j : Fin n) :
      (3 * ((n : ℝ) * S^2)) * A i j ≤
        (n : ℝ)^3 * (A i j * R i * C j) + S^3 * (A i j / R i) + S^3 * (A i j / C j) := by
    by_cases h : A i j = 0
    · simp [h]
    have hp : 0 < A i j := lt_of_le_of_ne (hA i j) (Ne.symm h)
    have hri : 0 < R i := hp.trans_le (Finset.single_le_sum (fun k _ => hA i k) (mem_univ j))
    have hcj : 0 < C j := hp.trans_le (Finset.single_le_sum (fun k _ => hA k j) (mem_univ i))
    have hprod : ((n : ℝ)^3 * R i * C j) * (S^3 / R i) * (S^3 / C j) = ((n : ℝ) * S^2)^3 := by
      field_simp [hri.ne', hcj.ne']
    have ham := amgm_three (by positivity) (by positivity) (by positivity) (by positivity) hprod
    calc
      _ ≤ ((n : ℝ)^3 * R i * C j + S^3 / R i + S^3 / C j) * A i j :=
        mul_le_mul_of_nonneg_right ham hp.le
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) => cell i j))
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change (3 * ((n : ℝ) * S^2)) * S ≤
    (n : ℝ)^3 * B + S^3 * (∑ i, ∑ j, A i j / R i) + S^3 * (∑ i, ∑ j, A i j / C j) at hsum
  apply (mul_le_mul_iff_right₀ hn').mp
  linarith only [hsum, mul_le_mul_of_nonneg_left hsumR (pow_nonneg hs0 3),
    mul_le_mul_of_nonneg_left hsumC (pow_nonneg hs0 3)]
