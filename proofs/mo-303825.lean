import OMAStatements.S_mo_303825
import Mathlib

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/bc30e5da7ae7d01db1db3fef914497d4dc714e9d/proofs/mo-303825.lean

-- Problem: Problem with the vertices of a convex quadrilateral on integer lattice (MathOverflow 303825)
-- Credit: yhay81
--
-- Write aA + cC = bB + dD for the intersection of the diagonals.
-- When b is a largest weight, A + C - B is in the quadrilateral since
-- b(A + C - B) = (b-a)A + (b-c)C + dD. The vertices then sum to
-- (A + C - B) + 2B + D, as in fedja's comment on the source page.

namespace OMA.P303825

open OMA.S_mo_303825

theorem key {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {A B C D : ℝ × ℝ} (hA : A ∈ S) (hC : C ∈ S)
    (hD : D ∈ S) {a b c d : ℝ} (hac : a + c = 1) (hbd : b + d = 1)
    (hd : 0 ≤ d) (ha : a ≤ b) (hc : c ≤ b)
    (h : a • A + c • C = b • B + d • D) : A + C - B ∈ S := by
  have hb : 0 < b := by linarith
  have hmem := hS.sum_mem (t := Finset.univ)
    (w := ![(b - a) / b, (b - c) / b, d / b]) (z := ![A, C, D])
    (by
      intro i _
      fin_cases i
      · exact div_nonneg (sub_nonneg.mpr ha) hb.le
      · exact div_nonneg (sub_nonneg.mpr hc) hb.le
      · exact div_nonneg hd hb.le)
    (by
      simp [Fin.sum_univ_three, Matrix.cons_val_two]
      field_simp
      linarith)
    (by intro i _; fin_cases i <;> assumption)
  convert hmem using 1
  simp [Fin.sum_univ_three, Matrix.cons_val_two, div_eq_inv_mul, mul_smul, ← smul_add]
  rw [eq_inv_smul_iff₀ hb.ne']
  linear_combination (norm := module) h

theorem toPlane_comb (p q r : ℤ × ℤ) : toPlane (p + q - r) = toPlane p + toPlane q - toPlane r := by
  ext <;> simp [toPlane]

end OMA.P303825

open OMA.P303825 OMA.S_mo_303825 in
theorem OMA.solution : type_of% @OMA.S_mo_303825.main := by
  intro x _ hx
  obtain ⟨σ, O, hO1, hO2⟩ := hx
  obtain ⟨a, c, ha, hc, hac, hO1⟩ := hO1
  obtain ⟨b, d, hb, hd, hbd, hO2⟩ := hO2
  have hconv : Convex ℝ (quad x) := convex_convexHull ℝ _
  have hmem : ∀ i, toPlane (x i) ∈ quad x := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have diag := hO1.trans hO2.symm
  have hsum : ∑ i, x i = x (σ 0) + x (σ 1) + x (σ 2) + x (σ 3) := by
    rw [← Equiv.sum_comp σ x, Fin.sum_univ_four]
  have solve (i j k l : Fin 4) {a b c d : ℝ}
      (heq : a • toPlane (x i) + c • toPlane (x k) = b • toPlane (x j) + d • toPlane (x l))
      (hsum' : ∑ n, x n = x i + x j + x k + x l)
      (hac : a + c = 1) (hbd : b + d = 1) (hd : 0 ≤ d) (ha : a ≤ b) (hc : c ≤ b) :
      ∃ p q r : ℤ × ℤ, toPlane p ∈ quad x ∧ toPlane q ∈ quad x ∧ toPlane r ∈ quad x ∧
        ∃ a b c : ℕ, ∑ i, x i = a • p + b • q + c • r := by
    refine ⟨x i + x k - x j, x j, x l, ?_, hmem _, hmem _, 1, 2, 1, ?_⟩
    · rw [toPlane_comb]
      exact key hconv (hmem i) (hmem k) (hmem l) hac hbd hd ha hc heq
    · rw [hsum']; abel
  rcases le_total a b with hab | hba <;> rcases le_total c b with hcb | hbc
  · exact solve (σ 0) (σ 1) (σ 2) (σ 3) diag hsum hac hbd hd hab hcb
  · exact solve (σ 1) (σ 2) (σ 3) (σ 0) (diag.symm.trans (add_comm _ _))
      (by rw [hsum]; abel) hbd (by linarith) ha hbc (by linarith)
  · exact solve (σ 1) (σ 0) (σ 3) (σ 2) diag.symm
      (by rw [hsum]; abel) hbd hac hc hba (by linarith)
  · exact solve (σ 0) (σ 3) (σ 2) (σ 1) (diag.trans (add_comm _ _))
      (by rw [hsum]; abel) hac (by linarith) hb (by linarith) (by linarith)
