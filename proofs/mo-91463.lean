import OMAStatements.S_mo_91463

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/ddd383825e17c7d628ee6f950a8e0cc65f8355d3/proofs/mo-91463.lean

/-!
MathOverflow 91463: solutions of `x_j' = m_j / ∏_{k ≠ j} (x_j - x_k)` cannot stay distinct for all
time. The proof uses two conserved or monotone quantities, from the Lagrange interpolation
identities `∑_j x_j / q'(x_j) = 0` and `∑_j x_j^3 / q'(x_j) = 1` for four distinct nodes:
* `G = ∑_j x_j^2 / (2 m_j)` has `G' = ∑_j x_j / q'(x_j) = 0`, so it is constant, which bounds every
  `x_j^2` by `2 m_j G(0)`;
* `H = ∑_j x_j^4 / (4 m_j)` has `H' = ∑_j x_j^3 / q'(x_j) = 1`, so `H(t) = H(0) + t → ∞`.

Since the first bound keeps `H` bounded, the solution cannot exist (with distinct points) for all
`t ≥ 0`.
-/

open Finset Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_91463.main := by
  intro m hm x hx hd
  -- Extract the coefficient of degree 3 in the interpolation of X^n.
  let moment (n : ℕ) (s : ℝ) := ∑ j, x s j ^ (n + 1) / ((n + 1) * m j)
  have key (n : ℕ) (hn : n < 4) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (moment n) ((X ^ n : ℝ[X]).coeff 3) t := by
    have hi : Function.Injective (x t) := fun i j he => by
      by_contra hij
      exact hd t ht hij he
    have h := Lagrange.coeff_eq_sum (s := (univ : Finset (Fin 4))) hi.injOn
      (P := X ^ n) (by simpa using hn)
    simp only [card_univ, Fintype.card_fin, eval_pow, eval_X] at h
    rw [show (3 : ℕ) = 4 - 1 by rfl, h]
    refine (HasDerivAt.fun_sum fun j _ => ((hx t ht j).pow (n + 1)).div_const _).congr_deriv ?_
    refine sum_congr rfl fun j _ => ?_
    have hn' : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hm' := (hm j).ne'
    push_cast
    field_simp
  -- mean value theorem on `[0, t]`
  have mvt : ∀ (F : ℝ → ℝ) (c : ℝ), (∀ t, 0 ≤ t → HasDerivAt F c t) →
      ∀ t, 0 < t → F t = F 0 + c * t := by
    intro F c hF t ht
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope F (fun _ => c) ht
      (fun s hs => (hF s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => hF s hs.1.le)
    rw [sub_zero, eq_div_iff ht.ne'] at hξ
    linarith
  have hG : ∀ t, 0 ≤ t → HasDerivAt (moment 1) 0 t := by
    intro t ht
    simpa [coeff_X] using key 1 (by decide) t ht
  have hH : ∀ t, 0 ≤ t → HasDerivAt (moment 3) 1 t := by
    intro t ht
    simpa [coeff_X_pow] using key 3 (by decide) t ht
  let E := moment 1 0
  let t := |E ^ 2 * ∑ j, m j - moment 3 0| + 1
  have ht : 0 < t := by positivity
  have hGt : moment 1 t = E := by simpa [E] using mvt _ _ hG t ht
  have hbound : moment 3 t ≤ E ^ 2 * ∑ j, m j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hnn (i : Fin 4) : 0 ≤ x t i ^ 2 / (2 * m i) := by
      have := hm i
      positivity
    have hj : x t j ^ 2 / (2 * m j) ≤ E := by
      rw [← hGt]
      simpa [moment, one_add_one_eq_two] using single_le_sum (f := fun i => x t i ^ 2 / (2 * m i))
        (fun i _ => hnn i) (mem_univ j)
    have hmj := hm j
    calc
      _ = (x t j ^ 2 / (2 * m j)) ^ 2 * m j := by norm_num; field_simp; ring
      _ ≤ E ^ 2 * m j := by have := hnn j; gcongr
  have hH' := mvt _ _ hH t ht
  have habs : E ^ 2 * ∑ j, m j - moment 3 0 < t := by
    exact lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  linarith
