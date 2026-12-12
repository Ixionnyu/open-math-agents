import OMAStatements.S_mo_331764
import Mathlib

-- Earlier proof by @faddat, PR #151568. Retain the periodic energy flux.
-- https://github.com/lefttosolve2/open-math-agents/blob/03b7b8edbf2a7be48432cf9d90d8a0984c36654a/proofs/mo-331764.lean
open OMA.S_mo_331764

-- Each slope lies between zero and either input. Write this without a sign split.
private lemma limiter (p q : ℝ) :
    minmod p q ^ 2 ≤ p * minmod p q ∧ minmod p q ^ 2 ≤ q * minmod p q := by
  unfold minmod
  split_ifs with h k
  · obtain ⟨hp,hq⟩ := h
    rw [min_def]
    split <;> constructor <;> nlinarith
  · obtain ⟨hp,hq⟩ := k
    rw [max_def]
    split <;> constructor <;> nlinarith
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_331764.main := by
  intro n c hc hc' u
  have hb : 0 ≤ 1 - c := sub_nonneg.mpr hc'
  let G (i : ZMod (n+1)) := c * u i ^ 2 + c*(1-c)*u i*slope u i
  have h (i : ZMod (n+1)) :
      step c u i ^ 2 ≤ u i ^ 2 + (G (i-1) - G i) := by
    let x := slope u (i-1)
    let y := slope u i
    let d := jump u i
    have hx : x^2 ≤ d*x := by
      unfold x OMA.S_mo_331764.slope
      rw [sub_add_cancel]
      exact (limiter _ _).2
    have hy : y^2 ≤ d*y := (limiter _ _).1
    -- Decompose the local loss into two limiter inequalities, a squared
    -- weighted mean and three quarters of the corresponding variance.
    have loss := mul_nonneg (mul_nonneg hc hb) (add_nonneg
      (add_nonneg (mul_nonneg hb (sub_nonneg.mpr hx)) (mul_nonneg hc (sub_nonneg.mpr hy)))
      (add_nonneg (sq_nonneg (d-((1-c)*x+c*y)))
        (mul_nonneg (show 0 ≤ 3*c*(1-c)/4 by positivity) (sq_nonneg (x-y)))))
    dsimp [x,y,d,jump] at loss
    dsimp [G,step]
    linarith only [loss]
  have shift : ∑ i, G (i-1) = ∑ i, G i := (Equiv.subRight (1 : ZMod (n+1))).sum_comp G
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, shift, sub_self, add_zero]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
