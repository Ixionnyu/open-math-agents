import OMAStatements.S_mo_147183
import Mathlib

/- Uses a direct quantitative bound on the Fourier kernel near zero.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/59deab57f005290c86fd1b8b1253f298833877a3/proofs/mo-147183.lean -/
open OMA.S_mo_147183 MeasureTheory Set Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_147183.main := by
  intro R ε hR he
  let a := ε / (2*R)
  have ha : 0 < a := by dsimp [a]; positivity
  let s := Icc (-a) a
  let c := (2*a)⁻¹
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  let g := s.indicator (fun _ : ℝ => c)
  have hg : Integrable g := (integrableOn_const (s := s) (C := c) (by simp [s])).integrable_indicator measurableSet_Icc
  have hmass : ∫ w : ℝ, g w = 1 := by
    simp [g,s,c,integral_indicator measurableSet_Icc, Real.volume_real_Icc, sub_neg_eq_add, ← two_mul, max_eq_left (by linarith : 0 ≤ 2*a)]; field_simp
  have hmassC : (∫ w : ℝ, (g w : ℂ)) = 1 := by rw [integral_complex_ofReal (f := g), hmass]; rfl
  have hnon : ∀ w, 0 ≤ g w := fun w => indicator_nonneg (fun _ _ => hc0) w
  refine ⟨g,hg,hnon,?_,?_,?_⟩
  · intro w; simp [g,s, indicator, Set.mem_Icc, neg_le, and_comm]
  · simpa [ft] using hmassC
  · intro t ht
    have hi : Integrable (fun w : ℝ => (g w : ℂ) * Complex.exp (Complex.I * w * t)) := by
      apply Integrable.mono' hg
      · exact hg.ofReal.aestronglyMeasurable.mul (by fun_prop)
      · filter_upwards with w; simp [Complex.norm_exp,abs_of_nonneg (hnon w)]
    have hgC : Integrable (fun w => (g w : ℂ)) := hg.ofReal
    rw [ft, ← hmassC, ← integral_sub hi hgC]
    apply lt_of_le_of_lt (norm_integral_le_integral_norm _) _
    calc
      _ ≤ ∫ w : ℝ, g w * (ε/2) := by
        apply integral_mono (hi.sub hgC).norm (hg.mul_const _)
        intro w
        change ‖(g w : ℂ) * Complex.exp (Complex.I * (w : ℂ) * t) - (g w : ℂ)‖ ≤ g w * (ε/2)
        rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnon w)]
        by_cases hw : w ∈ s
        · apply mul_le_mul_of_nonneg_left _ (hnon w)
          calc
            _ ≤ |w*t| := by
              simpa [Real.norm_eq_abs, Complex.ofReal_mul, mul_assoc] using
                (Real.norm_exp_I_mul_ofReal_sub_one_le (x := w*t))
            _ ≤ a*R := by
              rw [abs_mul]
              exact mul_le_mul (abs_le.mpr hw) ht (abs_nonneg _) ha.le
            _ = ε/2 := by dsimp [a]; field_simp
        · simp [g, hw]
      _ < ε := by rw [integral_mul_const, hmass]; nlinarith
