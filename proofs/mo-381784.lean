import OMAStatements.S_mo_381784

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/fed25fef9d3f908a27d7e318c88682d610854df7/proofs/mo-381784.lean

open OMA.S_mo_381784

-- Factor the eighth-degree coefficient using the cosine-law numerator and bc.
private def Fpoly (a b c : ℝ) : ℝ :=
  let D := b^2 + c^2 - a^2
  (D^2 - (b*c)^2) * (D^2 - 4*(b*c)^2 + 3*a*b*c*(b+c-a))

theorem OMA.solution : type_of% @OMA.S_mo_381784.main := by
  intro a b ha hb h1 h2 h3 hab hb1 ha1
  let R := 3 * (a + b + 1) * (-a + b + 1) * (a - b + 1) * (a + b - 1)
  have hn : 0 ≤ R := by
    have h : 0 < -a + b + 1 := by linarith
    have k : 0 < a - b + 1 := by linarith
    have l := sub_pos.mpr h1
    unfold R
    positivity
  -- The symmetric cubic is a sum of positive terms by the triangle inequalities.
  let P := a^2 * (b + 1 - a) + b^2 * (1 + a - b) + (a + b - 1) + a*b
  let d := -3 * (a - b) * (b - 1) * (1 - a) * (a + b + 1) * P
  let u := (b - 1) * Fpoly a b 1
  let v := (1 - a) * Fpoly b 1 a
  let w := (a - b) * Fpoly 1 a b
  -- After substituting the Fermat point, the residual is a multiple of s² - R.
  have ferm (s : ℝ) (hs : s^2 = R) : onCircle a b 1 d u v w (fermat a b 1 s) := by
    unfold onCircle fermat fermatCoord
    unfold R at hs
    linear_combination (norm := (dsimp [d, u, v, w, P, Fpoly]; ring))
      (d * (3*a^2*b^2) - (a^2 + b^2 + 1) * (u*a^2 + v*b^2 + w)) * hs
  refine ⟨?_, d, u, v, w, ?_, ?_, ?_, ferm _ (Real.sq_sqrt hn),
    ferm _ ((neg_sq _).trans (Real.sq_sqrt hn))⟩
  · unfold reflectedConcurrent x79
    constructor <;> ring
  · have hp : 0 < P := by
      have := sub_pos.mpr h1
      have := sub_pos.mpr h2
      have := sub_pos.mpr h3
      unfold P
      positivity
    have hsum : 0 < a + b + 1 := by positivity
    simp [d, sub_ne_zero.mpr hab, sub_ne_zero.mpr hb1, sub_ne_zero.mpr ha1.symm,
      hp.ne', hsum.ne']
  · unfold onCircle
    dsimp [d, u, v, w, P, Fpoly]
    ring
  · unfold onCircle x79 sideExpr
    dsimp [d, u, v, w, P, Fpoly]
    ring
