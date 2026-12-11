import OMAStatements.S_mse_4893052

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/658c0fed6c010f7e84eab6773480cc8cfcc2c506/proofs/mse-4893052.lean

-- The squaring argument is due to connoranderson (team notes 94310
-- and 94680), submitted as a companion by CubeJerry in PR #29943.
open MeasureTheory OMA.S_mse_4893052

-- One common scaling factor works in all three cyclic orders.
private lemma side (u v w : Circle) {d : ℝ} (hd : d ≠ 0) (he : denominator u v w = d) :
    chord (v^2) (w^2) = (d/2)*tangentSide u v w := by
  subst d
  obtain ⟨huv, -, hwu⟩ : (u:ℂ)+v ≠ 0 ∧ (v:ℂ)+w ≠ 0 ∧ (w:ℂ)+u ≠ 0 := by
    simpa [denominator,not_or,and_assoc] using hd
  have huw : (u:ℂ)+w ≠ 0 := by rwa [add_comm]
  have h : (((u:ℂ)+v)*(v+w)*(w+u))*(meetTangents u v-meetTangents u w) =
      2*(u:ℂ)^2*((v:ℂ)^2-(w:ℂ)^2) := by
    unfold meetTangents
    field_simp
    ring
  have hn := congrArg norm h
  simp only [norm_mul,norm_pow,Circle.norm_coe,one_pow,mul_one,Complex.norm_ofNat] at hn
  unfold chord tangentSide denominator
  simp only [Circle.coe_pow]
  linarith

private lemma shape (z : Sample) :
    inscribed (fun i => z i ^ 2) = tangential z := by
  let d := denominator (z 0) (z 1) (z 2)
  unfold inscribed tangential
  by_cases hd : d = 0
  · -- Opposite points become equal on squaring, so both shapes vanish.
    rw [if_pos hd]
    simp only [d,denominator,mul_eq_zero] at hd
    rcases hd with (h|h)|h <;> simp [ratios,chord,Circle.coe_pow,sq_sub_sq,h]
  · rw [if_neg hd, side _ _ _ hd rfl,
      side (z 1) (z 2) (z 0) hd (by unfold d denominator; ring),
      side (z 2) (z 0) (z 1) hd (by unfold d denominator; ring)]
    have hn : d / 2 ≠ 0 := by positivity
    simp [ratios,←mul_add,mul_div_mul_left _ _ hn,hn]

theorem OMA.solution : type_of% @OMA.S_mse_4893052.main := by
  intro μ _ _
  have sq : MeasurePreserving (fun z : Circle => z^2) μ μ := by
    refine MonoidHom.measurePreserving (f := powMonoidHom (α := Circle) 2)
      (continuous_pow 2) ?_ rfl
    intro z
    obtain ⟨a,rfl⟩ := Circle.exp_surjective z
    refine ⟨Circle.exp (a/2), ?_⟩
    change Circle.exp (a/2)^2 = Circle.exp a
    rw [← Circle.exp_nsmul,two_nsmul,add_halves]
  have hi : Measurable inscribed := by
    unfold inscribed ratios chord
    apply Measurable.ite
    · apply measurableSet_eq_fun <;> fun_prop
    · fun_prop
    · fun_prop
  have hm := measurePreserving_pi (fun _ : Fin 3 => μ) (fun _ => μ) (fun _ => sq)
  rw [← show inscribed ∘ (fun z : Sample => fun i => z i ^ 2) = tangential from funext shape,
    ← Measure.map_map hi hm.measurable, hm.map_eq]
