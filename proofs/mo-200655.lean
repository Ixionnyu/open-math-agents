import OMAStatements.S_mo_200655
import Mathlib

/- Gets Gaussian summability from the square-index subsequence and uses the uniform Cauchy criterion.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/810865eacec5a2b245abcc985a8be8f7115639ee/proofs/mo-200655.lean -/

open Filter Set OMA.S_mo_200655

theorem OMA.solution : type_of% @OMA.S_mo_200655.main := by
  have hunif (f : ℝ → ℝ) :
      (∃ g, TendstoUniformlyOn (partialSum f) g atTop (Ioi 0)) ↔ ∀ x > 0, f x = 0 := by
    constructor
    · rintro ⟨g, hg⟩ y hy
      by_contra hne
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hg.uniformCauchySeqOn
        |f y| (abs_pos.mpr hne)
      let x := y / ((N : ℝ) + 1)
      have hx : x ∈ Ioi (0 : ℝ) := div_pos hy (by positivity)
      have hyx : ((N : ℝ) + 1) * x = y := by dsimp [x]; field_simp
      have hdiff : partialSum f (N + 1) x - partialSum f N x = 2 * f y := by
        simp only [partialSum, Finset.sum_range_succ, hyx]
        ring
      have hsmall := hN (N + 1) (Nat.le_succ N) N le_rfl x hx
      rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsmall
      linarith [abs_nonneg (f y)]
    · intro hf
      refine ⟨fun _ => f 0, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
      intro e he
      filter_upwards with N x hx
      have hsum : (∑ k ∈ Finset.range N, f (((k : ℝ) + 1) * x)) = 0 :=
        Finset.sum_eq_zero fun k _ => hf _ (mul_pos (by positivity) hx)
      simpa [partialSum, hsum] using he
  refine ⟨hunif, fun μ hμ => ⟨?_, ?_⟩⟩
  · intro x hx
    let G (y : ℝ) := y ^ 2 * Real.exp (-(Real.pi ^ 2) * y ^ 2)
    have hG (a : ℝ) (ha : 0 < a) : Summable (fun k : ℕ => G (((k : ℝ) + 1) * a)) := by
      have hr : 0 < Real.pi ^ 2 * a ^ 2 := by positivity
      have hinj : Function.Injective (fun k : ℕ => (k + 1)^2) :=
        ((Nat.pow_left_strictMono (by decide : 2 ≠ 0)).comp (strictMono_id.add_const 1)).injective
      refine (((Real.summable_pow_mul_exp_neg_nat_mul 1 hr).comp_injective hinj).mul_left (a^2)).congr ?_
      intro k
      simp only [Function.comp_apply, G, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_one]
      ring_nf
    refine ((hG x hx).sub ((hG (μ * x) (mul_pos hμ hx)).mul_left μ)).congr fun k => ?_
    simp only [gaussianDifference, G]
    ring_nf
  · rw [hunif]
    constructor
    · intro hf
      let H (x : ℝ) :=
        Real.exp (-(Real.pi ^ 2) * x ^ 2) -
          μ ^ 3 * Real.exp (-(Real.pi ^ 2) * μ ^ 2 * x ^ 2)
      have hclosed : IsClosed {x | H x = 0} := isClosed_eq (by dsimp [H]; fun_prop) continuous_const
      have hzero (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : H x = 0 := by
        have he : gaussianDifference μ x = x ^ 2 * H x := by
          dsimp [gaussianDifference, H]
          ring
        have hp : x ^ 2 * H x = 0 := he.symm.trans (hf x hx)
        exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (ne_of_gt hx))
      have hzero_at_origin : H 0 = 0 :=
        closure_minimal (fun x hx => hzero x hx) hclosed (by simp [closure_Ioi])
      have hsub : 1 - μ ^ 3 = 0 := by simpa [H] using hzero_at_origin
      have hpow : μ ^ 3 = (1 : ℝ) ^ 3 := by simpa using (sub_eq_zero.mp hsub).symm
      exact (pow_left_inj₀ hμ.le zero_le_one (by decide : 3 ≠ 0)).mp hpow
    · rintro rfl x _
      simp [gaussianDifference]
