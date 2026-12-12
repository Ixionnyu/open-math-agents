import OMAStatements.S_arxiv_2610_06141
import Mathlib

/-!
# Projection constants from pairwise bounds on unit vectors

Beata Deregowska and Barbara Lewandowska, Conjecture 1.1 in
https://arxiv.org/pdf/2610.06141 (p. 3). The projection argument below
uses Proposition 2.1 of their follow-up https://arxiv.org/pdf/2612.13590.
Their Theorem 3.1 gives H1. The stronger pairwise estimate in H2 is
needed only away from 1. Thanks to @hjamet, board note 2457234, for
pointing to the follow-up and the idea of iterating the estimate.

No minimizing projection is required. A lower bound on every projection
norm passes directly to the infimum. In the other direction, a strict
distance bound gives unit vectors by rescaling the images of the coordinate
vectors. Iterating through 21/11, 11/6 and 3/2 yields the desired bound for
projection constants below 242/237 using H1 alone.
-/

namespace OMA.R_arxiv_2610_06141_R2

open OMA.S_arxiv_2610_06141

variable {N n : ℕ} {V : Submodule ℝ (Fin N → ℝ)} {c : ℝ}

/-- The two sign choices control the sum of absolute values at each coordinate. -/
private lemma pair_coord {u v : V} (hp : ‖u + v‖ ≤ c) (hm : ‖u - v‖ ≤ c)
    (t : Fin N) : |u.val t| + |v.val t| ≤ c := by
  have hp' : |u.val t + v.val t| ≤ c := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((u + v : V) : Fin N → ℝ) t).trans hp
  have hm' : |u.val t - v.val t| ≤ c := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((u - v : V) : Fin N → ℝ) t).trans hm
  rw [abs_le] at hp' hm'
  rw [abs_eq_max_neg, abs_eq_max_neg]
  grind

/-- At each coordinate at most one vector can exceed the threshold c/2.
Keep just its signed excess, so the resulting map has disjoint columns. -/
private lemma clipping (hc : 0 < c) (hc' : c < 2)
    (v : Fin n → V) (hu : ∀ i, ‖v i‖ = 1)
    (hp : ∀ i j, i ≠ j → ‖v i + v j‖ ≤ c ∧ ‖v i - v j‖ ≤ c) :
    ∃ A : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ), ∀ x,
      ‖A x‖ ≤ (1 - c/2) * ‖x‖ ∧
      ∀ i, ‖x i • (v i).val - A x‖ ≤ c/2 * ‖x‖ := by
  have rows : ∀ t : Fin N, ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x,
      |f x| ≤ (1 - c/2) * ‖x‖ ∧ ∀ i, |x i * (v i).val t - f x| ≤ c/2 * ‖x‖ := by
    intro t
    by_cases h : ∃ j, c/2 < |(v j).val t|
    · obtain ⟨j, hj⟩ := h
      let a := (v j).val t
      let b := if 0 ≤ a then a - c/2 else a + c/2
      have ha : |a| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (v j).val t).trans (hu j).le
      change c/2 < |a| at hj
      have hb : |b| = |a| - c/2 ∧ |a - b| = c/2 := by
        unfold b
        split <;> simp only [abs_eq_max_neg] at * <;> grind
      refine ⟨b • (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ), ?_⟩
      intro x
      change |b * x j| ≤ _ ∧ ∀ i, |x i * (v i).val t - b * x j| ≤ _
      have hx (i : Fin n) : |x i| ≤ ‖x‖ := by simpa using norm_le_pi_norm x i
      constructor
      · rw [abs_mul]
        exact mul_le_mul (by linarith [hb.1]) (hx j) (abs_nonneg _) (by linarith)
      intro i
      by_cases he : i = j
      · subst i
        change |x j * a - b * x j| ≤ _
        rw [mul_comm (x j), ← sub_mul, abs_mul, hb.2]
        exact mul_le_mul_of_nonneg_left (hx j) (by linarith)
      have bound := pair_coord (hp i j he).1 (hp i j he).2 t
      change |(v i).val t| + |a| ≤ c at bound
      calc
        _ ≤ |x i * (v i).val t| + |b * x j| := abs_sub _ _
        _ ≤ |(v i).val t| * ‖x‖ + |b| * ‖x‖ := by
          rw [abs_mul, abs_mul, mul_comm |x i|]
          exact add_le_add (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [hb.1]) (norm_nonneg _)
    · push Not at h
      refine ⟨0, fun x => ⟨?_, ?_⟩⟩
      · simpa using mul_nonneg (show 0 ≤ 1 - c/2 by linarith) (norm_nonneg x)
      intro i
      rw [LinearMap.zero_apply, sub_zero, abs_mul, mul_comm]
      exact mul_le_mul (h i) (by simpa using norm_le_pi_norm x i) (abs_nonneg _) (by linarith)
  choose f hf using rows
  refine ⟨LinearMap.pi f, fun x => ⟨?_, ?_⟩⟩
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))).mpr
    intro t
    rw [Real.norm_eq_abs]
    exact (hf t x).1
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro t
  rw [Real.norm_eq_abs]
  exact (hf t x).2 i

/-- Quantitative version of the finite-dimensional injectivity argument. -/
private lemma distortion {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u)
    (T : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] V)
    (hT : ∀ x, l * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ u * ‖x‖) :
    distanceToSupSpace V * l ≤ u := by
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have := (hT x).1
    rw [hx, norm_zero] at this
    exact (mul_pos hl (norm_pos_iff.mpr hn)).not_ge this
  have surj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp inj
  let e := (LinearEquiv.ofBijective T ⟨inj, surj⟩).toContinuousLinearEquiv
  have upper : ‖e.toContinuousLinearMap‖ ≤ u :=
    ContinuousLinearMap.opNorm_le_bound _ hu (fun x => (hT x).2)
  have lower : ‖e.symm.toContinuousLinearMap‖ ≤ 1 / l := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    have low : l * ‖e.symm y‖ ≤ ‖e (e.symm y)‖ := (hT _).1
    rw [e.apply_symm_apply] at low
    change ‖e.symm y‖ ≤ _
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hl, mul_comm]
    exact low
  have hdist : distanceToSupSpace V ≤
      ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ := by
    refine csInf_le ⟨0, ?_⟩ ⟨e.symm, rfl⟩
    rintro r ⟨f, rfl⟩
    positivity
  apply (le_div_iff₀ hl).mp
  refine hdist.trans ?_
  rw [← one_mul u, ← div_mul_eq_mul_div]
  exact mul_le_mul lower upper e.toContinuousLinearMap.opNorm_nonneg (by positivity)

/-- Proposition 2.1, in a form also valid when the left factor is nonpositive. -/
private lemma projection_estimate (hc : 0 < c) (hc' : c < 2)
    (v : Fin (Module.finrank ℝ V) → V) (hu : ∀ i, ‖v i‖ = 1)
    (hp : ∀ i j, i ≠ j → ‖v i + v j‖ ≤ c ∧ ‖v i - v j‖ ≤ c) :
    (2 - c * projectionConstant V) * distanceToSupSpace V ≤
      (2 - c) * projectionConstant V := by
  let d := distanceToSupSpace V
  have hd : 0 ≤ d := by
    refine Real.sInf_nonneg ?_
    rintro r ⟨f, rfl⟩
    positivity
  obtain ⟨A, hA⟩ := clipping hc hc' v hu hp
  have hpos : 0 < 2 - c + c * d := by nlinarith
  suffices 2 * d / (2 - c + c * d) ≤ projectionConstant V by
    rw [div_le_iff₀ hpos] at this
    change (2 - c * _) * d ≤ _
    linarith
  apply le_csInf
  · obtain ⟨W, hW⟩ := V.exists_isCompl
    exact ⟨_, (V.projectionOnto W hW).toContinuousLinearMap,
      Submodule.projectionOnto_apply_left hW, rfl⟩
  rintro r ⟨P, hP, rfl⟩
  rw [div_le_iff₀ hpos]
  by_cases small : 0 < 1 - ‖P‖ * (c/2)
  · let T := P.toLinearMap.comp A
    have est : d * (1 - ‖P‖ * (c/2)) ≤ ‖P‖ * (1 - c/2) := by
      refine distortion small (mul_nonneg P.opNorm_nonneg (by linarith)) T ?_
      intro x
      constructor
      · have hb : ‖x‖ ≤ ‖P‖ * (c/2 * ‖x‖) + ‖T x‖ := by
          apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
          intro i
          have h := (P.le_opNorm (x i • (v i).val - A x)).trans
            (mul_le_mul_of_nonneg_left ((hA x).2 i) P.opNorm_nonneg)
          rw [map_sub, map_smul, hP] at h
          calc
            ‖x i‖ = ‖x i • v i‖ := by rw [norm_smul, hu, mul_one]
            _ ≤ ‖x i • v i - P (A x)‖ + ‖P (A x)‖ := norm_le_norm_sub_add _ _
            _ ≤ _ := add_le_add h le_rfl
        linarith
      · rw [mul_assoc]
        exact (P.le_opNorm (A x)).trans
          (mul_le_mul_of_nonneg_left (hA x).1 P.opNorm_nonneg)
    linarith
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt small) hd,
      mul_nonneg P.opNorm_nonneg (sub_nonneg.mpr hc'.le)]

/-- A strict distance bound gives a new pairwise bound by normalizing the
images of the coordinate vectors. The isomorphism need not attain the infimum. -/
private lemma unit_vectors (h : distanceToSupSpace V < c) :
    ∃ v : Fin (Module.finrank ℝ V) → V, (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, i ≠ j → ‖v i + v j‖ ≤ c ∧ ‖v i - v j‖ ≤ c := by
  let m := Module.finrank ℝ V
  have ne : {r : ℝ | ∃ T : V ≃L[ℝ] (Fin m → ℝ),
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ = r}.Nonempty := by
    let e := (LinearEquiv.ofFinrankEq (R := ℝ) V (Fin m → ℝ) (by simp [m])).toContinuousLinearEquiv
    exact ⟨_, e, rfl⟩
  obtain ⟨r, ⟨T, rfl⟩, hT⟩ := exists_lt_of_csInf_lt ne h
  let e (i : Fin m) : Fin m → ℝ := Pi.single i 1
  let u (i : Fin m) := T.symm (e i)
  have he (i : Fin m) : 1 ≤ ‖e i‖ := by
    simpa [e] using norm_le_pi_norm (e i) i
  have hnorm (i : Fin m) : 1 ≤ ‖T.toContinuousLinearMap‖ * ‖u i‖ := by
    have hh : ‖T (T.symm (e i))‖ ≤ ‖T.toContinuousLinearMap‖ * ‖u i‖ :=
      T.toContinuousLinearMap.le_opNorm _
    rw [T.apply_symm_apply] at hh
    exact (he i).trans hh
  have pos (i : Fin m) : 0 < ‖u i‖ := by
    by_contra! hle
    linarith [hnorm i, mul_nonpos_of_nonneg_of_nonpos T.toContinuousLinearMap.opNorm_nonneg hle]
  let a (i : Fin m) := ‖u i‖⁻¹
  have ha (i : Fin m) : |a i| ≤ ‖T.toContinuousLinearMap‖ := by
    rw [abs_of_pos (show 0 < a i from inv_pos.mpr (pos i)), show a i = 1 / ‖u i‖ by simp [a]]
    exact (div_le_iff₀ (pos i)).mpr (hnorm i)
  refine ⟨fun i => a i • u i, ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pos i))]
    exact inv_mul_cancel₀ (pos i).ne'
  intro i j hij
  have comb (b : ℝ) (hb : |b| ≤ ‖T.toContinuousLinearMap‖) :
      ‖a i • u i + b • u j‖ ≤ c := by
    have bound : ‖a i • e i + b • e j‖ ≤ ‖T.toContinuousLinearMap‖ := by
      apply (pi_norm_le_iff_of_nonneg T.toContinuousLinearMap.opNorm_nonneg).mpr
      intro k
      by_cases hki : k = i
      · subst k
        simpa [e, Pi.single_apply, hij] using ha i
      by_cases hkj : k = j
      · subst k
        simpa [e, Pi.single_apply, hij.symm] using hb
      simp [e, hki, hkj]
    calc
      _ = ‖T.symm (a i • e i + b • e j)‖ := by rw [map_add, map_smul, map_smul]
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖a i • e i + b • e j‖ :=
        T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := (mul_le_mul_of_nonneg_left bound T.symm.toContinuousLinearMap.opNorm_nonneg).trans (by rw [mul_comm]; exact hT.le)
  exact ⟨comb _ (ha j), by simpa [sub_eq_add_neg] using comb (-a j) (by simpa using ha j)⟩

/-- Deregowska and Lewandowska, arXiv:2612.13590, Theorem 3.1 (p. 8).
This geometric result uses no projection hypothesis. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ →
    ∃ v : Fin (Module.finrank ℝ V) → V, (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, i ≠ j → ‖v i + v j‖ ≤ 21 / 11 ∧ ‖v i - v j‖ ≤ 21 / 11

/-- Only the remaining interval requires a sharper geometric construction.
Linear independence of the unit vectors is unnecessary. -/
def H2 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ →
    242 / 237 ≤ projectionConstant V → projectionConstant V < 4 / 3 →
    ∃ v : Fin (Module.finrank ℝ V) → V, (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, i ≠ j → ‖v i + v j‖ ≤ 3 / 2 ∧ ‖v i - v j‖ ≤ 3 / 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_06141.main := by
  intro h₁ h₂ N V hV
  dsimp only
  intro hlt
  have vectors : ∃ v : Fin (Module.finrank ℝ V) → V, (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, i ≠ j → ‖v i + v j‖ ≤ 3 / 2 ∧ ‖v i - v j‖ ≤ 3 / 2 := by
    rcases lt_or_ge (projectionConstant V) (242 / 237) with small | large
    · obtain ⟨v, hunit, hpair⟩ := h₁ N V hV
      have first : distanceToSupSpace V < 11 / 6 := by
        have h := projection_estimate (c := 21/11) (by norm_num) (by norm_num) v hunit hpair
        by_contra! hbad
        linarith [mul_le_mul_of_nonneg_left hbad
          (show 0 ≤ 2 - 21/11 * projectionConstant V by linarith)]
      obtain ⟨w, hw, hw'⟩ := unit_vectors first
      have second : distanceToSupSpace V < 3 / 2 := by
        have h := projection_estimate (c := 11/6) (by norm_num) (by norm_num) w hw hw'
        by_contra! hbad
        linarith [mul_le_mul_of_nonneg_left hbad
          (show 0 ≤ 2 - 11/6 * projectionConstant V by linarith)]
      exact unit_vectors second
    · exact h₂ N V hV large hlt
  obtain ⟨u, hu, hp⟩ := vectors
  have h := projection_estimate (c := 3/2) (by norm_num) (by norm_num) u hu hp
  apply (le_div_iff₀ (by linarith : 0 < 4 - 3 * projectionConstant V)).mpr
  linarith

end OMA.R_arxiv_2610_06141_R2
