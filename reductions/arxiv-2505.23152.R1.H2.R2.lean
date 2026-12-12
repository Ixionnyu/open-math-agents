import OMAReductions.R_arxiv_2505_23152_R1
import Mathlib

/-!
# Quadratic certificates for random permutation sweeps

Kim, Lee and Yun, https://arxiv.org/pdf/2505.23152, Conjecture 4.1.
The weight approach is motivated by @jamesrandolph31-maker's notes 2195753
and 2201309 on the arxiv-2505.23152 board. We allow any symmetric weight
and an arbitrarily small relaxation of the target rate.

Reversing the permutation makes the averaged tensor map self-adjoint. Its
norm bound is equivalent to existence of the relaxed quadratic certificates.
For sufficiency, any energy dominating the squared norm bounds all bilinear
eigenfunctions under iteration. For necessity, a contraction constructs the
weight as a convergent sum of positive forms. No weight at the limiting
rate is needed.
-/

namespace OMA.R_arxiv_2505_23152_R1_H2_R2

open Matrix Finset Filter
open scoped Kronecker MatrixOrder Topology RealInnerProductSpace NNReal

/-- Reversal pairs each summand with its transpose. -/
private lemma reversal {n : ℕ} (P : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i, (P i).IsHermitian) (a : ℝ) :
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    (a • ∑ p, T p ⊗ₖ T p).IsHermitian := by
  intro T
  have rev (p : Equiv.Perm (Fin n)) :
      List.ofFn (fun i => P ((p * (Fin.revPerm : Equiv.Perm (Fin n))) i)) =
      (List.ofFn fun i => P (p i)).reverse := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [List.getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm]
  have hT (p : Equiv.Perm (Fin n)) : (T p)ᴴ = T (p * (Fin.revPerm : Equiv.Perm (Fin n))) := by
    change (List.ofFn fun i => P (p i)).reverse.prodᴴ = _
    have ht (i) : (P i)ᴴ = P i := hP i
    simp only [T, conjTranspose_list_prod, List.map_reverse, List.reverse_reverse,
      rev, List.map_ofFn, Function.comp_def, ht]
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, star_trivial, conjTranspose_sum]
  simp_rw [conjTranspose_kronecker, hT]
  exact congrArg (a • ·) (Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n)))
    (fun p => T p ⊗ₖ T p))

/-- Pass from a bound on all real eigenvalues to the operator norm. -/
private lemma spectral_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (hL : L.toLinearMap.IsSymmetric)
    (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ (μ : ℝ) (z : E), z ≠ 0 → L z = μ • z → |μ| ≤ r) :
    ‖L‖ ≤ r := by
  let e := hL.eigenvectorBasis rfl
  let t := hL.eigenvalues rfl
  have hev (i) : L (e i) = t i • e i :=
    hL.apply_eigenvectorBasis rfl i
  refine L.opNorm_le_bound hr fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow, ← e.sum_sq_inner_right, ← e.sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (t i) ^ 2 ≤ r ^ 2 :=
    sq_le_sq.mpr ((h (t i) _ (e.orthonormal.ne_zero i) (hev i)).trans (le_abs_self _))
  have hs : ⟪e i, L x⟫ = ⟪L (e i), x⟫ := (hL (e i) x).symm
  rw [hs, hev, real_inner_smul_left, mul_pow]
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

/-- Iteration of an energy bound controls any eigenfunction. -/
private lemma energy_bound {X J : Type} [Fintype J] (T : J → X → X) (a c : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (q : X → ℝ)
    (hstep : ∀ x, a * ∑ j, q (T j x) ≤ c * q x)
    (μ : ℝ) (f : X → X → ℝ) (hf : ∀ x y, a * ∑ j, f (T j x) (T j y) = μ * f x y)
    (B : ℝ) (hB : 0 ≤ B) (hdom : ∀ x y, |f x y| ≤ B * (q x + q y))
    (hne : ¬ ∀ x y, f x y = 0) : |μ| ≤ c := by
  by_contra! h
  have hp := lt_of_le_of_lt hc h
  let d := c / |μ|
  have hd : 0 ≤ d := div_nonneg hc hp.le
  have hd1 : d < 1 := (div_lt_one hp).mpr h
  have bound (k : ℕ) (x y : X) : |f x y| ≤ d ^ k * B * (q x + q y) := by
    induction k generalizing x y with
    | zero => simpa using hdom x y
    | succ k ih =>
      apply le_of_mul_le_mul_left _ hp
      calc
        _ = a * |∑ j, f (T j x) (T j y)| := by
          rw [← abs_mul, ← hf, abs_mul, abs_of_nonneg ha]
        _ ≤ a * ∑ j, d ^ k * B * (q (T j x) + q (T j y)) := by
          exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun j _ => ih _ _)) ha
        _ = d ^ k * B * (a * ∑ j, q (T j x) + a * ∑ j, q (T j y)) := by
          rw [← Finset.mul_sum, sum_add_distrib]
          ring
        _ ≤ d ^ k * B * (c * q x + c * q y) :=
          mul_le_mul_of_nonneg_left (add_le_add (hstep x) (hstep y))
            (mul_nonneg (pow_nonneg hd _) hB)
        _ = _ := by
          rw [pow_succ]
          have he : |μ| * d = c := mul_div_cancel₀ _ hp.ne'
          linear_combination -(d ^ k * B * (q x + q y)) * he
  apply hne
  intro x y
  have lim : Tendsto (fun k : ℕ => d ^ k * B * (q x + q y)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hd hd1).mul_const B).mul_const
      (q x + q y)
  exact abs_nonpos_iff.mp (ge_of_tendsto lim (Eventually.of_forall fun k => bound k x y))

/-- A strict upper bound on the norm gives a quadratic certificate by a
fixed point. Starting with the identity keeps every iterate above it. -/
private lemma quadratic_limit {X J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : J → X → X) (a c : ℝ)
    (ha : 0 ≤ a) (L : E →L[ℝ] E) (hc : ‖L‖ < c) (u : E) (v : X → E)
    (hu : ∀ x, 0 ≤ ⟪v x, u⟫)
    (hL : ∀ x z, ⟪v x, L z⟫ = a * ∑ j, ⟪v (T j x), z⟫) :
    ∃ z : E, (∀ x, ⟪v x, u⟫ ≤ ⟪v x, z⟫) ∧
      ∀ x, a * ∑ j, ⟪v (T j x), z⟫ ≤ c * ⟪v x, z⟫ := by
  let F (z : E) := u + c⁻¹ • L z
  have hc' := lt_of_le_of_lt (norm_nonneg _) hc
  let k : ℝ≥0 := ⟨c⁻¹ * ‖L‖, by positivity⟩
  have hf : ContractingWith k F := by
    refine ⟨?_, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    · change c⁻¹ * ‖L‖ < (1 : ℝ)
      rwa [inv_mul_lt_iff₀ hc', mul_one]
    · intro x y
      change ‖u + c⁻¹ • L x - (u + c⁻¹ • L y)‖ ≤ c⁻¹ * ‖L‖ * ‖x - y‖
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hc'), mul_assoc]
      exact mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity)
  have lower (n : ℕ) (x : X) : ⟪v x, u⟫ ≤ ⟪v x, F^[n] u⟫ := by
    induction n generalizing x with
    | zero => exact le_rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', F, inner_add_right, real_inner_smul_right, hL]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (mul_nonneg ha (sum_nonneg fun j _ => (hu _).trans (ih _))))
  let z := hf.fixedPoint F
  refine ⟨z, fun x => ?_, fun x => ?_⟩
  · have hl := tendsto_const_nhds.inner (𝕜 := ℝ) (x := v x) (hf.tendsto_iterate_fixedPoint u)
    exact ge_of_tendsto hl (Eventually.of_forall fun n => lower n x)
  · have he : z = u + c⁻¹ • L z := (hf.fixedPoint_isFixedPt : F z = z).symm
    have hh := congrArg (fun y => ⟪v x, y⟫) he
    simp only [inner_add_right, real_inner_smul_right, hL] at hh
    rw [hh, mul_add, mul_inv_cancel_left₀ hc'.ne']
    exact le_add_of_nonneg_left (mul_nonneg hc'.le (hu x))

/-- Test the Kronecker map against a rank-one tensor. -/
private lemma transport {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    (T : J → Matrix ι ι ℝ) (a : ℝ)
    (hK : (a • ∑ j, T j ⊗ₖ T j).IsHermitian) :
    let K := a • ∑ j, T j ⊗ₖ T j
    let V (x y : ι → ℝ) : EuclideanSpace ℝ (ι × ι) :=
      WithLp.toLp 2 fun p => x p.1 * y p.2
    ∀ x y z, ⟪V x y, K.toEuclideanLin z⟫ =
      a * ∑ j, ⟪V (T j *ᵥ x) (T j *ᵥ y), z⟫ := by
  intro K V x y z
  have act : K.toEuclideanLin (V x y) = a • ∑ j, V (T j *ᵥ x) (T j *ᵥ y) := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_smul, WithLp.ofLp_sum]
    change K *ᵥ (V x y).ofLp = _
    dsimp only [K]
    rw [smul_mulVec, sum_mulVec]
    refine congrArg (a • ·) (sum_congr rfl fun j _ => ?_)
    funext p
    obtain ⟨r, s⟩ := p
    simp only [V, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
      Finset.sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [← (isSymmetric_toEuclideanLin_iff.mpr hK) (V x y) z, act, real_inner_smul_left,
    sum_inner]

/-- Exact characterization by n-dimensional weights with arbitrarily small slack. -/
theorem weight_iff {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    (T : J → Matrix ι ι ℝ) (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hK : (a • ∑ j, T j ⊗ₖ T j).IsHermitian) :
    ‖(a • ∑ j, T j ⊗ₖ T j).toEuclideanLin.toContinuousLinearMap‖ ≤ r ↔
      ∀ c : ℝ, r < c → ∃ W : Matrix ι ι ℝ, W.IsSymm ∧
        (∀ x : ι → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ W *ᵥ x) ∧
        ∀ x : ι → ℝ, a * ∑ j, (T j *ᵥ x) ⬝ᵥ W *ᵥ (T j *ᵥ x) ≤ c * (x ⬝ᵥ W *ᵥ x) := by
  let L := (a • ∑ j, T j ⊗ₖ T j).toEuclideanLin.toContinuousLinearMap
  let V (x y : ι → ℝ) : EuclideanSpace ℝ (ι × ι) :=
    WithLp.toLp 2 fun p => x p.1 * y p.2
  have act (x y : ι → ℝ) (z : EuclideanSpace ℝ (ι × ι)) :
      ⟪V x y, L z⟫ = a * ∑ j, ⟪V (T j *ᵥ x) (T j *ᵥ y), z⟫ :=
    transport T a hK x y z
  have scalar (x y : ι → ℝ) (z : EuclideanSpace ℝ (ι × ι)) :
      ⟪V x y, z⟫ = ∑ i, ∑ j, z (i,j) * (x i * y j) := by
    simp [V, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]
  have quad (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg (x i)
  constructor
  · intro hn c hc
    let u : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0
    have hu (x : ι → ℝ) : ⟪V x x, u⟫ = x ⬝ᵥ x := by simp [scalar, u, dotProduct, ite_mul]
    obtain ⟨z, hlow, hstep⟩ := quadratic_limit (fun j x => T j *ᵥ x) a c ha L
      (hn.trans_lt hc) u (fun x => V x x)
      (fun x => by rw [hu]; exact quad _) (fun x => act x x)
    let W := Matrix.of fun i j => (z (i,j) + z (j,i)) / 2
    have he (x : ι → ℝ) : x ⬝ᵥ W *ᵥ x = ⟪V x x, z⟫ := by
      rw [scalar]
      calc
        _ = (∑ i, ∑ j, (z (i,j) * (x i * x j) + z (j,i) * (x j * x i))) / 2 := by
          simp only [W, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_div]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        _ = _ := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun i j => z (j,i) * (x j * x i))]
          ring
    refine ⟨W, ?_, ?_, ?_⟩
    · unfold Matrix.IsSymm
      ext i j
      simp [W, add_comm]
    · intro x
      rw [he, ← hu]
      exact hlow x
    · intro x
      simp_rw [he]
      exact hstep x
  · intro h
    change ‖L‖ ≤ r
    by_contra! hnr
    obtain ⟨c, hc, hcl⟩ := exists_between hnr
    obtain ⟨W, _, hw, hs⟩ := h c hc
    let q (x : ι → ℝ) := x ⬝ᵥ W *ᵥ x
    apply hcl.not_ge
    refine spectral_bound L (isSymmetric_toEuclideanLin_iff.mpr hK) c
      (hr.trans hc.le) fun μ z hz he => ?_
    refine energy_bound (fun j x => T j *ᵥ x) a c ha (hr.trans hc.le) q hs μ
      (fun x y => ⟪V x y, z⟫) ?_ ‖z‖ (norm_nonneg _) ?_ ?_
    · intro x y
      rw [← act, he, real_inner_smul_right]
    · intro x y
      have hh : ‖V x y‖ ^ 2 = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        simp only [V, dotProduct, Finset.sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      have hxy : ‖V x y‖ ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
        nlinarith [sq_nonneg (x ⬝ᵥ x - y ⬝ᵥ y), quad x, quad y]
      exact (abs_real_inner_le_norm _ _).trans ((mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left (hxy.trans (add_le_add (hw x) (hw y))) (norm_nonneg _)))
    · intro allzero
      apply hz
      ext ⟨i,j⟩
      simpa [scalar, Pi.single_apply, ite_mul, mul_ite] using
        allzero (Pi.single i 1) (Pi.single j 1)

/-- A quadratic weight in the regime with a dimension-only rate. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (σ : ℝ),
    0 < n → (∀ i, A i i = 1) → 0 < σ → σ ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) σ →
    (1 - σ / (n : ℝ)) ^ (2 * n) ≤ (1 - 1 / (n : ℝ)) ^ n →
    let B := CFC.sqrt A
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    ∀ c : ℝ, (1 - 1 / (n : ℝ)) ^ n < c →
      ∃ W : Matrix (Fin n) (Fin n) ℝ, W.IsSymm ∧
        (∀ x : Fin n → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ W *ᵥ x) ∧
        ∀ x : Fin n → ℝ, (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ p, (T p *ᵥ x) ⬝ᵥ W *ᵥ (T p *ᵥ x) ≤ c * (x ⬝ᵥ W *ᵥ x)

/-- A quadratic weight in the regime controlled by the least eigenvalue. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (σ : ℝ),
    0 < n → (∀ i, A i i = 1) → 0 < σ → σ ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) σ →
    (1 - 1 / (n : ℝ)) ^ n < (1 - σ / (n : ℝ)) ^ (2 * n) →
    let B := CFC.sqrt A
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    ∀ c : ℝ, (1 - σ / (n : ℝ)) ^ (2 * n) < c →
      ∃ W : Matrix (Fin n) (Fin n) ℝ, W.IsSymm ∧
        (∀ x : Fin n → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ W *ᵥ x) ∧
        ∀ x : Fin n → ℝ, (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ p, (T p *ᵥ x) ⬝ᵥ W *ᵥ (T p *ᵥ x) ≤ c * (x ⬝ᵥ W *ᵥ x)

theorem main : H1 → H2 → OMA.R_arxiv_2505_23152_R1.H2 := by
  intro h1 h2 n A hA σ hn hdiag hp hl hm
  let B := CFC.sqrt A
  let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
    let u := B *ᵥ Pi.single i 1
    1 - vecMulVec u u
  let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
  let a := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹
  let s := (1 - 1 / (n : ℝ)) ^ n
  let t := (1 - σ / (n : ℝ)) ^ (2 * n)
  have hP (i) : (P i).IsHermitian := by
    unfold Matrix.IsHermitian
    ext j k
    simp [P, Matrix.one_apply, vecMulVec_apply, mul_comm, eq_comm]
  have hK : (a • ∑ p, T p ⊗ₖ T p).IsHermitian := reversal P hP a
  have hr : 0 ≤ max s t := le_trans (by dsimp [t]; exact Even.pow_nonneg (even_two_mul n) _)
    (le_max_right s t)
  apply (weight_iff T a (max s t) (by unfold a; positivity) hr hK).mpr
  rcases le_or_gt t s with h | h
  · rw [max_eq_left h]
    exact h1 n A hA σ hn hdiag hp hl hm h
  · rw [max_eq_right h.le]
    exact h2 n A hA σ hn hdiag hp hl hm h

end OMA.R_arxiv_2505_23152_R1_H2_R2
