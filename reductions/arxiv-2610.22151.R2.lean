import OMAStatements.S_arxiv_2610_22151
import Mathlib

/-!
# Simultaneous edge comparisons for Specht modules

Gil Alon, *Spectral comparison on Specht modules and mixing of the
interchange process*, Conjecture 1.5 (2), https://arxiv.org/pdf/2610.22151#page=2.
The tabloid span is written out from statements/arxiv-2610.22151.lean
because the source module makes its names private.

The comparison for all nonnegative rates is equivalent to an unweighted
transport problem. Each unit vector in the lower shape needs a single
mixture of vectors in the upper shape working for every transposition.
A separating functional recovers nonnegative edge rates from a failure
of this condition. Compactness and Carathéodory give exact mixtures with
at most one more vector than there are edges.
-/

namespace OMA.R_arxiv_2610_22151_R2

open OMA.S_arxiv_2610_22151 Finset

section Hull

variable {ι : Type} [Fintype ι] {S T : Set (ι → ℝ)}

/-- Carathéodory with a fixed finite index type for each support size. -/
private lemma mixture {x : ι → ℝ} :
    x ∈ convexHull ℝ S ↔ ∃ k : ℕ, k ≤ Fintype.card ι + 1 ∧
      ∃ (a : Fin k → ℝ) (v : Fin k → ι → ℝ), a ∈ stdSimplex ℝ (Fin k) ∧
        (∀ i, v i ∈ S) ∧ ∑ i, a i • v i = x := by
  constructor
  · intro hx
    obtain ⟨J, hJ, v, a, hv, ha, hp, hs, he⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    let e := (Fintype.equivFin J).symm
    refine ⟨Fintype.card J, ?_, a ∘ e, v ∘ e,
      ⟨fun i => (hp (e i)).le, (e.sum_comp a).trans hs⟩,
      fun i => hv (Set.mem_range_self _), (e.sum_comp (fun j => a j • v j)).trans he⟩
    cases isEmpty_or_nonempty J with
    | inl h => simp
    | inr h =>
      rw [← ha.finrank_vectorSpan_add_one, ← Module.finrank_pi ℝ]
      exact Nat.add_le_add_right (Submodule.finrank_le _) _
  · rintro ⟨k, _, a, v, ha, hv, rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => ha.1 i)
      ha.2 (fun i _ => subset_convexHull ℝ S (hv i))

private lemma compact_hull (h : IsCompact S) : IsCompact (convexHull ℝ S) := by
  let K (k : ℕ) := stdSimplex ℝ (Fin k) ×ˢ {v : Fin k → ι → ℝ | ∀ i, v i ∈ S}
  let F (k : ℕ) (u : (Fin k → ℝ) × (Fin k → ι → ℝ)) := ∑ i, u.1 i • u.2 i
  have he : convexHull ℝ S = ⋃ k ∈ range (Fintype.card ι + 2), F k '' K k := by
    ext x
    simp only [mixture, Set.mem_iUnion, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨k, hk, a, v, ha, hv, hf⟩
      exact ⟨k, hk, (a, v), ⟨ha, hv⟩, hf⟩
    · rintro ⟨k, hk, ⟨a, v⟩, ⟨ha, hv⟩, hf⟩
      exact ⟨k, hk, a, v, ha, hv, hf⟩
  rw [he]
  refine Finset.isCompact_biUnion _ fun k _ => ?_
  have hk : IsCompact (K k) := (isCompact_stdSimplex ℝ _).prod
    (isCompact_pi_infinite (fun _ => h))
  exact hk.image (by unfold F; fun_prop)

/-- Separating the lower orthant from a compact convex hull forces the
functional to be nonnegative on every coordinate vector. -/
private lemma edge_duality (hS : IsCompact S) (hT : IsCompact T)
    (hs : S.Nonempty) (ht : T.Nonempty) :
    (∀ w : ι → ℝ, 0 ≤ w →
      (2/3 : ℝ) * sInf ((fun y => w ⬝ᵥ y) '' S) ≤ sInf ((fun x => w ⬝ᵥ x) '' T)) ↔
    ∀ x ∈ T, ∃ y ∈ convexHull ℝ S, y ≤ (3/2 : ℝ) • x := by
  classical
  have hc (w : ι → ℝ) : Continuous (fun x => w ⬝ᵥ x) := by unfold dotProduct; fun_prop
  constructor
  · intro h x hx
    by_contra hn
    let z := (3/2 : ℝ) • x
    have hd : Disjoint (Set.Iic z) (convexHull ℝ S) :=
      Set.disjoint_left.mpr fun y hy hys => hn ⟨y, hys, hy⟩
    obtain ⟨L, u, v, hu, huv, hv⟩ := geometric_hahn_banach_closed_compact
      (convex_Iic z) isClosed_Iic (convex_convexHull ℝ S) (compact_hull hS) hd
    have hz : L z < u := hu _ Set.self_mem_Iic
    let b (i : ι) : ι → ℝ := Pi.single i 1
    let w (i : ι) := L (b i)
    have hw : 0 ≤ w := by
      intro i
      by_contra! hi
      change L (b i) < 0 at hi
      let c := (L z - u) / L (b i)
      have hc' : 0 ≤ c := div_nonneg_of_nonpos (sub_nonpos.mpr hz.le) hi.le
      have hb : 0 ≤ b i := by intro j; simp [b, Pi.single_apply]; split <;> simp
      have h' := hu (z - c • b i) (sub_le_self _ (smul_nonneg hc' hb))
      rw [map_sub, map_smul L c, smul_eq_mul, show c * L (b i) = L z - u from
        div_mul_cancel₀ _ hi.ne] at h'
      linarith
    have hl (a : ι → ℝ) : w ⬝ᵥ a = L a := by
      have he : ∑ i, a i • b i = a := by
        simp only [b, ← Pi.single_smul', smul_eq_mul, mul_one, univ_sum_single]
      calc
        _ = ∑ i, a i * L (b i) := by rw [dotProduct_comm]; rfl
        _ = L (∑ i, a i • b i) := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = _ := congrArg L he
    have hlower : v ≤ sInf ((fun y => w ⬝ᵥ y) '' S) := by
      refine le_csInf (hs.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      change v ≤ w ⬝ᵥ y
      rw [hl]
      exact (hv y (subset_convexHull ℝ S hy)).le
    have hupper := (h w hw).trans (csInf_le (hT.image (hc w)).bddBelow ⟨x, hx, rfl⟩)
    dsimp only at hupper
    rw [hl] at hupper
    unfold z at hz
    rw [map_smul, smul_eq_mul] at hz
    linarith
  · intro h w hw
    let c := sInf ((fun y => w ⬝ᵥ y) '' S)
    have hlin : IsLinearMap ℝ (fun y => w ⬝ᵥ y) :=
      ⟨dotProduct_add w, fun a b => dotProduct_smul a w b⟩
    have hh : convexHull ℝ S ⊆ {y | c ≤ w ⬝ᵥ y} := by
      refine convexHull_min ?_ (convex_halfSpace_ge hlin c)
      exact fun y hy => csInf_le (hS.image (hc w)).bddBelow ⟨y, hy, rfl⟩
    refine le_csInf (ht.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h x hx
    have hle : c ≤ w ⬝ᵥ y := hh hy
    have h' := hle.trans (dotProduct_le_dotProduct_of_nonneg_left hyx hw)
    rw [dotProduct_smul, smul_eq_mul] at h'
    change 2 / 3 * c ≤ w ⬝ᵥ x
    linarith

end Hull

section Homogeneous

variable {B I : Type} [Fintype B] [Fintype I]

private lemma compact_unit (U : Submodule ℝ (B → ℝ)) :
    IsCompact {x : B → ℝ | x ∈ U ∧ ∑ b, x b ^ 2 = 1} := by
  refine (isCompact_closedBall (0 : B → ℝ) 1).of_isClosed_subset ?_ ?_
  · exact U.closed_of_finiteDimensional.inter
      (isClosed_eq (show Continuous (fun x : B → ℝ => ∑ b, x b ^ 2) by fun_prop)
        continuous_const)
  · rintro x ⟨_, hx⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro b
    have hh := single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma unit_rescale (U : Submodule ℝ (B → ℝ)) {x : B → ℝ}
    (hx : x ∈ U) (hne : x ≠ 0) :
    ∃ r : ℝ, r ^ 2 = (∑ b, x b ^ 2)⁻¹ ∧ r • x ∈ U ∧ ∑ b, (r • x) b ^ 2 = 1 := by
  have hp : 0 < ∑ b, x b ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  let r := (Real.sqrt (∑ b, x b ^ 2))⁻¹
  have hr : r ^ 2 = (∑ b, x b ^ 2)⁻¹ := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hp.le]
  refine ⟨r, hr, U.smul_mem r hx, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, hr, inv_mul_cancel₀ hp.ne']

/-- The projective quotient has precisely the same range as the linear
functional on the image of the unit sphere. -/
private lemma rayleigh_image (U : Submodule ℝ (B → ℝ))
    (F : (B → ℝ) → I → ℝ) (hq : ∀ a x, F (a • x) = (a : ℝ)^2 • F x) (w : I → ℝ) :
    {r | ∃ x ∈ U, x ≠ 0 ∧ r = (w ⬝ᵥ F x) / (∑ b, x b ^ 2)} =
      (fun y => w ⬝ᵥ y) '' (F '' {x : B → ℝ | x ∈ U ∧ ∑ b, x b ^ 2 = 1}) := by
  ext r
  constructor
  · rintro ⟨x, hx, hne, rfl⟩
    obtain ⟨a, ha, hu⟩ := unit_rescale U hx hne
    refine ⟨_, ⟨a • x, hu, rfl⟩, ?_⟩
    dsimp only
    rw [hq, dotProduct_smul, smul_eq_mul, ha, div_eq_mul_inv, mul_comm]
  · rintro ⟨_, ⟨x, ⟨hx, hx2⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, by rintro rfl; simp at hx2, by rw [hx2, div_one]⟩

private lemma homogeneous_iff (U V : Submodule ℝ (B → ℝ))
    (hU : ∃ x ∈ U, x ≠ 0) (hV : ∃ x ∈ V, x ≠ 0)
    (F : (B → ℝ) → I → ℝ) (hc : Continuous F)
    (hq : ∀ a x, F (a • x) = (a : ℝ)^2 • F x) :
    (∀ w : I → ℝ, 0 ≤ w →
      (2/3 : ℝ) * sInf {r | ∃ y ∈ U, y ≠ 0 ∧ r = (w ⬝ᵥ F y) / (∑ b, y b ^ 2)} ≤
        sInf {r | ∃ x ∈ V, x ≠ 0 ∧ r = (w ⬝ᵥ F x) / (∑ b, x b ^ 2)}) ↔
    ∀ x ∈ V, ∑ b, x b ^ 2 = 1 →
      ∃ k : ℕ, k ≤ Fintype.card I + 1 ∧
      ∃ (a : Fin k → ℝ) (y : Fin k → B → ℝ), a ∈ stdSimplex ℝ (Fin k) ∧
        (∀ i, y i ∈ U ∧ ∑ b, (y i b)^2 = 1) ∧
        ∀ j, ∑ i, a i * F (y i) j ≤ 3/2 * F x j := by
  have hn (W : Submodule ℝ (B → ℝ)) (h : ∃ x ∈ W, x ≠ 0) :
      (F '' {x : B → ℝ | x ∈ W ∧ ∑ b, x b ^ 2 = 1}).Nonempty := by
    obtain ⟨x, hx, hne⟩ := h
    obtain ⟨r, _, hu⟩ := unit_rescale W hx hne
    exact ⟨_, r • x, hu, rfl⟩
  simp_rw [rayleigh_image _ F hq]
  rw [edge_duality ((compact_unit U).image hc) ((compact_unit V).image hc) (hn U hU) (hn V hV)]
  constructor
  · intro h x hx h1
    obtain ⟨z, hz, hle⟩ := h _ ⟨x, ⟨hx, h1⟩, rfl⟩
    obtain ⟨k, hk, a, v, ha, hv, rfl⟩ := mixture.mp hz
    choose y hy he using hv
    refine ⟨k, hk, a, y, ha, hy, fun j => ?_⟩
    simpa only [he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hle j
  · rintro h _ ⟨x, ⟨hx, h1⟩, rfl⟩
    obtain ⟨k, hk, a, y, ha, hy, hle⟩ := h x hx h1
    exact ⟨_, mixture.mpr ⟨k, hk, a, fun i => F (y i), ha, fun i => ⟨y i, hy i, rfl⟩,
      rfl⟩, fun j => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hle j⟩

end Homogeneous

variable {n : ℕ}

/-- A generator takes the value one on its own tabloid. Indeed a
column permutation preserving the row map must fix each label. -/
private lemma has_vector (shape : Fin n → ℕ) (h : ∑ i, shape i = n) :
  let S (shape : Fin n → ℕ) :=
    Submodule.span ℝ (Set.range (fun T : {b : Fin n × Fin n // b.2.val < shape b.1} ≃ Fin n =>
      let row (i : Fin n) := (T.symm i).val.1
      let col (i : Fin n) := (T.symm i).val.2
      fun t : Fin n → Fin n => ∑ g ∈ (univ : Finset (Equiv.Perm (Fin n))).filter
        (fun g => ∀ i, col (g i) = col i),
        if t = (fun i => row (g.symm i)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0))
  ∃ x ∈ S shape, x ≠ 0 := by
  intro S
  have hb (i : Fin n) : shape i ≤ n := (single_le_sum (f := shape)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le
  have hc : Fintype.card {b : Fin n × Fin n // b.2.val < shape b.1} = n := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    change (∑ j : Fin n, if j.val < shape i then 1 else 0) = shape i
    rw [← card_filter]
    refine Eq.trans ?_ (card_range (shape i))
    refine card_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
      (fun _ _ _ _ h' => Fin.ext h') ?_
    intro k hk
    exact ⟨⟨k, lt_of_lt_of_le (mem_range.mp hk) (hb i)⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩
  let T := Fintype.equivOfCardEq (α := {b : Fin n × Fin n // b.2.val < shape b.1})
    (β := Fin n) (hc.trans (Fintype.card_fin n).symm)
  let row (i : Fin n) := (T.symm i).val.1
  let col (i : Fin n) := (T.symm i).val.2
  let C := (univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ i, col (g i) = col i)
  let f (t : Fin n → Fin n) := ∑ g ∈ C,
    if t = (fun i => row (g.symm i)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0
  refine ⟨f, Submodule.subset_span (Set.mem_range.mpr ⟨T, rfl⟩), ?_⟩
  have hv : f row = 1 := by
    unfold f
    rw [sum_eq_single_of_mem 1 (by simp [C])]
    · simp
      rfl
    intro g hg hne
    refine if_neg fun he => hne (Equiv.Perm.ext fun i => ?_)
    apply T.symm.injective
    refine Subtype.ext (Prod.ext ?_ ((mem_filter.mp hg).2 i))
    have hr := congrFun he (g i)
    simpa [row] using hr
  intro hf
  rw [hf] at hv
  exact zero_ne_one hv

private lemma edge_sum (f : Fin n → Fin n → ℝ) :
    (∑ e : {e : Fin n × Fin n // e.1 < e.2}, f e.val.1 e.val.2) =
      ∑ i, ∑ j : Fin n with i < j, f i j := by
  rw [← sum_subtype (univ.filter (fun e : Fin n × Fin n => e.1 < e.2))
    (fun e => by simp) (fun e => f e.1 e.2), sum_filter, Fintype.sum_prod_type]
  simp only [sum_filter]

private lemma edge_card (n : ℕ) :
    Fintype.card {e : Fin n × Fin n // e.1 < e.2} = n.choose 2 := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, sum_comm]
  have hh (j : Fin n) : (∑ i : Fin n, if i < j then 1 else 0) = j.val := by
    rw [← card_filter, show univ.filter (fun i => i < j) = Iio j by ext; simp, Fin.card_Iio]
  simp only [hh]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

/-- In a real permutation representation the energy of a transposition
is half the sum of squared differences. -/
private lemma edge_energy (x : (Fin n → Fin n) → ℝ) (i j : Fin n) :
    (∑ t, x t * (x t - x (t ∘ Equiv.swap i j))) =
      (∑ t, (x t - x (t ∘ Equiv.swap i j)) ^ 2) / 2 := by
  have hh : ∑ t, x (t ∘ Equiv.swap i j) ^ 2 = ∑ t, x t ^ 2 :=
    Equiv.sum_comp ((Equiv.swap i j).arrowCongr (Equiv.refl (Fin n))) (fun t => x t ^ 2)
  simp only [sub_sq, mul_sub, sum_sub_distrib, sum_add_distrib, hh]
  simp only [← sq, mul_assoc]
  simp only [← mul_sum]
  ring

/-- Exact, weight-free criterion for the comparison, valid on any two
nontrivial subspaces of the tabloid space. -/
private lemma comparison_iff (U V : Submodule ℝ ((Fin n → Fin n) → ℝ))
    (hU : ∃ x ∈ U, x ≠ 0) (hV : ∃ x ∈ V, x ≠ 0) :
    (∀ w : Fin n → Fin n → ℝ, (∀ i j, i < j → 0 ≤ w i j) →
      let R (W : Submodule ℝ ((Fin n → Fin n) → ℝ)) :=
        sInf {r | ∃ x ∈ W, x ≠ 0 ∧ r =
          (∑ i, ∑ j : Fin n with i < j,
            w i j * ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))) / (∑ t, x t ^ 2)}
      (2/3 : ℝ) * R U ≤ R V) ↔
  let E (x : (Fin n → Fin n) → ℝ) (i j : Fin n) :=
    (∑ t, (x t - x (t ∘ Equiv.swap i j))^2) / 2
  ∀ x ∈ V, ∑ t, x t ^ 2 = 1 →
    ∃ k : ℕ, k ≤ n.choose 2 + 1 ∧
    ∃ (a : Fin k → ℝ) (y : Fin k → (Fin n → Fin n) → ℝ), a ∈ stdSimplex ℝ (Fin k) ∧
      (∀ r, y r ∈ U ∧ ∑ t, (y r t)^2 = 1) ∧
      ∀ i j, i < j → ∑ r, a r * E (y r) i j ≤ 3/2 * E x i j := by
  let I := {e : Fin n × Fin n // e.1 < e.2}
  let E (x : (Fin n → Fin n) → ℝ) (i j : Fin n) :=
    (∑ t, (x t - x (t ∘ Equiv.swap i j))^2) / 2
  let F (x : (Fin n → Fin n) → ℝ) (e : I) := E x e.val.1 e.val.2
  let W (w : Fin n → Fin n → ℝ) (e : I) := w e.val.1 e.val.2
  have hc : Continuous F := by unfold F E; fun_prop
  have hq (a : ℝ) (x) : F (a • x) = a^2 • F x := by
    funext j
    simp only [F, E, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, ← mul_sum, mul_div_assoc]
  have hw (w : Fin n → Fin n → ℝ) (x : (Fin n → Fin n) → ℝ) :
      (∑ i, ∑ j : Fin n with i < j,
        w i j * ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))) = W w ⬝ᵥ F x := by
    simp_rw [edge_energy]
    exact (edge_sum (fun i j => w i j * E x i j)).symm
  simp_rw [hw]
  rw [← edge_card]
  refine Iff.trans ?_ ((homogeneous_iff U V hU hV F hc hq).trans ?_)
  · constructor
    · intro h w hw'
      let u (i j : Fin n) := if h : i < j then w ⟨(i, j), h⟩ else 0
      have he : W u = w := by
        funext e
        exact dif_pos e.property
      rw [← he]
      exact h u (fun i j hij => by unfold u; rw [dif_pos hij]; exact hw' _)
    · exact fun h w hw' => h (W w) (fun e => hw' _ _ e.property)
  · constructor
    · intro h x hx h1
      obtain ⟨k, hk, a, y, ha, hy, he⟩ := h x hx h1
      exact ⟨k, hk, a, y, ha, hy, fun i j hij => he ⟨(i, j), hij⟩⟩
    · intro h x hx h1
      obtain ⟨k, hk, a, y, ha, hy, he⟩ := h x hx h1
      exact ⟨k, hk, a, y, ha, hy, fun e => he _ _ e.property⟩

/-- Dominance with unchanged first row. -/
def H1 : Prop :=
  ∀ (n : ℕ) (σ τ : Fin n → ℕ), Antitone σ → (∑ i, σ i) = n →
    Antitone τ → (∑ i, τ i) = n → (∃ i : Fin n, 0 < i.val ∧ 0 < σ i) →
    (∀ r : ℕ, (∑ i : Fin n with i.val < r, τ i) ≤ ∑ i : Fin n with i.val < r, σ i) →
    σ ≠ τ → (∀ i : Fin n, i.val = 0 → σ i = τ i) →
  let S (shape : Fin n → ℕ) :=
    Submodule.span ℝ (Set.range (fun T : {b : Fin n × Fin n // b.2.val < shape b.1} ≃ Fin n =>
      let row (i : Fin n) := (T.symm i).val.1
      let col (i : Fin n) := (T.symm i).val.2
      fun t : Fin n → Fin n => ∑ g ∈ (univ : Finset (Equiv.Perm (Fin n))).filter
        (fun g => ∀ i, col (g i) = col i),
        if t = (fun i => row (g.symm i)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0))
  let E (x : (Fin n → Fin n) → ℝ) (i j : Fin n) :=
    (∑ t, (x t - x (t ∘ Equiv.swap i j))^2) / 2
  ∀ x ∈ S τ, ∑ t, x t ^ 2 = 1 →
    ∃ k : ℕ, k ≤ n.choose 2 + 1 ∧
    ∃ (a : Fin k → ℝ) (y : Fin k → (Fin n → Fin n) → ℝ), a ∈ stdSimplex ℝ (Fin k) ∧
      (∀ r, y r ∈ S σ ∧ ∑ t, (y r t)^2 = 1) ∧
      ∀ i j, i < j → ∑ r, a r * E (y r) i j ≤ 3/2 * E x i j

/-- Dominance with a strictly longer first row. -/
def H2 : Prop :=
  ∀ (n : ℕ) (σ τ : Fin n → ℕ), Antitone σ → (∑ i, σ i) = n →
    Antitone τ → (∑ i, τ i) = n → (∃ i : Fin n, 0 < i.val ∧ 0 < σ i) →
    (∀ r : ℕ, (∑ i : Fin n with i.val < r, τ i) ≤ ∑ i : Fin n with i.val < r, σ i) →
    σ ≠ τ → (∃ i : Fin n, i.val = 0 ∧ τ i < σ i) →
  let S (shape : Fin n → ℕ) :=
    Submodule.span ℝ (Set.range (fun T : {b : Fin n × Fin n // b.2.val < shape b.1} ≃ Fin n =>
      let row (i : Fin n) := (T.symm i).val.1
      let col (i : Fin n) := (T.symm i).val.2
      fun t : Fin n → Fin n => ∑ g ∈ (univ : Finset (Equiv.Perm (Fin n))).filter
        (fun g => ∀ i, col (g i) = col i),
        if t = (fun i => row (g.symm i)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0))
  let E (x : (Fin n → Fin n) → ℝ) (i j : Fin n) :=
    (∑ t, (x t - x (t ∘ Equiv.swap i j))^2) / 2
  ∀ x ∈ S τ, ∑ t, x t ^ 2 = 1 →
    ∃ k : ℕ, k ≤ n.choose 2 + 1 ∧
    ∃ (a : Fin k → ℝ) (y : Fin k → (Fin n → Fin n) → ℝ), a ∈ stdSimplex ℝ (Fin k) ∧
      (∀ r, y r ∈ S σ ∧ ∑ t, (y r t)^2 = 1) ∧
      ∀ i j, i < j → ∑ r, a r * E (y r) i j ≤ 3/2 * E x i j

/-- Necessity and sufficiency, including removal of equal shapes. -/
theorem exact_criterion :
    (type_of% @OMA.S_arxiv_2610_22151.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor <;> intro n σ τ hσ hs hτ ht hr hd _ _ <;>
      exact (comparison_iff _ _ (has_vector σ hs) (has_vector τ ht)).mp
        (h n σ τ ⟨hσ, hs⟩ ⟨hτ, ht⟩ hr hd)
  · rintro ⟨h1, h2⟩ n σ τ ⟨hσ, hs⟩ ⟨hτ, ht⟩ hr hd
    apply (comparison_iff _ _ (has_vector σ hs) (has_vector τ ht)).mpr
    by_cases he : σ = τ
    · subst τ
      intro E x hx h1
      refine ⟨1, by omega, fun _ => 1, fun _ => x, ⟨fun _ => zero_le_one,
        by simp⟩, fun _ => ⟨hx, h1⟩, ?_⟩
      intro i j _
      have hE : 0 ≤ E x i j := by unfold E; positivity
      simp only [Fintype.sum_unique, one_mul]
      linarith
    by_cases h : ∀ i : Fin n, i.val = 0 → σ i = τ i
    · exact h1 n σ τ hσ hs hτ ht hr hd he h
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have hh := hd 1
    have hu : (univ : Finset (Fin n)).filter (fun j => j.val < 1) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega
    rw [hu, sum_singleton, sum_singleton] at hh
    exact h2 n σ τ hσ hs hτ ht hr hd he ⟨i, hi, hh.lt_of_ne hne.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_22151.main := by
  exact fun h1 h2 => exact_criterion.mpr ⟨h1, h2⟩

end OMA.R_arxiv_2610_22151_R2
