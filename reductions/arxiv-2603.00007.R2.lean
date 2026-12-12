import OMAStatements.S_arxiv_2603_00007
import Mathlib

/-!
# Successive minima from adjacent residue counts

For the two Betke–Henk–Wills bounds discussed by Chao Wang
(https://arxiv.org/abs/2603.00007), use the discrete monotonicity approach of
Romanos-Diogenes Malikiosis (https://arxiv.org/pdf/1001.3729, §4.2).

Only one local comparison is needed. Take a finite lattice-convex S, and let Γ
be the integer points of the real span of all (x-y)/t with x,y ∈ S congruent
modulo t. The hypothesis on independent vectors gives rank Γ ≤ r. Congruence
modulo tΓ on S agrees with congruence modulo t. At t+1 the subgroup classes
refine the ordinary ones. Thus H1 follows on paper from Fei Xue, Theorem 1.1
of https://arxiv.org/pdf/2610.39026, applied to the convex hull of S and Γ.
H2 is the higher-rank comparison, still open.

The proof below works with ordinary residues throughout. It also handles the
strictly convex bound by first taking one point per antipodal pair in a closed
half-space. The resulting difference midpoints lie in the interior.
-/

namespace OMA.R_arxiv_2603_00007_R2

open OMA.S_arxiv_2603_00007
open Finset Filter
open scoped Topology

/-- Adjacent moduli when the dimension bound is one or two. -/
def H1 : Prop :=
  ∀ (d t r : ℕ), 0 < t → 1 ≤ r → r ≤ 2 → r < d →
    ∀ S : Finset (Fin d → ℤ),
    (∃ K : Set (Space d), Convex ℝ K ∧ ∀ x, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ K) →
    (∀ u : Fin (r + 1) → Fin d → ℤ,
      (∀ j, ∃ x ∈ S, ∃ y ∈ S, ∀ i, x i - y i = (t : ℤ) * u j i) →
      ¬ LinearIndependent ℝ (fun j i => (u j i : ℝ))) →
    (S.image (fun x i => (x i : ZMod (t + 1)))).card * t ^ r ≤
      (S.image (fun x i => (x i : ZMod t))).card * (t + 1) ^ r

/-- Adjacent moduli when the dimension bound is at least three. -/
def H2 : Prop :=
  ∀ (d t r : ℕ), 0 < t → 3 ≤ r → r < d →
    ∀ S : Finset (Fin d → ℤ),
    (∃ K : Set (Space d), Convex ℝ K ∧ ∀ x, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ K) →
    (∀ u : Fin (r + 1) → Fin d → ℤ,
      (∀ j, ∃ x ∈ S, ∃ y ∈ S, ∀ i, x i - y i = (t : ℤ) * u j i) →
      ¬ LinearIndependent ℝ (fun j i => (u j i : ℝ))) →
    (S.image (fun x i => (x i : ZMod (t + 1)))).card * t ^ r ≤
      (S.image (fun x i => (x i : ZMod t))).card * (t + 1) ^ r

variable {d : ℕ}

/-- At one step only the factors with qᵢ > t grow. -/
private lemma capped_step (q : Fin d → ℕ) (t : ℕ) :
    let r := (univ.filter fun i => t < q i).card
    (∏ i, min (t + 1) (q i)) * t ^ r =
      (∏ i, min t (q i)) * (t + 1) ^ r := by
  dsimp only
  rw [← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : t < q i
  · rw [if_pos h, if_pos h, min_eq_left h, min_eq_left h.le, mul_comm]
  · have h' := le_of_not_gt h
    rw [if_neg h, if_neg h, min_eq_right h', min_eq_right (by omega : q i ≤ t + 1)]

private lemma residue_bound (S : Finset (Fin d → ℤ)) {t : ℕ} (ht : 0 < t) :
    (S.image (fun x i => (x i : ZMod t))).card ≤ t ^ d := by
  let : NeZero t := ⟨ht.ne'⟩
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    Finset.card_le_univ (S.image (fun x i => (x i : ZMod t)))

private lemma no_collision (S : Finset (Fin d → ℤ)) (t : ℕ)
    (h : ∀ u : Fin 1 → Fin d → ℤ,
      (∀ j, ∃ x ∈ S, ∃ y ∈ S, ∀ i, x i - y i = (t : ℤ) * u j i) →
      ¬ LinearIndependent ℝ (fun j i => (u j i : ℝ))) :
    (S.image (fun x i => (x i : ZMod t))).card = S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hdvd : ∀ i, (t : ℤ) ∣ x i - y i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun he i
  choose v hv using hdvd
  by_contra hn
  apply h (fun _ => v) (fun _ => ⟨x, hx, y, hy, hv⟩)
  rw [linearIndependent_unique_iff]
  intro hz
  apply hn
  funext i
  have hi : v i = 0 := by exact_mod_cast (show (v i : ℝ) = 0 from congrFun hz i)
  simpa [hi, sub_eq_zero] using hv i

/-- The active factors determine how many independent divided differences
can occur. One needs just one index i ≤ r with qᵢ ≤ t. -/
private lemma rank_step (q : Fin d → ℕ) {t r : ℕ}
    (hr : (univ.filter fun i => t < q i).card = r) (hd : r < d) :
    ∃ i : Fin d, i.val ≤ r ∧ q i ≤ t := by
  by_contra! h
  let e : Fin (r + 1) → Fin d := fun j => ⟨j, by omega⟩
  have he : Function.Injective e := fun _ _ heq => Fin.ext (congrArg (@Fin.val d) heq)
  have hc : (univ : Finset (Fin (r + 1))).card ≤
      (univ.filter fun i => t < q i).card := by
    refine Finset.card_le_card_of_injOn e (fun j _ => ?_) he.injOn
    exact mem_filter.mpr ⟨mem_univ _, h (e j) (Nat.le_of_lt_succ j.isLt)⟩
  rw [card_univ, Fintype.card_fin, hr] at hc
  omega

/-- Iteration of the local comparison. At rank zero all classes are singletons.
At full rank the whole residue space is already small enough. -/
private lemma count_by_residues (h₁ : H1) (h₂ : H2) (hd : 0 < d)
    (S : Finset (Fin d → ℤ))
    (hS : ∃ K : Set (Space d), Convex ℝ K ∧ ∀ x, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ K)
    (q : Fin d → ℕ) (hq : ∀ i, 1 ≤ q i)
    (hcut : ∀ t : ℕ, 0 < t → ∀ i : Fin d, q i ≤ t →
      ∀ u : Fin (i.val + 1) → Fin d → ℤ,
        (∀ j, ∃ x ∈ S, ∃ y ∈ S, ∀ k, x k - y k = (t : ℤ) * u j k) →
        ¬ LinearIndependent ℝ (fun j k => (u j k : ℝ))) :
    S.card ≤ ∏ i, q i := by
  let C := fun t : ℕ => (S.image (fun x i => (x i : ZMod t))).card
  let P := fun t : ℕ => ∏ i, min t (q i)
  have bound : ∀ t : ℕ, 0 < t → C t ≤ P t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      simpa [C, P, min_eq_left (hq _)] using residue_bound S (t := 1) one_pos
    | succ t ht ih =>
      let r := (univ.filter fun i => t < q i).card
      by_cases hrd : r < d
      · obtain ⟨i, hi, hiq⟩ := rank_step q (t := t) (r := r) rfl hrd
        have hdep : ∀ u : Fin (r + 1) → Fin d → ℤ,
            (∀ j, ∃ x ∈ S, ∃ y ∈ S, ∀ k, x k - y k = (t : ℤ) * u j k) →
            ¬ LinearIndependent ℝ (fun j k => (u j k : ℝ)) := by
          intro u hu hli
          let e := Fin.castLEEmb (Nat.succ_le_succ hi)
          exact hcut t ht i hiq (u ∘ e) (fun j => hu (e j)) (hli.comp e e.injective)
        have hratio : C (t + 1) * t ^ r ≤ C t * (t + 1) ^ r := by
          by_cases hr : r = 0
          · rw [hr] at hdep ⊢
            simp only [C, pow_zero, mul_one, no_collision S t hdep]
            exact card_image_le
          by_cases hsmall : r ≤ 2
          · exact h₁ d t r ht (by omega) hsmall hrd S hS hdep
          exact h₂ d t r ht (by omega) hrd S hS hdep
        apply Nat.le_of_mul_le_mul_right _ (pow_pos ht r)
        exact hratio.trans ((Nat.mul_le_mul_right _ ih).trans_eq (capped_step q t).symm)
      · have hall : (univ.filter fun i => t < q i) = univ := by
          refine Finset.eq_of_subset_of_card_le (subset_univ _) ?_
          simpa only [card_univ, Fintype.card_fin] using le_of_not_gt hrd
        have he : ∀ i, min (t + 1) (q i) = t + 1 := by
          intro i
          exact min_eq_left (mem_filter.mp (hall.symm ▸ mem_univ i :
            i ∈ univ.filter fun j => t < q j)).2
        simpa [C, P, he] using residue_bound S (t := t + 1) (by omega)
  let t := univ.sup q
  have ht : ∀ i, q i ≤ t := fun i => Finset.le_sup (mem_univ i)
  let i : Fin d := ⟨0, hd⟩
  have hpos : 0 < t := (hq i).trans (ht i)
  have hlast : C t = S.card := no_collision S t (hcut t hpos i (ht i))
  have he : ∀ j, min t (q j) = q j := fun j => min_eq_right (ht j)
  simpa only [hlast, P, he] using bound t hpos

variable {K : Set (Space d)} {B : Space d ≃ₗ[ℝ] Space d}

/-- A finite family of interior points admits a common increase in scale. -/
private lemma increase_scale {m : ℕ} (v : Fin m → Space d) (s : ℝ)
    (h : ∀ j, s • v j ∈ interior K) : ∃ a : ℝ, s < a ∧ ∀ j, a • v j ∈ K := by
  have he : ∀ᶠ a : ℝ in 𝓝[>] s, ∀ j, a • v j ∈ K := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun a : ℝ => a • v j) := by fun_prop
    exact (hc.continuousWithinAt : ContinuousWithinAt _ (Set.Ioi s) s)
      (mem_interior_iff_mem_nhds.mp (h j))
  have hgt : ∀ᶠ a : ℝ in 𝓝[>] s, s < a := self_mem_nhdsWithin
  exact (hgt.and he).exists

private lemma zero_interior (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) : (0 : Space d) ∈ interior K := by
  obtain ⟨x, hx⟩ := hne
  have hn : -x ∈ interior K := by
    have hc : Continuous (fun y : Space d => -y) := continuous_neg
    refine mem_interior_iff_mem_nhds.mpr ?_
    have he : ∀ᶠ y in 𝓝 (-x), -y ∈ K :=
      hc.continuousAt (by simpa using mem_interior_iff_mem_nhds.mp hx)
    exact he.mono (fun y hy => show y ∈ K by simpa using hsym (-y) hy)
  simpa [smul_neg] using
    hconv.interior hx hn (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

/-- A bound in lattice coordinates gives both finiteness and a uniform
lower bound on admissible scales. -/
private lemma lattice_data (B : Space d ≃ₗ[ℝ] Space d) (hc : IsCompact K)
    (h0 : (0 : Space d) ∈ interior K) :
    (∃ S : Finset (Fin d → ℤ),
      (∀ z, z ∈ S ↔ B (fun i => (z i : ℝ)) ∈ K) ∧ S.card = (K ∩ lattice B).ncard) ∧
    ∀ i, 0 < successiveMin K (lattice B) i := by
  classical
  have hc' : IsCompact (B.symm '' K) :=
    hc.image B.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨M, hM⟩ := hc'.isBounded.subset_closedBall 0
  let R := max M 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have bounded : ∀ x ∈ K, ‖B.symm x‖ ≤ R := by
    intro x hx
    have hz : B.symm x ∈ Metric.closedBall 0 M := hM ⟨x, hx, rfl⟩
    exact (show ‖B.symm x‖ ≤ M by simpa using hz).trans (le_max_left _ _)
  constructor
  · let f := fun z : Fin d → ℤ => B (fun i => (z i : ℝ))
    have fin : (f ⁻¹' K).Finite := by
      let N := ⌈R⌉
      have hbox : (Set.univ.pi (fun _ : Fin d => Set.Icc (-N) N)).Finite :=
        Set.Finite.pi fun _ => Set.finite_Icc _ _
      refine hbox.subset (fun z hz i _ => ?_)
      have hz' : ‖(fun j => (z j : ℝ))‖ ≤ R := by
        simpa [f] using bounded (f z) hz
      have hi : |(z i : ℝ)| ≤ (N : ℝ) :=
        (norm_le_pi_norm (fun j => (z j : ℝ)) i).trans (hz'.trans (Int.le_ceil R))
      exact abs_le.mp (by exact_mod_cast hi)
    refine ⟨fin.toFinset, fun z => fin.mem_toFinset, ?_⟩
    have hinj : Function.Injective f := by
      intro x y he
      funext i
      exact_mod_cast congrFun (B.injective he) i
    have he : f '' (f ⁻¹' K) = K ∩ lattice B := Set.image_preimage_eq_inter_range
    rw [← he, Set.ncard_image_of_injective _ hinj, Set.ncard_eq_toFinset_card _ fin]
  · intro i
    let e := Fin.castLEEmb i.isLt
    let v := fun j : Fin (i.val + 1) => B (Pi.single (e j) 1)
    have hli : LinearIndependent ℝ v := by
      apply (LinearMap.linearIndependent_iff B.toLinearMap (LinearEquiv.ker B)).2
      simpa only [Pi.basisFun_apply, Function.comp_def] using
        (Pi.basisFun ℝ (Fin d)).linearIndependent.comp e e.injective
    obtain ⟨a, ha, hv⟩ := increase_scale v 0 (fun j => by simpa using h0)
    refine (one_div_pos.mpr hR).trans_le (le_csInf ?_ ?_)
    · refine ⟨a⁻¹, inv_pos.mpr ha, v, hli, fun j => ⟨?_, a • v j, hv j, ?_⟩⟩
      · refine ⟨Pi.single (e j) (1 : ℤ), ?_⟩
        apply congrArg B
        ext k
        by_cases h : k = e j <;> simp [h]
      · rw [inv_smul_smul₀ ha.ne']
    · rintro r ⟨hr, w, hw, hw'⟩
      obtain ⟨⟨z, hz⟩, x, hx, hxc⟩ := hw' 0
      have hn : ∃ i, z i ≠ 0 := by
        by_contra! h
        apply hw.ne_zero 0
        have hz0 : (fun i => (z i : ℝ)) = 0 := by ext i; simp [h]
        exact hz.symm.trans ((congrArg B hz0).trans B.map_zero)
      obtain ⟨j, hj⟩ := hn
      have hb : (1 : ℝ) ≤ |(z j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      rw [div_le_iff₀ hR]
      calc
        (1 : ℝ) ≤ ‖(fun k => (z k : ℝ))‖ :=
          hb.trans (norm_le_pi_norm (fun k => (z k : ℝ)) j)
        _ = ‖B.symm (r • x)‖ := by rw [← hxc, ← hz, B.symm_apply_apply]
        _ ≤ r * R := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg hr.le]
          exact mul_le_mul_of_nonneg_left (bounded x hx) hr.le

/-- Independent divided differences give an admissible scale in the
definition of the corresponding minimum. Interior membership improves ≤ to <. -/
private lemma difference_bound (B : Space d ≃ₗ[ℝ] Space d)
    {T : Finset (Fin d → ℤ)} {U : Set (Space d)} (hUK : U ⊆ K)
    (hmid : ∀ x ∈ T, ∀ y ∈ T,
      (1 / 2 : ℝ) • B (fun k => (x k : ℝ)) +
        (1 / 2 : ℝ) • (-B (fun k => (y k : ℝ))) ∈ U)
    {t : ℕ} (ht : 0 < t) (i : Fin d)
    (u : Fin (i.val + 1) → Fin d → ℤ)
    (hu : ∀ j, ∃ x ∈ T, ∃ y ∈ T, ∀ k, x k - y k = (t : ℤ) * u j k)
    (hli : LinearIndependent ℝ (fun j k => (u j k : ℝ))) :
    successiveMin K (lattice B) i ≤ 2 / t ∧
    (U ⊆ interior K → successiveMin K (lattice B) i < 2 / t) := by
  let v := fun j => B (fun k => (u j k : ℝ))
  have hl : LinearIndependent ℝ v :=
    (LinearMap.linearIndependent_iff B.toLinearMap (LinearEquiv.ker B)).2 hli
  have hm : ∀ j, ((t : ℝ) / 2) • v j ∈ U := by
    intro j
    obtain ⟨x, hx, y, hy, he⟩ := hu j
    have hc : B (fun k => (x k : ℝ)) - B (fun k => (y k : ℝ)) = (t : ℝ) • v j := by
      dsimp only [v]
      rw [← map_sub, ← map_smul]
      apply congrArg B
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast he k
    have hs := hmid x hx y hy
    rwa [smul_neg, ← sub_eq_add_neg, ← smul_sub, hc, smul_smul,
      show (1 / 2 : ℝ) * t = t / 2 by ring] at hs
  have bound : ∀ a : ℝ, 0 < a → (∀ j, a • v j ∈ K) →
      successiveMin K (lattice B) i ≤ a⁻¹ := by
    intro a ha hv
    refine csInf_le ⟨0, fun r hr => hr.1.le⟩ ⟨inv_pos.mpr ha, v, hl, fun j =>
      ⟨⟨u j, rfl⟩, a • v j, hv j, ?_⟩⟩
    rw [inv_smul_smul₀ ha.ne']
  have hp : (0 : ℝ) < t / 2 := by positivity
  rw [← inv_div (t : ℝ) 2]
  refine ⟨bound _ hp (fun j => hUK (hm j)), fun h => ?_⟩
  obtain ⟨a, ha, hv⟩ := increase_scale v ((t : ℝ)/2) (fun j => h (hm j))
  exact (bound _ (hp.trans ha) hv).trans_lt (by simpa using one_div_lt_one_div_of_lt hp ha)

/-- A closed half-space bounded by a generic hyperplane chooses exactly
one of x and -x for every nonzero represented point. The origin belongs
to both halves, giving the subtraction of one in the strict bound. -/
private lemma strict_half (B : Space d ≃ₗ[ℝ] Space d)
    (h0 : (0 : Space d) ∈ interior K) (hsc : StrictConvex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (S : Finset (Fin d → ℤ))
    (hS : ∀ z, z ∈ S ↔ B (fun i => (z i : ℝ)) ∈ K) :
    ∃ T : Finset (Fin d → ℤ), S.card + 1 ≤ 2 * T.card ∧
      (∃ U : Set (Space d), Convex ℝ U ∧ ∀ x, x ∈ T ↔ (fun i => (x i : ℝ)) ∈ U) ∧
      ∀ x ∈ T, ∀ y ∈ T, (1 / 2 : ℝ) • B (fun k => (x k : ℝ)) +
        (1 / 2 : ℝ) • (-B (fun k => (y k : ℝ))) ∈ interior K := by
  classical
  let f := fun z : Fin d → ℤ => B (fun i => (z i : ℝ))
  have hz : f 0 = 0 := by simp [f, ← Pi.zero_def]
  have hn : ∀ z, f (-z) = -f z := by
    intro z
    dsimp only [f]
    rw [← map_neg]
    apply congrArg B
    ext
    simp
  let D := S.filter fun z => f z ≠ 0
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun z : D => f z.val) (fun z => (mem_filter.mp z.property).2)
  let T := S.filter fun z => 0 ≤ l (f z)
  refine ⟨T, ?_, ?_, ?_⟩
  · have hzt : 0 ∈ T := by
      exact mem_filter.mpr ⟨(hS _).mpr (show f 0 ∈ K by rw [hz]; exact interior_subset h0),
        by rw [hz, map_zero]⟩
    have hu : S ⊆ T ∪ T.image (fun z => -z) := by
      intro z hs
      rcases le_total 0 (l (f z)) with hp | hp
      · exact mem_union_left _ (mem_filter.mpr ⟨hs, hp⟩)
      apply mem_union_right
      refine mem_image.mpr ⟨-z, mem_filter.mpr ⟨(hS _).mpr ?_, ?_⟩, neg_neg z⟩
      · change f (-z) ∈ K
        rw [hn]
        exact hsym _ ((hS _).mp hs)
      · rw [hn, map_neg]
        exact neg_nonneg.mpr hp
    have hi : 0 ∈ T ∩ T.image (fun z => -z) :=
      mem_inter.mpr ⟨hzt, mem_image.mpr ⟨0, hzt, neg_zero⟩⟩
    calc
      S.card + 1 ≤ (T ∪ T.image (fun z => -z)).card + (T ∩ T.image (fun z => -z)).card :=
        Nat.add_le_add (card_le_card hu) (card_pos.mpr ⟨0, hi⟩)
      _ ≤ 2 * T.card := by
        rw [card_union_add_card_inter, two_mul]
        exact Nat.add_le_add_left card_image_le _
  · refine ⟨B ⁻¹' (K ∩ {v | 0 ≤ l v}), ?_, ?_⟩
    · exact (hsc.convex.inter (convex_halfSpace_ge l.isLinear 0)).linear_preimage B.toLinearMap
    · intro z
      rw [mem_filter, hS]
      rfl
  · intro x hx y hy
    obtain ⟨hxs, hxl⟩ := mem_filter.mp hx
    obtain ⟨hys, hyl⟩ := mem_filter.mp hy
    change (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • -f y ∈ interior K
    by_cases h : f x = -f y
    · have hzx : f x = 0 := by
        by_contra hne
        apply hl ⟨x, mem_filter.mpr ⟨hxs, hne⟩⟩
        change l (f x) = 0
        refine le_antisymm ?_ hxl
        rw [h, map_neg]
        exact neg_nonpos.mpr hyl
      simpa only [← h, hzx, smul_zero, zero_add] using h0
    exact hsc ((hS _).mp hxs) (hsym _ ((hS _).mp hys)) h
      (by norm_num) (by norm_num) (by norm_num)

private lemma int_product {n : ℕ} (a : Fin d → ℤ) (ha : ∀ i, 1 ≤ a i)
    (h : n ≤ ∏ i, (a i).toNat) : (n : ℤ) ≤ ∏ i, a i := by
  have he : ∀ i, ((a i).toNat : ℤ) = a i :=
    fun i => Int.toNat_of_nonneg (zero_le_one.trans (ha i))
  simpa only [Nat.cast_prod, he] using (Int.ofNat_le.mpr h)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_00007.main := by
  intro h₁ h₂ d hd B K hc hconv hne hsym
  have h0 := zero_interior hconv hne hsym
  obtain ⟨⟨S, hS, hcard⟩, hpos⟩ := lattice_data B hc h0
  let μ := successiveMin K (lattice B)
  constructor
  · let q := fun i => ⌊2 / μ i + 1⌋
    have hq : ∀ i, 1 ≤ q i := by
      intro i
      rw [show q i = ⌊2 / μ i + 1⌋ from rfl, Int.le_floor, Int.cast_one]
      exact le_add_of_nonneg_left (div_nonneg (by norm_num) (hpos i).le)
    have hmid : ∀ x ∈ S, ∀ y ∈ S, (1 / 2 : ℝ) • B (fun k => (x k : ℝ)) +
        (1 / 2 : ℝ) • (-B (fun k => (y k : ℝ))) ∈ K :=
      fun x hx y hy => hconv ((hS _).mp hx) (hsym _ ((hS _).mp hy))
        (by norm_num) (by norm_num) (by norm_num)
    rw [← hcard]
    refine int_product q hq (count_by_residues h₁ h₂ hd S
      ⟨B ⁻¹' K, hconv.linear_preimage B.toLinearMap, hS⟩ (fun i => (q i).toNat)
      (fun i => by have := hq i; omega) ?_)
    intro t ht i hti u hu hli
    have hle : μ i ≤ 2 / t :=
      (difference_bound B (Set.Subset.refl K) hmid ht i u hu hli).1
    have hti' : q i ≤ (t : ℤ) := by omega
    have hlt : 2 / μ i < (t : ℝ) := by
      have hh := Int.lt_floor_add_one (2 / μ i + 1)
      have hh' : ((⌊2 / μ i + 1⌋ : ℤ) : ℝ) ≤ t := by exact_mod_cast hti'
      linarith
    have hge := (div_lt_iff₀ (hpos i)).mp hlt
    have hle' := (le_div_iff₀ (by positivity : 0 < (t : ℝ))).mp hle
    linarith
  · intro hsc
    obtain ⟨T, hcount, hT, hmid⟩ := strict_half B h0 hsc hsym S hS
    let q := fun i => ⌈2 / μ i⌉
    have hq : ∀ i, 1 ≤ q i :=
      fun i => Int.one_le_ceil_iff.mpr (div_pos two_pos (hpos i))
    have hbound : T.card ≤ ∏ i, (q i).toNat := by
      refine count_by_residues h₁ h₂ hd T hT (fun i => (q i).toNat)
        (fun i => by have := hq i; omega) ?_
      intro t ht i hti u hu hli
      have hlt : μ i < 2 / t :=
        (difference_bound B interior_subset hmid ht i u hu hli).2 (Set.Subset.refl _)
      have hti' : q i ≤ (t : ℤ) := by omega
      have hle : 2 / μ i ≤ (t : ℝ) :=
        (Int.le_ceil _).trans (by exact_mod_cast hti')
      have hge := (div_le_iff₀ (hpos i)).mp hle
      have hlt' := (lt_div_iff₀ (by positivity : 0 < (t : ℝ))).mp hlt
      linarith
    have hi := int_product q hq hbound
    change ((K ∩ lattice B).ncard : ℤ) ≤ 2 * (∏ i, q i) - 1
    omega

end OMA.R_arxiv_2603_00007_R2
