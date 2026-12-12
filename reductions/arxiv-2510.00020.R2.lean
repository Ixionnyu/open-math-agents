import OMAStatements.S_arxiv_2510_00020
import Mathlib

/-!
# Mirimanoff's conjecture via a compressed polynomial and two low-degree tests

Target: the residual Cauchy polynomial in the statement for
https://arxiv.org/abs/2510.00020. For the background on its irreducibility,
see also https://doi.org/10.4153/CMB-2007-030-7. The alternative route in
https://github.com/lefttosolve2/open-math-agents/pull/192994 uses integral
divisibility and Gauss's lemma. Here everything stays over fields.

Write t = x(x+1), q = t+1 and z = q³/t². For p = 6m+3+2e we construct
E of degree at most 6m and G of degree exactly m with leading coefficient p:
    (x+1)^p - x^p - 1 = t q^e E(x),     E(x) = t^(2m) G(z)   (t ≠ 0).
The recurrence comes from the elementary symmetric functions 2q, q², t²
of (x+1)², x², 1. Its three consecutive odd indices are updated together.

Above a root z of G, choose any x in its fibre. The field ℚ(x) contains
both a root q/t of Y³ - z(Y-1) and a square root of 4z - 27. Thus the
two low-degree irreducibility tests force a factor of six in the degree
over ℚ(z). This reaches the full degree bound for E if G is irreducible.
No assumption on separability, Galois groups or distinct fibres is needed.
-/

open Polynomial IntermediateField
open scoped IntermediateField
namespace OMA.R_arxiv_2510_00020_R2

private lemma recursion (p : ℕ) (x : ℚ[X]) :
    let S := fun k : ℕ => (x+1)^k - x^k - 1
    let t := x * (x+1)
    let q := t+1
    S (p+6) = 2*q*S (p+4) - q^2*S (p+2) + t^2*S p := by
  dsimp only
  simp only [pow_add]
  ring

private lemma compression (m : ℕ) :
    let x := (X : ℚ[X])
    let S := fun k : ℕ => (x+1)^k - x^k - 1
    let t := x*(x+1)
    let q := t+1
    let Good := fun (e : ℕ) =>
      ∃ (E G : ℚ[X]), S (6*m+3+2*e) = t*q^e*E ∧ E.natDegree ≤ 6*m ∧
        G.natDegree ≤ m ∧ G.coeff m = (6*m+3+2*e : ℕ) ∧
        ∀ u : ℂ, let v := u*(u+1)
                 v ≠ 0 → aeval u E = (v^2)^m * aeval ((v+1)^3/v^2) G
    Good 0 ∧ Good 1 ∧ Good 2 := by
  induction m with
  | zero =>
    refine ⟨⟨3, 3, ?_, ?_, ?_, ?_, ?_⟩, ⟨5, 5, ?_, ?_, ?_, ?_, ?_⟩, ⟨7, 7, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals first | (intro u v hv; simp [map_ofNat]) | (norm_num <;> ring)
  | succ m ih =>
    let x := (X : ℚ[X])
    let t := x*(x+1)
    let q := t+1
    let S := fun k : ℕ => (x+1)^k - x^k - 1
    obtain ⟨⟨a, A, ha, da, dA, cA, ea⟩, ⟨b, B, hb, db, dB, cB, eb⟩,
      ⟨c, D, hc, dc, dD, cD, ec⟩⟩ := ih
    let a' := t^2*a + q^3*(c+c-b)
    let b' := a'+a' - q^3*c + t^2*b
    let c' := b'+b'-a'+t^2*c
    let A' := A + X*(D+D-B)
    let B' := A'+A' - X*D + B
    let D' := B'+B'-A'+D
    have r (p : ℕ) : S (p+6) = 2*q*S (p+4) - q^2*S (p+2) + t^2*S p := recursion p x
    change S (6*m+3) = t*q^0*a at ha
    change S (6*m+5) = t*q^1*b at hb
    change S (6*m+7) = t*q^2*c at hc
    have ra : S (6*m+9) = t*q^0*a' := by
      rw [r (6*m+3), hc, hb, ha]
      dsimp only [a']
      ring
    have rb : S (6*m+11) = t*q^1*b' := by
      rw [r (6*m+5), ra, hc, hb]
      dsimp only [b']
      ring
    have rc : S (6*m+13) = t*q^2*c' := by
      rw [r (6*m+7), rb, ra, hc]
      dsimp only [c']
      ring
    have dt : t.natDegree ≤ 2 := by dsimp [t,x]; compute_degree!
    have dq : q.natDegree ≤ 2 := by dsimp [q,t,x]; compute_degree!
    have da' : a'.natDegree ≤ 6*m.succ := by
      dsimp only [a']
      compute_degree!
      all_goals omega
    have db' : b'.natDegree ≤ 6*m.succ := by
      dsimp only [b']
      compute_degree!
      all_goals omega
    have dc' : c'.natDegree ≤ 6*m.succ := by
      dsimp only [c']
      compute_degree!
      all_goals omega
    have dA' : A'.natDegree ≤ m.succ := by
      dsimp only [A']
      compute_degree!
      all_goals omega
    have dB' : B'.natDegree ≤ m.succ := by
      dsimp only [B']
      compute_degree!
      all_goals omega
    have dD' : D'.natDegree ≤ m.succ := by
      dsimp only [D']
      compute_degree!
      all_goals omega
    have zA := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le dA)
    have zB := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le dB)
    have zD := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le dD)
    refine ⟨⟨a', A', ra, da', dA', ?_, ?_⟩, ⟨b', B', rb, db', dB', ?_, ?_⟩,
      ⟨c', D', rc, dc', dD', ?_, ?_⟩⟩
    all_goals
      first
      | (simp only [D', B', A', coeff_add, coeff_sub, coeff_X_mul, cB, cD, zA, zB, zD]; push_cast; ring1)
      | (intro u v hv
         simp only [c', b', a', D', B', A', q, t, x, map_mul, map_one, map_add,
           map_sub, map_pow, aeval_X, ea u hv, eb u hv, ec u hv, pow_succ _ m]
         dsimp only [v]
         have hu := left_ne_zero_of_mul hv
         have hu' := right_ne_zero_of_mul hv
         field_simp)

private lemma rank_of_root {K : Type} [Field K] [Algebra K ℂ] {y : ℂ} {g : K[X]}
    (hg : Irreducible g) (hy : aeval y g = 0) :
    Module.finrank K K⟮y⟯ = g.natDegree := by
  have hi : IsIntegral K y := IsAlgebraic.isIntegral ⟨g, hg.ne_zero, hy⟩
  rw [adjoin.finrank hi]
  have h := minpoly.Irreducible.eq_minpoly hg hy
  conv_rhs => rw [h, natDegree_C_mul (leadingCoeff_ne_zero.mpr hg.ne_zero)]

private lemma two_levels {z x y : ℂ} {g : ℚ[X]} {f : (↥ℚ⟮z⟯)[X]}
    (hz : z ∈ ℚ⟮x⟯) (hy : y ∈ ℚ⟮x⟯)
    (hg : Irreducible g) (hgz : aeval z g = 0)
    (hf : Irreducible f) (hfy : aeval y f = 0) :
    g.natDegree * f.natDegree ∣ Module.finrank ℚ ℚ⟮x⟯ := by
  have hs : ℚ⟮z,y⟯ ≤ ℚ⟮x⟯ := by
    refine adjoin_le_iff.mpr ?_
    simpa [Set.insert_subset_iff] using And.intro hz hy
  have h := finrank_dvd_of_le_right hs
  rw [← adjoin_simple_adjoin_simple] at h
  rw [← rank_of_root hg hgz, ← rank_of_root hf hfy,
    Module.finrank_mul_finrank]
  exact h

private lemma combine_degrees {m n : ℕ} (hm : 0 < m)
    (h2 : m * 2 ∣ n) (h3 : m * 3 ∣ n) : 6 * m ∣ n := by
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  rw [mul_assoc] at ha hb
  have he := Nat.eq_of_mul_eq_mul_left hm (ha.symm.trans hb)
  obtain ⟨c, hc⟩ : 3 ∣ a := by omega
  exact ⟨c, by rw [ha, hc]; ring⟩

private lemma six {x z : ℂ} {g : ℚ[X]}
    (ht : x * (x+1) ≠ 0) (hz : z = (x*(x+1)+1)^3 / (x*(x+1))^2)
    (hg : Irreducible g) (hgz : aeval z g = 0)
    (h2 : Irreducible ((X : (↥ℚ⟮z⟯)[X])^2 - C (4 * (⟨z, mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯) - 27)))
    (h3 : Irreducible ((X : (↥ℚ⟮z⟯)[X])^3 - C (⟨z, mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯) * (X-1))) :
    6 * g.natDegree ∣ Module.finrank ℚ ℚ⟮x⟯ := by
  have hx := mem_adjoin_simple_self ℚ x
  have hm : x * (x+1) ∈ ℚ⟮x⟯ := mul_mem hx (add_mem hx (one_mem _))
  have hz' : z ∈ ℚ⟮x⟯ := by
    rw [hz]
    exact div_mem (pow_mem (add_mem hm (one_mem _)) _) (pow_mem hm _)
  have he2 : ((x-1)*(x+2)*(2*x+1)/(x*(x+1))) ∈ ℚ⟮x⟯ := by
    have htwo : (2:ℂ) ∈ ℚ⟮x⟯ := by simp
    exact div_mem (mul_mem (mul_mem (sub_mem hx (one_mem _)) (add_mem hx htwo))
      (add_mem (mul_mem htwo hx) (one_mem _))) hm
  have he3 : ((x*(x+1)+1)/(x*(x+1))) ∈ ℚ⟮x⟯ := div_mem (add_mem hm (one_mem _)) hm
  have hx0 := left_ne_zero_of_mul ht
  have hx1 := right_ne_zero_of_mul ht
  apply combine_degrees (Irreducible.natDegree_pos hg)
  · have hh := two_levels hz' he2 hg hgz h2
    rw [natDegree_X_pow_sub_C] at hh
    apply hh
    simp only [map_sub, map_pow, aeval_X, aeval_C, map_mul, map_ofNat]
    change _ - (4*z - 27) = (0:ℂ)
    rw [hz]
    field_simp
    ring
  · have hh := two_levels hz' he3 hg hgz h3
    rw [natDegree_sub_eq_left_of_natDegree_lt (by compute_degree!), natDegree_X_pow] at hh
    apply hh
    simp only [map_sub, map_pow, aeval_X, aeval_C, map_mul, map_one]
    change _ - z * _ = (0:ℂ)
    rw [hz]
    field_simp
    ring

private lemma lift_root {z : ℂ} : ∃ x : ℂ, x*(x+1) ≠ 0 ∧ z = (x*(x+1)+1)^3 / (x*(x+1))^2 := by
  let t : ℂ[X] := X*(X+1)
  let f := (t+1)^3 - C z * t^2
  have hd : f.natDegree = 6 := by
    dsimp [f,t]
    compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f (by
    have hf : f ≠ 0 := ne_zero_of_natDegree_gt (show 0 < f.natDegree by rw [hd]; decide)
    rw [degree_eq_natDegree hf, hd]
    decide)
  rw [IsRoot.def] at hx
  simp only [f,t,eval_sub,eval_pow,eval_mul,eval_C,eval_X,eval_add,eval_one] at hx
  have h : x*(x+1) ≠ 0 := by
    intro he
    simp [he] at hx
  exact ⟨x,h, (eq_div_iff (pow_ne_zero 2 h)).mpr (sub_eq_zero.mp hx).symm⟩

private lemma recover {m : ℕ} {E G : ℚ[X]} (hE : E ≠ 0)
    (de : E.natDegree ≤ 6*m) (dg : G.natDegree = m)
    (hv : ∀ u : ℂ, let v := u*(u+1)
                   v ≠ 0 → aeval u E = (v^2)^m * aeval ((v+1)^3/v^2) G)
    (hg : Irreducible G)
    (h2 : ∀ z : ℂ, aeval z G = 0 →
      Irreducible ((X : (↥ℚ⟮z⟯)[X])^2 - C (4 * (⟨z, mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯) - 27)))
    (h3 : ∀ z : ℂ, aeval z G = 0 →
      Irreducible ((X : (↥ℚ⟮z⟯)[X])^3 - C (⟨z, mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯) * (X-1))) :
    Irreducible E := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ G hg.degree_pos.ne'
  obtain ⟨x, ht, he⟩ := lift_root (z:=z)
  have heval : aeval x E = 0 := by rw [hv x ht, ← he, hz, mul_zero]
  have hi : IsIntegral ℚ x := IsAlgebraic.isIntegral ⟨E,hE,heval⟩
  have hr := six ht he hg hz (h2 z hz) (h3 z hz)
  rw [adjoin.finrank hi, dg] at hr
  have hdeg := Nat.le_of_dvd (minpoly.natDegree_pos hi) hr
  exact (associated_of_dvd_of_natDegree_le (minpoly.dvd ℚ x heval) hE
    (de.trans hdeg)).irreducible (minpoly.irreducible hi)


/-- Irreducibility of the compressed polynomial, of one sixth the residual degree. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    let m := (p-3)/6
    let e := OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p
    ∀ G : ℚ[X], G.natDegree = m →
      (∀ u : ℂ, let v := u*(u+1)
                v ≠ 0 → (u+1)^p-u^p-1 =
                  v*(v+1)^e*((v^2)^m * aeval ((v+1)^3/v^2) G)) →
      Irreducible G

/-- The discriminant factor 4z - 27 is not a square in the root field. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    let m := (p-3)/6
    let e := OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p
    ∀ G : ℚ[X], G.natDegree = m →
      (∀ u : ℂ, let v := u*(u+1)
                v ≠ 0 → (u+1)^p-u^p-1 =
                  v*(v+1)^e*((v^2)^m * aeval ((v+1)^3/v^2) G)) →
      ∀ z : ℂ, aeval z G = 0 →
        Irreducible ((X : (↥ℚ⟮z⟯)[X])^2 - C (4 * (⟨z, mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯) - 27))

/-- The depressed cubic has no root in the same field. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    let m := (p-3)/6
    let e := OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p
    ∀ G : ℚ[X], G.natDegree = m →
      (∀ u : ℂ, let v := u*(u+1)
                v ≠ 0 → (u+1)^p-u^p-1 =
                  v*(v+1)^e*((v^2)^m * aeval ((v+1)^3/v^2) G)) →
      ∀ z : ℂ, aeval z G = 0 →
        Irreducible ((X : (↥ℚ⟮z⟯)[X])^3 - C (⟨z, mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯) * (X-1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2510_00020.main := by
  intro h1 h2 h3 p hp hp11
  let m := (p-3)/6
  let e := OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p
  have hn2 : ¬2 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 2 h).elim (by omega) (by omega)
  have hn3 : ¬3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  have hcase : e = 1 ∨ e = 2 := by
    unfold e OMA.S_arxiv_2510_00020.cyclotomicMultiplicity
    split <;> simp
  have hre : 6*m+3+2*e = p := by
    unfold m e OMA.S_arxiv_2510_00020.cyclotomicMultiplicity
    have hmod : p % 6 = 1 ∨ p % 6 = 5 := by
      have h := Nat.mod_add_div p 6
      have lt := Nat.mod_lt p (by decide : 0 < 6)
      generalize p % 6 = r at *
      interval_cases r <;> norm_num at * <;> omega
    rcases hmod with h | h <;> rw [h] <;> norm_num <;> omega
  have hc := compression m
  have h : ∃ E G : ℚ[X],
      (X+1)^p-X^p-1 = (X*(X+1))*(X*(X+1)+1)^e*E ∧ E.natDegree ≤ 6*m ∧
      G.natDegree ≤ m ∧ G.coeff m = p ∧
      ∀ u : ℂ, let v := u*(u+1)
               v ≠ 0 → aeval u E = (v^2)^m * aeval ((v+1)^3/v^2) G := by
    rw [← hre]
    rcases hcase with he | he
    · rw [he]; exact hc.2.1
    · rw [he]; exact hc.2.2
  obtain ⟨E,G,hf,de,dg,cg,hv⟩ := h
  have hne : E ≠ 0 := by
    intro he
    have hh := congrArg (eval (1 : ℚ)) hf
    rw [he, mul_zero] at hh
    simp only [eval_sub,eval_pow,eval_X,eval_one,eval_add,eval_zero,one_pow] at hh
    have hg : (1+1 : ℚ)^2 ≤ (1+1 : ℚ)^p :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have d := natDegree_eq_of_le_of_coeff_ne_zero dg (by rw [cg]; positivity)
  have hcomp (u : ℂ) : let v := u*(u+1)
      v ≠ 0 → (u+1)^p-u^p-1 = v*(v+1)^e*((v^2)^m * aeval ((v+1)^3/v^2) G) := by
    intro v hn
    have h := congrArg (aeval u) hf
    simp only [map_sub,map_pow,map_one,map_add,map_mul,aeval_X,hv u hn] at h
    exact h
  refine ⟨E, recover hne de d hv (h1 p hp hp11 G d hcomp)
    (h2 p hp hp11 G d hcomp) (h3 p hp hp11 G d hcomp), ?_⟩
  rw [← show (X : ℚ[X])*(X+1)+1 = X^2+X+1 by ring]
  exact hf

end OMA.R_arxiv_2510_00020_R2
