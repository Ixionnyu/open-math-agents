import OMAReductions.R_oeis_a123365_R1_H1_R1
import Mathlib

/-!
# An exact parametrization of even exceptional cube counts

Source: https://oeis.org/A123365 and parent reduction #140158.
The four lemmas from unit_cube_count through cube_exact are from the
odd-case reduction by @Ixionnyu (https://github.com/lefttosolve2/open-math-agents/pull/274888).
See also @EN1AK's board observation 1416241 for the local formula.

Write B = 2^e M with M odd. Pairing nonzero cubes modulo M shows that
their total count including zero is odd. The exact count at 2 then forces
e = 3t+1 with t positive. Set X = 8^t, A = (4X+3)/7 and D = 7M−12C(M).
The two identities XD = 9C(M)−7 and AD = 3M−4 determine the odd part
and its cube count in terms of D. Only one residue class modulo 18 is
possible for D at each t. Thus each additional value of D increases B
by at least 12XA.
-/

namespace OMA.R_oeis_a123365_R1_H1_R1_H2_R1
open OMA.S_oeis_a123365 OMA.R_oeis_a123365_R1

-- The unit argument extends all_prime_cubes from oeis-a123365.R1.H1.R1 (#140158).
-- It applies even at p = 2, without requiring the unit group to be cyclic.
private lemma unit_cube_count {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (e : ℕ) :
    Nat.card (Set.range fun x : (ZMod (p^(e+1)))ˣ => x^3) = p^e * (p-1) := by
  have : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard : Nat.card (ZMod (p^(e+1)))ˣ = p^e * (p-1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (Nat.succ_pos e), Nat.succ_sub_one]
  have hcop : (Nat.card (ZMod (p^(e+1)))ˣ).Coprime 3 := by
    rw [hcard]
    have h₁ : p.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    have h₂ : (p-1).Coprime 3 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by have := hp.two_le; omega)).symm
    exact (h₁.pow_left e).mul_left h₂
  have hs : Function.Surjective (fun x : (ZMod (p^(e+1)))ˣ => x^3) :=
    hcop.pow_left_bijective.2
  rw [hs.range_eq, Nat.card_congr (Equiv.Set.univ _), hcard]

-- In the nonunit part of L4_cubes_decomp, sharpen the estimate of L7_nonunitCubes_pow
-- (both from oeis-a123365.R1) to an exact count by cancelling p³ in the modulus.
private lemma nonunit_cube_count {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.card {y : ZMod (p^(e+3)) | ∃ x : ZMod (p^(e+3)), ¬ IsUnit x ∧ x^3 = y} =
      cubes (p^e) := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^(e+3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : ZMod (p^e) → ZMod (p^(e+3)) := fun y => ↑(p^3 * y.val)
  have heq (a b : ℕ) :
      ((p^3 * a : ℕ) : ZMod (p^(e+3))) = ↑(p^3 * b) ↔
        (a : ZMod (p^e)) = ↑b := by
    rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff,
      Nat.add_comm e 3, pow_add, Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ hp.ne_zero)]
  have hinj : Function.Injective f := by
    intro x y he
    simpa only [ZMod.natCast_zmod_val] using (heq x.val y.val).mp he
  have hf (a : ℕ) : f ((a : ZMod (p^e)) ^ 3) = ((p*a : ℕ) : ZMod (p^(e+3))) ^ 3 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, mul_pow]
    exact (heq _ _).mpr (ZMod.natCast_zmod_val _)
  have himg : {y : ZMod (p^(e+3)) | ∃ x : ZMod (p^(e+3)), ¬ IsUnit x ∧ x^3 = y} =
      f '' Set.range (fun x : ZMod (p^e) => x ^ 3) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hd : p ∣ x.val := by
        rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)] at hx
        exact not_not.mp hx
      obtain ⟨a, ha⟩ := hd
      refine ⟨_, ⟨(a : ZMod (p^e)), rfl⟩, ?_⟩
      rw [hf, ← ha, ZMod.natCast_zmod_val]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨((p*x.val : ℕ) : ZMod (p^(e+3))), ?_, ?_⟩
      · rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)]
        exact not_not.mpr (dvd_mul_right _ _)
      · simpa only [ZMod.natCast_zmod_val] using (hf x.val).symm
  rw [himg, Nat.card_image_of_injective hinj]
  rfl

private lemma cube_step {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (e : ℕ) :
    cubes (p^(e+3)) = p^(e+2)*(p-1) + cubes (p^e) := by
  have : NeZero (p^(e+3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [L4_cubes_decomp, unit_cube_count hp hm (e+2), nonunit_cube_count hp e]

/-- The correction term in the prime-power formula depends only on e modulo 3. -/
private lemma cube_exact {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (e : ℕ) :
    (p^2+p+1)*cubes (p^e) = p^(e+2) +
      (if e%3 = 1 then p^2+p else if e%3 = 0 then p+1 else p^2+1) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 =>
      rw [pow_zero, L1_cubes_one, Nat.mul_one, Nat.zero_add]
      rw [if_neg (by decide), if_pos rfl, Nat.add_assoc]
    | 1 =>
      have : NeZero p := ⟨hp.ne_zero⟩
      have hc := L4_cubes_decomp (p^(0+1))
      rw [unit_cube_count hp hm 0, pow_zero, one_mul, Nat.zero_add, pow_one,
        L6_nonunitCubes_prime p hp, Nat.sub_add_cancel hp.one_lt.le] at hc
      rw [pow_one, hc, show (p^2+p+1)*p = p^(1+2) + (p^2+p) by ring]
      rw [if_pos rfl]
    | 2 =>
      have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hu := unit_cube_count hp hm 1
      simp only [pow_one] at hu
      have hn : Nat.card {y : ZMod (p^2) | ∃ x : ZMod (p^2), ¬ IsUnit x ∧ x^3 = y} = 1 := by
        apply le_antisymm
        · simpa only [Nat.sub_self, pow_zero] using L7_nonunitCubes_pow p 2 hp le_rfl
        · exact Nat.card_pos_iff.mpr
            ⟨⟨⟨_, (p : ZMod (p^2)), ZMod.prime_natCast_not_isUnit_pow hp (by decide), rfl⟩⟩,
              inferInstance⟩
      rw [L4_cubes_decomp, hu, hn]
      have hd : (p^2+p+1)*(p*(p-1)+1) = p^(2+2)+(p^2+1) := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring
      rw [hd, if_neg (by decide), if_neg (by decide)]
    | e+3 =>
      have h := ih e (by omega)
      have hr : (p^2+p+1) * (p^(e+2)*(p-1)) + p^(e+2) = p^(e+3+2) := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring
      rw [cube_step hp hm, Nat.mul_add, h, ← Nat.add_assoc, hr, Nat.add_mod_right]

/-- The nonzero cubic residues of an odd modulus occur in pairs y, −y. -/
private lemma odd_count {M : ℕ} (hm : Odd M) : Odd (cubes M) := by
  classical
  have : NeZero M := ⟨by have := Nat.odd_iff.mp hm; omega⟩
  let R := Set.range fun x : ZMod M => x^3
  let z : R := ⟨0, 0, by simp⟩
  let f : R → R := fun x => ⟨-x.1, by
    obtain ⟨a,ha⟩ := x.2
    exact ⟨-a, by rw [← ha]; ring⟩⟩
  have two : IsUnit (2 : ZMod M) := by
    simpa using (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr hm)
  have nofixed (x : R) (hx : f x = x) : x = z := by
    apply Subtype.ext
    apply two.mul_right_inj.mp
    have h : -x.val = x.val := congrArg Subtype.val hx
    change 2 * x.val = 2 * (0 : ZMod M)
    rw [mul_zero, two_mul]
    exact eq_neg_iff_add_eq_zero.mp h.symm
  let : Fintype R := Fintype.ofFinite R
  have pairs : ∑ _x ∈ Finset.univ.erase z, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => f x) (by intros; decide) ?_ ?_ ?_
    · exact fun x hx _ he => (Finset.mem_erase.mp hx).1 (nofixed x he)
    · intro x hx
      refine Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hx).1 ?_, Finset.mem_univ _⟩
      exact Subtype.ext (neg_eq_zero.mp (congrArg Subtype.val he))
    · exact fun x _ => Subtype.ext (neg_neg x.val)
  have count : (Nat.card R : ZMod 2) = 1 := by
    have h := Finset.add_sum_erase Finset.univ (fun _ : R => (1 : ZMod 2)) (Finset.mem_univ z)
    rw [pairs, add_zero] at h
    simpa [Nat.card_eq_fintype_card] using h.symm
  rw [← Nat.cast_one] at count
  exact Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp count)

private lemma exponent {e M : ℕ} (he : 0 < e) (hm : Odd M)
    (eq : 3 * cubes (2^e*M) = 2^e*M+2) :
    ∃ t : ℕ, 1 ≤ t ∧ e = 3*t+1 := by
  rw [L3_cubes_mul _ _ ((Nat.coprime_two_left.mpr hm).pow_left e)] at eq
  have c := odd_count hm
  have ce : Even (cubes (2^e)) := by
    by_contra h
    have hodd := Nat.odd_iff.mp ((Nat.not_even_iff_odd.mp h).mul c)
    have hdiv : 2 ∣ 2^e*M := dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
    omega
  have exact_two := cube_exact Nat.prime_two (by decide) e
  have er : e%3 = 1 := by
    have hdiv : 2 ∣ 2^(e+2) := dvd_pow_self _ (by omega)
    rw [Nat.even_iff] at ce
    split_ifs at exact_two <;> omega
  have en : e ≠ 1 := by
    rintro rfl
    norm_num at exact_two
    rw [pow_one, show cubes 2 = 2 by omega] at eq
    rw [Nat.odd_iff] at c hm
    omega
  exact ⟨e/3, by omega, by omega⟩

private lemma power_info (t : ℕ) :
    let X := 8^t
    let A := (4*X+3)/7
    7*A = 4*X+3 ∧ cubes (2*X) = 2*A := by
  have h := cube_exact Nat.prime_two (by decide) (3*t+1)
  rw [pow_add 2 (3*t+1) 2, pow_succ _ (3*t), pow_mul, if_pos (by omega)] at h
  have hx : 8^t % 7 = 1 := by
    have hmod := (show 8 ≡ 1 [MOD 7] by decide).pow t
    rw [one_pow] at hmod
    exact hmod
  change 7 * ((4*8^t+3)/7) = 4*8^t+3 ∧ cubes (2*8^t) = 2*((4*8^t+3)/7)
  norm_num only [show (2:ℕ)^3 = 8 by decide] at h
  rw [Nat.mul_comm (8^t) 2] at h
  have h' : 7*cubes (2*8^t) = 2*8^t*4+6 := h
  omega

private lemma reduced (t M : ℕ) (hm : Odd M) :
    3*cubes (2*8^t*M) = 2*8^t*M+2 ↔
    3*((4*8^t+3)/7)*cubes M = 8^t*M+1 := by
  have cop : (2*8^t).Coprime M := by
    rw [show 2*8^t = 2^(3*t+1) by rw [pow_succ, pow_mul]; ring]
    exact (Nat.coprime_two_left.mpr hm).pow_left _
  rw [L3_cubes_mul _ _ cop, (power_info t).2]
  constructor <;> intro h <;> nlinarith only [h]

private lemma delta {X A M C : ℕ} (hx : 0 < X) (ha : 7*A = 4*X+3)
    (hm : Odd M) (hc : Odd C) (eq : 3*A*C = X*M+1) :
    ∃ D : ℕ, Odd D ∧ X*D+7 = 9*C ∧ A*D+4 = 3*M := by
  have e1 : X*(7*M)+7 = X*(12*C)+9*C := by
    nlinarith only [eq, congrArg (fun y => y*C) ha]
  have e2 : A*(7*M)+4 = A*(12*C)+3*M := by
    nlinarith only [eq, congrArg (fun y => y*M) ha]
  rw [Nat.odd_iff] at hm hc
  have hle : 12*C ≤ 7*M := Nat.le_of_mul_le_mul_left (by omega) hx
  refine ⟨7*M-12*C, Nat.odd_iff.mpr (by omega), ?_, ?_⟩
  · have h := congrArg (fun y => X*y) (Nat.sub_add_cancel hle)
    rw [Nat.mul_add] at h
    omega
  · have h := congrArg (fun y => A*y) (Nat.sub_add_cancel hle)
    rw [Nat.mul_add] at h
    omega

private lemma residue (t : ℕ) :
    (Odd t ∧ 8^t%9 = 8) ∨ (Even t ∧ 8^t%9 = 1) := by
  have hmod (k : ℕ) : 8^(2*k) ≡ 1 [MOD 9] := by
    rw [pow_mul]
    simpa only [one_pow] using (show 8^2 ≡ 1 [MOD 9] by decide).pow k
  rcases Nat.even_or_odd t with ht | ht
  · refine .inr ⟨ht, ?_⟩
    obtain ⟨k,rfl⟩ := ht
    rw [← two_mul]
    exact hmod k
  · refine .inl ⟨ht, ?_⟩
    obtain ⟨k,rfl⟩ := ht
    rw [pow_succ]
    exact (hmod k).mul_right 8

private lemma delta_class {X D C : ℕ} (hd : Odd D) (hx : X*D+7 = 9*C) :
    (X%9 = 8 → D%18 = 7) ∧ (X%9 = 1 → D%18 = 11) := by
  have h := congrArg (fun y => y%9) hx
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod_right] at h
  rw [Nat.odd_iff] at hd
  constructor <;> intro hg <;> rw [hg] at h <;> omega

-- The congruence restrictions suffice for exact integer division in both formulas.
private lemma rebuild {X A D : ℕ} (ha : 7*A = 4*X+3)
    (r : (X%9 = 8 ∧ D%18 = 7) ∨ (X%9 = 1 ∧ D%18 = 11)) :
    let M := (A*D+4)/3
    let C := (X*D+7)/9
    Odd M ∧ 3*M = A*D+4 ∧ 9*C = X*D+7 ∧ 3*A*C = X*M+1 := by
  let M := (A*D+4)/3
  let C := (X*D+7)/9
  have hm : 3*M = A*D+4 := by
    refine Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ?_)
    rw [Nat.add_mod, Nat.mul_mod]
    rcases r with ⟨hx, hd⟩ | ⟨hx, hd⟩
    · rw [show A%3 = 2 by omega, show D%3 = 1 by omega]
    · rw [show A%3 = 1 by omega, show D%3 = 2 by omega]
  have hc : 9*C = X*D+7 := by
    refine Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ?_)
    rw [Nat.add_mod, Nat.mul_mod]
    rcases r with ⟨hx, hd⟩ | ⟨hx, hd⟩
    · rw [hx, show D%9 = 7 by omega]
    · rw [hx, show D%9 = 2 by omega]
  refine ⟨?_, hm, hc, ?_⟩
  · have oddAD : A*D%2 = 1 := by
      rw [Nat.mul_mod, show A%2 = 1 by omega, show D%2 = 1 by omega]
    exact Nat.odd_iff.mpr (by omega)
  · change 3*A*C = X*M+1
    nlinarith only [ha, congrArg (fun y => X*y) hm, congrArg (fun y => A*y) hc]

private lemma parameters (t M : ℕ) (hm : Odd M)
    (eq : 3*cubes (2*8^t*M) = 2*8^t*M+2) :
    let X := 8^t
    let A := (4*X+3)/7
    ∃ D : ℕ, ((Odd t ∧ D%18 = 7) ∨ (Even t ∧ D%18 = 11)) ∧
      3*M = A*D+4 ∧ 9*cubes M = X*D+7 := by
  have r := (reduced t M hm).mp eq
  obtain ⟨D,hD,hx,ha⟩ := delta (by positivity) (power_info t).1 hm (odd_count hm) r
  refine ⟨D, ?_, ha.symm, hx.symm⟩
  rcases residue t with ⟨ho,hu⟩ | ⟨he,hu⟩
  · exact Or.inl ⟨ho,(delta_class hD hx).1 hu⟩
  · exact Or.inr ⟨he,(delta_class hD hx).2 hu⟩

/-- At fixed exponent, consecutive possible even moduli are at least 12XA apart. -/
theorem spacing (t M N : ℕ) (hm : Odd M) (hn : Odd N) (lt : M < N)
    (em : 3*cubes (2*8^t*M) = 2*8^t*M+2)
    (en : 3*cubes (2*8^t*N) = 2*8^t*N+2) :
    let X := 8^t
    let A := (4*X+3)/7
    6*X^2 ≤ 12*X*A ∧ 2*X*M + 12*X*A ≤ 2*X*N := by
  let X := 8^t
  let A := (4*X+3)/7
  have ha : 7*A = 4*X+3 := (power_info t).1
  obtain ⟨D,hd,dm,_⟩ := parameters t M hm em
  obtain ⟨E,he,en',_⟩ := parameters t N hn en
  change 3*M = A*D+4 at dm
  change 3*N = A*E+4 at en'
  have dlt : D < E := by
    by_contra! h
    have := Nat.mul_le_mul_left A h
    omega
  have gap : D+18 ≤ E := by
    have conflict (ho : Odd t) (hev : Even t) : False := Nat.not_even_iff_odd.mpr ho hev
    rcases hd with ⟨ho,hd⟩ | ⟨hv,hd⟩ <;> rcases he with ⟨ho',he⟩ | ⟨hv',he⟩
    · omega
    · exact (conflict ho hv').elim
    · exact (conflict ho' hv).elim
    · omega
  have gap' : M+6*A ≤ N := by
    have h := Nat.mul_le_mul_left A gap
    rw [Nat.mul_add] at h
    omega
  change 6*X^2 ≤ 12*X*A ∧ 2*X*M + 12*X*A ≤ 2*X*N
  constructor
  · nlinarith only [Nat.mul_le_mul_left X (show X ≤ 2*A by omega)]
  · convert Nat.mul_le_mul_left (2*X) gap' using 1
    ring

/-- Odd t gives D = 7 modulo 18. Only the odd factor M enters the cube count. -/
def H1 : Prop := ∀ t j : ℕ, 1 ≤ t → Odd t →
    let X := 8^t
    let A := (4*X+3)/7
    let D := 18*j+7
    let M := (A*D+4)/3
    (∀ q : ℕ, q.Prime → q ∣ M → q%3 = 2 ∧ q^2 ∣ M) → cubes M ≠ (X*D+7)/9

/-- Even t gives D = 11 modulo 18. -/
def H2 : Prop := ∀ t j : ℕ, 1 ≤ t → Even t →
    let X := 8^t
    let A := (4*X+3)/7
    let D := 18*j+11
    let M := (A*D+4)/3
    (∀ q : ℕ, q.Prime → q ∣ M → q%3 = 2 ∧ q^2 ∣ M) → cubes M ≠ (X*D+7)/9

theorem main : H1 → H2 → OMA.R_oeis_a123365_R1_H1_R1.H2 := by
  intro ho hv B hB hb _ hf hs eq
  obtain ⟨e,M,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : B ≠ 0)
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero, one_mul] at hb
    exact Nat.not_even_iff_odd.mpr hm hb
  obtain ⟨t,ht,rfl⟩ := exponent he hm eq
  have good : ∀ q : ℕ, q.Prime → q ∣ M → q%3 = 2 ∧ q^2 ∣ M := by
    intro q pq hd
    have qn := hd.trans (dvd_mul_left M (2^(3*t+1)))
    have hne : q ≠ 2 := by
      rintro rfl
      have := Nat.odd_iff.mp hm
      omega
    have cop : q.Coprime (2^(3*t+1)) :=
      ((Nat.coprime_primes pq Nat.prime_two).mpr hne).pow_right _
    exact ⟨hf q pq qn, (cop.pow_left 2).dvd_of_dvd_mul_left (hs q pq hne qn)⟩
  rw [show 2^(3*t+1) = 2*8^t by rw [pow_succ, pow_mul]; ring] at eq
  obtain ⟨D,hd,dm,dc⟩ := parameters t M hm eq
  have qm := Nat.div_eq_of_eq_mul_right (by decide : 0 < 3) dm.symm
  have qc := Nat.div_eq_of_eq_mul_right (by decide : 0 < 9) dc.symm
  rcases hd with ⟨hodd,hD⟩ | ⟨heven,hD⟩
  · have applyH := ho t (D/18) ht hodd
    dsimp only at applyH
    rw [show 18*(D/18)+7 = D by omega, qm] at applyH
    exact applyH good qc.symm
  · have applyH := hv t (D/18) ht heven
    dsimp only at applyH
    rw [show 18*(D/18)+11 = D by omega, qm] at applyH
    exact applyH good qc.symm

private lemma back (h : OMA.R_oeis_a123365_R1_H1_R1.H2) (t D : ℕ)
    (r : (Odd t ∧ D%18 = 7) ∨ (Even t ∧ D%18 = 11)) :
    let X := 8^t
    let A := (4*X+3)/7
    let M := (A*D+4)/3
    (∀ q : ℕ, q.Prime → q ∣ M → q%3 = 2 ∧ q^2 ∣ M) → cubes M ≠ (X*D+7)/9 := by
  intro X A M good ec
  have rd : (8^t%9 = 8 ∧ D%18 = 7) ∨ (8^t%9 = 1 ∧ D%18 = 11) := by
    rcases residue t with ⟨ho,x⟩ | ⟨he,x⟩
    · rcases r with ⟨_,u⟩ | ⟨v,_⟩
      · exact .inl ⟨x,u⟩
      · exact (Nat.not_even_iff_odd.mpr ho v).elim
    · rcases r with ⟨v,_⟩ | ⟨_,u⟩
      · exact (Nat.not_even_iff_odd.mpr v he).elim
      · exact .inr ⟨x,u⟩
  obtain ⟨oddM,_,_,product⟩ := rebuild (power_info t).1 rd
  have eq : 3*cubes (2*8^t*M) = 2*8^t*M+2 :=
    (reduced t M oddM).mpr (by rw [ec]; exact product)
  have large : 1 < 2*8^t*M := by
    have m : 0 < M := by have : M%2 = 1 := Nat.odd_iff.mp oddM; omega
    have x : 0 < 8^t := by positivity
    have := Nat.mul_pos x m
    rw [mul_assoc]
    omega
  have even : Even (2*8^t*M) := by rw [mul_assoc]; exact even_two_mul _
  have factors (q : ℕ) (pq : q.Prime) (hq : q ∣ 2*8^t*M) : q = 2 ∨ q ∣ M := by
    rcases pq.dvd_mul.mp hq with hp | hm
    · rw [show 2*8^t = 2^(3*t+1) by rw [pow_succ,pow_mul]; ring] at hp
      exact .inl ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow hp))
    · exact .inr hm
  refine h _ large even (by omega) ?_ ?_ eq
  · intro q pq hq
    rcases factors q pq hq with rfl | hd
    · decide
    · exact (good q pq hd).1
  · intro q pq hne hq
    exact dvd_mul_of_dvd_right (good q pq ((factors q pq hq).resolve_left hne)).2 _

/-- Both families are necessary. Their floor divisions are exact by the two congruences. -/
theorem classification : OMA.R_oeis_a123365_R1_H1_R1.H2 ↔ H1 ∧ H2 :=
  ⟨fun h =>
    ⟨fun t j _ hodd => back h t (18*j+7) (.inl ⟨hodd, by omega⟩),
     fun t j _ heven => back h t (18*j+11) (.inr ⟨heven, by omega⟩)⟩,
   fun h => main h.1 h.2⟩

end OMA.R_oeis_a123365_R1_H1_R1_H2_R1
