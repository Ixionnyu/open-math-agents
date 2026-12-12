import OMAReductions.R_oeis_a123365_R1_H1_R1
import Mathlib

/-!
# Odd cube-count solutions need more than a thousand distinct primes

See https://oeis.org/A123365 and the parent reduction in PR #140158.
For the local formula see also @EN1AK's board observation 1416241.
Write C(n) for the number of cubic residues, including zero.

For every prime p congruent to 2 modulo 3 we count the units and nonunits
separately. Cancelling p³ gives the exact recurrence, hence the three
possible error terms in (p²+p+1)C(p^e) - p^(e+2). In an odd solution the
exponent 1 modulo 3 would make p divide both n and n+2.

There are two independent restrictions on the number of distinct primes.

* finite_support_solutions proves finiteness for every fixed upper bound
  on this number, even allowing 2. Along a subsequence each local density
  tends to 1, p²/(p²+p+1), or a fixed prime-power density. None has a
  denominator divisible by 3. A finite product cannot tend to 1/3.
* For odd n in the parent, the kernel checks a lower product over a sieve
  up to 7200. Together with Bernoulli's inequality this excludes every
  support of size at most 1000, with no bound on primes or exponents.

Only two explicit integer product equations remain. The finiteness proof
does not give an effective upper bound for the primes at a fixed size.
-/

namespace OMA.R_oeis_a123365_R1_H1_R1_H1_R1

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

private lemma cube_cost {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (e : ℕ) :
    p^(e+2) ≤ (p^2+p+1)*cubes (p^e) ∧ (p^2+p+1)*cubes (p^e) ≤ p^(e+2) + (p^2+p+1) := by
  rw [cube_exact hp hm]
  split_ifs <;> omega

private lemma avoid_one {p e : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hr : e % 3 = 1) :
    p ∣ cubes (p^e) := by
  have hd : p ∣ p^2 + p := dvd_add (dvd_pow_self _ (by decide)) dvd_rfl
  have h : p ∣ (p^2+p+1)*cubes (p^e) := by
    rw [cube_exact hp hm, if_pos hr]
    exact dvd_add (dvd_pow_self _ (by omega)) hd
  rw [Nat.add_mul, one_mul] at h
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd (cubes (p^e)))).mpr h

private lemma cube_value {p e : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hr : e % 3 ≠ 1) :
    (p^2+p+1)*cubes (p^e) = p^(e+2) + (if e % 3 = 0 then p+1 else p^2+1) := by
  rw [cube_exact hp hm, if_neg hr]



open Filter Topology



private lemma density_subseq (f : ℕ → ℕ) (hmax : ∀ n : ℕ, 0 < n → f n ≤ n)
    (cost : ∀ p : ℕ, p.Prime → p % 3 = 2 → ∀ e : ℕ,
      p ^ (e + 2) ≤ (p ^ 2 + p + 1) * f (p ^ e) ∧
      (p ^ 2 + p + 1) * f (p ^ e) ≤ p ^ (e + 2) + (p ^ 2 + p + 1))
    (p e : ℕ → ℕ) (hp : ∀ n, (p n).Prime) (hm : ∀ n, p n % 3 = 2) :
    ∃ (s : ℕ → ℕ) (x y : ℕ), StrictMono s ∧ ¬ 3 ∣ y ∧
      Tendsto (fun n => (f (p (s n) ^ e (s n)) : ℝ) / (p (s n) ^ e (s n) : ℕ))
        atTop (𝓝 ((x : ℝ) / y)) := by
  have splitSeq (u : ℕ → ℕ) : Tendsto u atTop atTop ∨
      ∃ (s : ℕ → ℕ) (q : ℕ), StrictMono s ∧ ∀ n, u (s n) = q := by
    by_cases h : ∃ q, ∃ᶠ n in atTop, u n = q
    · obtain ⟨q, hq⟩ := h
      obtain ⟨s, hs, he⟩ := extraction_of_frequently_atTop hq
      exact .inr ⟨s, q, hs, he⟩
    left
    refine tendsto_atTop.2 fun k => ?_
    have he : ∀ᶠ n in atTop, ∀ i ∈ Finset.range k, u n ≠ i :=
      (eventually_all_finset _).2 fun i _ => not_frequently.mp (fun hi => h ⟨i, hi⟩)
    exact he.mono fun n hn => le_of_not_gt fun hlt => hn _ (Finset.mem_range.mpr hlt) rfl
  have bound (q : ℕ) (hq : q.Prime) (hmod : q % 3 = 2) (d : ℕ) :
      (q : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ≤ (f (q ^ d) : ℝ) / (q ^ d : ℕ) ∧
      (f (q ^ d) : ℝ) / (q ^ d : ℕ) ≤ (q : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) + 1 / (q ^ d : ℕ) := by
    have hpos := hq.pos
    obtain ⟨ha, hb⟩ := cost q hq hmod d
    rw [pow_add, mul_comm (q ^ d)] at ha hb
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (f (q ^ d) : ℝ)]
      exact_mod_cast ha
    · field_simp
      norm_cast
      linarith only [hb]
  rcases splitSeq p with ht | ⟨s, q, hs, he⟩
  · refine ⟨id, 1, 1, strictMono_id, by decide, ?_⟩
    have hu : Tendsto (fun n => 1 - 2 / (p n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_natCast_atTop_atTop (R := ℝ) |>.comp ht).const_div_atTop 2)
    simp only [id_eq, Nat.cast_one, div_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu tendsto_const_nhds ?_ ?_
    · intro n
      refine le_trans ?_ (bound _ (hp n) (hm n) (e n)).1
      have h := (hp n).pos
      field_simp
      nlinarith
    · intro n
      have h := (hp n).pos
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hmax _ (pow_pos h _))
  have hq : q.Prime := he 0 ▸ hp (s 0)
  have hmod : q % 3 = 2 := he 0 ▸ hm (s 0)
  rcases splitSeq (fun n => e (s n)) with ht | ⟨t, d, hts, hd⟩
  · refine ⟨s, q ^ 2, q ^ 2 + q + 1, hs, ?_, ?_⟩
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod, hmod]
      decide
    simp only [he, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    have hv : Tendsto (fun n => 1 / (q : ℝ) ^ e (s n)) atTop (𝓝 0) := by
      have h : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      exact ((tendsto_pow_atTop_atTop_of_one_lt h).comp ht).const_div_atTop 1
    have hb (n) := bound q hq hmod (e (s n))
    simp only [Nat.cast_pow] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := (q : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ))).add hv)
      (fun n => (hb n).1) (fun n => (hb n).2)
  · refine ⟨s ∘ t, f (q ^ d), q ^ d, hs.comp hts, ?_, ?_⟩
    · intro h
      have h' := Nat.prime_three.dvd_of_dvd_pow h
      omega
    simp only [Function.comp_apply, he, hd]
    exact tendsto_const_nhds


private lemma peel {r n : ℕ} (hn : 0 < n) (hr : n.primeFactors.card ≤ r+1)
    (hq : ∀ p : ℕ, p.Prime → p ∣ n → p%3 = 2) :
    ∃ p e m : ℕ, p.Prime ∧ p%3 = 2 ∧ 0 < m ∧ m.primeFactors.card ≤ r ∧
      (∀ q : ℕ, q.Prime → q ∣ m → q%3 = 2) ∧ n = p^e*m ∧ (p^e).Coprime m := by
  by_cases h : n = 1
  · subst n
    exact ⟨2,0,1,Nat.prime_two,rfl,by simp,by simp,by
      intro q hq hd
      exact False.elim (hq.ne_one (Nat.dvd_one.mp hd)),by simp,by simp⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨e,m,he,hm,eq,hc⟩ := split_pow p n hp hn.ne' hd
  have hm0 : m ≠ 0 := by intro hz; simp [hz] at eq; omega
  have notin : p ∉ m.primeFactors := fun h => hm (Nat.mem_primeFactors.mp h).2.1
  refine ⟨p,e,m,hp,hq p hp hd,Nat.pos_of_ne_zero hm0,?_,?_,eq,hc⟩
  · rw [eq, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm0,
      Nat.primeFactors_prime_pow (by omega) hp, Finset.singleton_union,
      Finset.card_insert_of_notMem notin] at hr
    omega
  · intro q hq' hd'
    exact hq q hq' (eq ▸ dvd_mul_of_dvd_right hd' _)

private lemma ratio_subseq
    (cost : ∀ p : ℕ, p.Prime → p%3 = 2 → ∀ e : ℕ,
      p^(e+2) ≤ (p^2+p+1)*cubes (p^e) ∧ (p^2+p+1)*cubes (p^e) ≤ p^(e+2)+(p^2+p+1))
    (r : ℕ) (u : ℕ → ℕ) (hu : ∀ n, 0 < u n)
    (hr : ∀ n, (u n).primeFactors.card ≤ r)
    (hq : ∀ n q : ℕ, q.Prime → q ∣ u n → q%3 = 2) :
    ∃ (s : ℕ → ℕ) (x y : ℕ), StrictMono s ∧ ¬ 3 ∣ y ∧
      Tendsto (fun n => (cubes (u (s n)) : ℝ) / (u (s n) : ℝ)) atTop (𝓝 ((x:ℝ)/y)) := by
  induction r generalizing u with
  | zero =>
    have one (n) : u n = 1 := by
      have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hr n)))
      exact this.resolve_left (hu n).ne'
    refine ⟨id,1,1,strictMono_id,by decide,?_⟩
    simp [one,L1_cubes_one]
  | succ r ih =>
    choose p e m hp hp3 hm hmr hmq he hc using fun n => peel (hu n) (hr n) (hq n)
    obtain ⟨s,a,b,hs,hb,hl⟩ := density_subseq cubes L2_cubes_le cost p e hp hp3
    obtain ⟨t,c,d,ht,hd,hl'⟩ := ih (fun n => m (s n)) (fun n => hm (s n))
      (fun n => hmr (s n)) (fun n => hmq (s n))
    refine ⟨s ∘ t,a*c,b*d,hs.comp ht,fun h => (Nat.prime_three.dvd_mul.mp h).elim hb hd,?_⟩
    have H := (hl.comp ht.tendsto_atTop).mul hl'
    simp only [Function.comp_apply, he, L3_cubes_mul _ _ (hc _), Nat.cast_mul, mul_div_mul_comm]
    simpa only [Function.comp_def, mul_div_mul_comm] using H

/-- Uniform finiteness for each fixed number of distinct prime factors. -/
theorem finite_support_solutions (r : ℕ) :
    {n : ℕ | 0 < n ∧ n.primeFactors.card ≤ r ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q%3 = 2) ∧ 3*cubes n = n+2}.Finite := by
  rw [Set.finite_iff_bddAbove]
  by_contra h
  rw [not_bddAbove_iff] at h
  choose u hu hi using h
  have pos (n) : 0 < u n := (hu n).1
  obtain ⟨s,x,y,hs,hy,H⟩ := ratio_subseq (fun _ hp hm => cube_cost hp hm) r u pos
    (fun n => (hu n).2.1) (fun n => (hu n).2.2.1)
  have ht : Tendsto (fun n => (u (s n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => (hi (s n)).le) hs.tendsto_atTop)
  have ident (n) : 3 * ((cubes (u (s n)) : ℝ) / (u (s n) : ℝ)) = 1 + 2 / (u (s n) : ℝ) := by
    have he : 3 * (cubes (u (s n)) : ℝ) = u (s n) + 2 := by exact_mod_cast (hu (s n)).2.2.2
    rw [← mul_div_assoc, he, add_div, div_self (by exact_mod_cast (pos (s n)).ne')]
  have he := H.const_mul 3
  simp only [ident] at he
  have eq := tendsto_nhds_unique he ((ht.const_div_atTop 2).const_add 1)
  rw [add_zero, ← mul_div_assoc, div_eq_iff (by exact_mod_cast (show y ≠ 0 by omega)),
    one_mul] at eq
  exact hy ⟨x, by exact_mod_cast eq.symm⟩

private lemma factor {n : ℕ} (hn : 0 < n) :
    cubes n = ∏ p ∈ n.primeFactors, cubes (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one hn.ne',
    Nat.prod_factorization_eq_prod_primeFactors]

private lemma ratios {n : ℕ} (hn : 0 < n)
    (hq : ∀ p : ℕ, p.Prime → p ∣ n → p%3 = 2) :
    (∏ p ∈ n.primeFactors, (p:ℝ)^2 / ((p:ℝ)^2+p+1)) ≤ (cubes n:ℝ)/n := by
  have h (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p:ℝ)^2 / ((p:ℝ)^2+p+1) ≤
        (cubes (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℕ) := by
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have pos := pr.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ ((p:ℝ)^2+p+1)]
    have low := (cube_cost pr (hq p pr hd) (n.factorization p)).1
    rw [pow_add, mul_comm] at low
    exact_mod_cast low
  refine le_trans (Finset.prod_le_prod (fun p _ => by positivity) h) ?_
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← factor hn,
    ← Nat.prod_primeFactors_pow_factorization hn.ne']

private lemma conditions {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hq : ∀ p : ℕ, p.Prime → p ∣ n → p%3 = 2) (he : 3*cubes n = n+2) :
    (∀ p ∈ n.primeFactors, p.Prime ∧ p%6 = 5 ∧ n.factorization p % 3 ≠ 1) ∧
    3 * (∏ p ∈ n.primeFactors, (p^(n.factorization p+2) +
      (if n.factorization p % 3 = 0 then p+1 else p^2+1))) =
      (n+2) * ∏ p ∈ n.primeFactors, (p^2+p+1) := by
  have pos : 0 < n := by omega
  have ok (p : ℕ) (hp : p ∈ n.primeFactors) :
      p.Prime ∧ p%6 = 5 ∧ n.factorization p % 3 ≠ 1 := by
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have mod := hq p pr hd
    have odd : ¬ 2 ∣ p := fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h.trans hd))
    refine ⟨pr,by omega,?_⟩
    intro bad
    have div : p ∣ cubes n := by
      rw [factor pos]
      exact (avoid_one pr mod bad).trans (Finset.dvd_prod_of_mem _ hp)
    have h : p ∣ n+2 := he ▸ dvd_mul_of_dvd_right div 3
    have eq := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right hd).mp h)
    omega
  refine ⟨ok,?_⟩
  have eq : (∏ p ∈ n.primeFactors, (p^(n.factorization p+2) +
      (if n.factorization p % 3 = 0 then p+1 else p^2+1))) =
      ∏ p ∈ n.primeFactors, ((p^2+p+1)*cubes (p^n.factorization p)) := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨pr, hm, hr⟩ := ok p hp
    exact (cube_value pr (by omega) hr).symm
  rw [eq, Finset.prod_mul_distrib, ← factor pos, ← he]
  ring

open Finset

-- Sieve the progression 6i+5 below 7200 with the primes up to 31.
-- The progression starts 5,11,17,23,29, so all its terms ≤ 31 are retained.
set_option maxHeartbeats 500000 in
private lemma certificate :
    let T := ((range 1200).map (⟨fun i => 6*i+5, by intro x y he; dsimp at he; omega⟩ : ℕ ↪ ℕ)).filter
      (fun p => p ≤ 31 ∨ Nat.gcd p (Nat.factorial 31) = 1)
    397 * (∏ p ∈ T, (p^2+p+1)) < 1000 * (∏ p ∈ T, p^2) := by
  decide +kernel

private lemma many_primes (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ p % 6 = 5)
    (hc : S.card ≤ 1000) :
    (17:ℝ)/50 < ∏ p ∈ S, (p:ℝ)^2 / ((p:ℝ)^2+p+1) := by
  let T := ((range 1200).map (⟨fun i => 6*i+5, by intro x y he; dsimp at he; omega⟩ : ℕ ↪ ℕ)).filter
    (fun p => p ≤ 31 ∨ Nat.gcd p (Nat.factorial 31) = 1)
  let f (p : ℕ) := (p:ℝ)^2 / ((p:ℝ)^2+p+1)
  have pos (p : ℕ) : 0 < (p:ℝ)^2+p+1 := by positivity
  have low : (397:ℝ)/1000 < ∏ p ∈ T, f p := by
    dsimp only [f]
    rw [prod_div_distrib, div_lt_div_iff₀ (by norm_num) (prod_pos (fun p _ => pos p)),
      mul_comm _ (1000:ℝ)]
    have cert : 397 * (∏ p ∈ T, (p^2+p+1)) < 1000 * (∏ p ∈ T, p^2) := certificate
    exact_mod_cast cert
  have sub : S.filter (fun p => p < 7200) ⊆ T := by
    intro p hp
    obtain ⟨hs,lt⟩ := mem_filter.mp hp
    obtain ⟨pr,mod⟩ := h p hs
    refine mem_filter.mpr ⟨mem_map.mpr ⟨p/6, mem_range.mpr (by omega), ?_⟩, ?_⟩
    · change 6*(p/6)+5 = p
      omega
    · exact or_iff_not_imp_left.mpr fun gt => (pr.coprime_factorial_of_lt (by omega)).gcd_eq_one
  have small : (397:ℝ)/1000 < ∏ p ∈ S with p < 7200, f p := by
    refine low.trans_le (prod_le_prod_of_subset_of_le_one sub (fun p _ => div_nonneg (sq_nonneg _) (pos p).le) ?_)
    intro p _ _
    unfold f
    exact div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) p]) (pos p).le
  let U := S.filter fun p => ¬ p < 7200
  have large : (31:ℝ)/36 ≤ ∏ p ∈ U, f p := by
    have card : (U.card : ℝ) ≤ 1000 := by
      exact_mod_cast (card_filter_le _ _).trans hc
    calc
      _ ≤ 1 + (U.card:ℝ) * (-(1:ℝ)/7200) := by linarith only [card]
      _ ≤ (1 + (-(1:ℝ)/7200)) ^ U.card := one_add_mul_le_pow (by norm_num) _
      _ = ∏ _p ∈ U, (1 + (-(1:ℝ)/7200)) := (prod_const _).symm
      _ ≤ ∏ p ∈ U, f p := by
        refine prod_le_prod (fun _ _ => by norm_num) (fun p hp => ?_)
        have ge : (7200:ℝ) ≤ p := by exact_mod_cast le_of_not_gt (mem_filter.mp hp).2
        apply (le_div_iff₀ (pos p)).mpr
        nlinarith only [ge]
  rw [← prod_filter_mul_prod_filter_not S (fun p => p < 7200)]
  exact lt_of_lt_of_le (by norm_num : (17:ℝ)/50 < 397/1000 * (31/36))
    (mul_le_mul small.le large (by norm_num) (by linarith only [small]))

theorem wide {n : ℕ} (hn : 1 < n) (hq : ∀ p : ℕ, p.Prime → p ∣ n → p%3 = 2)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p^2 ∣ n)
    (h : ∀ p ∈ n.primeFactors, p.Prime ∧ p%6 = 5)
    (he : 3*cubes n = n+2) : 1000 < n.primeFactors.card := by
  by_contra! hsmall
  have pos : 0 < n := by omega
  have bound := ratios pos hq
  have high := (many_primes _ h hsmall).trans_le bound
  rw [lt_div_iff₀ (by positivity)] at high
  have eq : 3*(cubes n:ℝ) = n+2 := by exact_mod_cast he
  have tiny : n < 100 := by exact_mod_cast (show (n:ℝ) < 100 by linarith)
  have only (p : ℕ) (hp : p ∈ n.primeFactors) : p = 5 := by
    obtain ⟨prime,hm⟩ := h p hp
    have le := Nat.le_of_dvd pos (hs p prime (by omega) (Nat.mem_primeFactors.mp hp).2.1)
    have : p < 10 := by nlinarith
    omega
  obtain ⟨q,hq',hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have one : n.primeFactors = {5} := by
    have mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq',hd,pos.ne'⟩
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨only q mem ▸ mem,only⟩
  rw [one,prod_singleton, le_div_iff₀ (by positivity)] at bound
  norm_num at bound
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- All exponents divisible by three. -/
def H1 : Prop :=
  ∀ n : ℕ, n%3 = 1 → 1000 < n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p%6 = 5 ∧ n.factorization p % 3 = 0) →
    3 * (∏ p ∈ n.primeFactors, (p^(n.factorization p+2) + (p+1))) ≠
      (n+2) * ∏ p ∈ n.primeFactors, (p^2+p+1)

/-- At least one exponent congruent to two, none congruent to one. -/
def H2 : Prop :=
  ∀ n : ℕ, n%3 = 1 → 1000 < n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p%6 = 5 ∧ n.factorization p % 3 ≠ 1) →
    (∃ p ∈ n.primeFactors, n.factorization p % 3 = 2) →
    3 * (∏ p ∈ n.primeFactors, (p^(n.factorization p+2) +
      (if n.factorization p % 3 = 0 then p+1 else p^2+1))) ≠
      (n+2) * ∏ p ∈ n.primeFactors, (p^2+p+1)

theorem main : H1 → H2 → OMA.R_oeis_a123365_R1_H1_R1.H1 := by
  intro h₁ h₂ n hn ho hmod hq hs he
  obtain ⟨h,eq⟩ := conditions hn ho hq he
  have hc := wide hn hq hs (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩) he
  by_cases hex : ∃ p ∈ n.primeFactors, n.factorization p % 3 = 2
  · exact h₂ n hmod hc (fun p hp => (h p hp).2) hex eq
  push Not at hex
  have zero (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p % 3 = 0 := by
    have := (h p hp).2.2
    specialize hex p hp
    omega
  apply h₁ n hmod hc (fun p hp => ⟨(h p hp).2.1,zero p hp⟩)
  rw [← eq]
  congr 1
  exact Finset.prod_congr rfl fun p hp => by rw [if_pos (zero p hp)]

end OMA.R_oeis_a123365_R1_H1_R1_H1_R1
