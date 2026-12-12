import OMAReductions.R_arxiv_2107_03197_R1
import Mathlib

/-!
# Integral circle coordinates for perfect triangles with even longest side

This reduces the even branch of @DevinWatson's primitive-triple reduction for
A. N. W. Hone, *Heron triangles with two rational medians and Somos-5 sequences*
(https://arxiv.org/abs/2107.03197). The argument uses the side and median equations
directly.

Write C = 2d. The median opposite C is w, with 4w² = 2A² + 2B² − C².
Primitivity and the first median equation force A and B odd, so B < C and
r = (B² − A²)/8 is integral. The five-square conditions for the normalized point
t = 2r/d², u = √((dw)² − 4r²)/d² at offsets −3, −1, 0, 1, 3 now become integral.
Indeed t² + u² = (w/d)² and the four other squared distances multiplied by d²
are d² + w² ± 4r and 9d² + w² ± 12r. The remaining square is the height equation
obtained from Heron's formula. The bound w² + 4r < 3d² expresses B < C and also
gives 2r < d² since d² + w² − 4r = A² > 0.

The two branches distinguish whether the central radius w/d in lowest terms has
even denominator or even numerator. Both retain primitivity and the strict triangle
bounds, including the isosceles possibility r = 0. The theorem `necessary`
reconstructs the ordered primitive triangle from either system, so the two branches
together are equivalent to the original even-side assertion.
-/

namespace OMA.R_arxiv_2107_03197_R1_H1_R1

private lemma integral_median {A B C : ℕ}
    (h : IsSquare ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ)) :
    ∃ m : ℕ, 2 * B ^ 2 + 2 * C ^ 2 = A ^ 2 + m ^ 2 := by
  obtain ⟨x, hx⟩ := (Rat.isSquare_intCast_iff.mp h).exists_sq
  refine ⟨x.natAbs, ?_⟩
  zify
  rw [sq_abs]
  linarith

private lemma square_classes (n : ℕ) :
    (Even n ∧ n ^ 2 % 4 = 0) ∨ (Odd n ∧ n ^ 2 % 8 = 1) := by
  rcases Nat.even_or_odd n with h | h
  · left
    refine ⟨h, ?_⟩
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp h
    rw [mul_pow]
    omega
  · right
    refine ⟨h, ?_⟩
    obtain ⟨k, rfl⟩ := h
    obtain ⟨p, hp⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
    have he : (2 * k + 1) ^ 2 = 8 * p + 1 := by nlinarith
    omega

private lemma odd_sides {A B C m : ℕ}
    (hg : Nat.gcd A (Nat.gcd B C) = 1) (hc : Even C)
    (hm : 2 * B ^ 2 + 2 * C ^ 2 = A ^ 2 + m ^ 2) :
    Odd A ∧ Odd B ∧ A ^ 2 % 8 = 1 ∧ B ^ 2 % 8 = 1 := by
  have hc2 : C ^ 2 % 4 = 0 :=
    ((square_classes C).resolve_right (fun h => Nat.not_even_iff_odd.mpr h.1 hc)).2
  rcases square_classes A with ⟨ha, ha2⟩ | ⟨ha, ha2⟩ <;>
    rcases square_classes B with ⟨hb, hb2⟩ | ⟨hb, hb2⟩
  · have hh : 2 ∣ Nat.gcd A (Nat.gcd B C) := Nat.dvd_gcd (even_iff_two_dvd.mp ha)
      (Nat.dvd_gcd (even_iff_two_dvd.mp hb) (even_iff_two_dvd.mp hc))
    omega
  · rcases square_classes m with h | h <;> omega
  · rcases square_classes m with h | h <;> omega
  · exact ⟨ha, hb, ha2, hb2⟩

private lemma primitive_parameters {A B d w r : ℕ}
    (hg : Nat.gcd A (Nat.gcd B (2 * d)) = 1)
    (ha : d ^ 2 + w ^ 2 = A ^ 2 + 4 * r)
    (hb : d ^ 2 + w ^ 2 + 4 * r = B ^ 2) :
    Nat.gcd d (Nat.gcd w r) = 1 := by
  apply Nat.coprime_of_dvd'
  intro p hp hd hwr
  have hw := hwr.trans (Nat.gcd_dvd_left w r)
  have hr := hwr.trans (Nat.gcd_dvd_right w r)
  have hsum : p ∣ d ^ 2 + w ^ 2 := dvd_add (dvd_pow hd (by decide)) (dvd_pow hw (by decide))
  have hA : p ∣ A := hp.dvd_of_dvd_pow (n := 2) (by
    rw [ha] at hsum
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hr 4)).mpr hsum)
  have hB : p ∣ B := hp.dvd_of_dvd_pow (n := 2) (by
    rw [← hb]
    exact dvd_add hsum (dvd_mul_of_dvd_right hr 4))
  rw [← hg]
  exact Nat.dvd_gcd hA (Nat.dvd_gcd hB (dvd_mul_of_dvd_right hd 2))

private lemma height_identity {A B d w r : ℕ}
    (ha : d ^ 2 + w ^ 2 = A ^ 2 + 4 * r)
    (hb : d ^ 2 + w ^ 2 + 4 * r = B ^ 2) :
    (A + B + ↑(2 * d) : ℤ) * (-A + B + ↑(2 * d)) *
      (A - B + ↑(2 * d)) * (A + B - ↑(2 * d)) =
        16 * (((d : ℤ) * w) ^ 2 - 4 * r ^ 2) := by
  zify at ha hb
  have hm : 2 * (A : ℤ) ^ 2 + 2 * B ^ 2 - (2 * d) ^ 2 = 4 * w ^ 2 := by linarith
  have hdiff : (B : ℤ) ^ 2 - A ^ 2 = 8 * r := by linarith
  calc
    (A + B + ↑(2 * d) : ℤ) * (-A + B + ↑(2 * d)) *
      (A - B + ↑(2 * d)) * (A + B - ↑(2 * d)) =
        ((2 : ℤ) * d) ^ 2 * (2 * (A : ℤ) ^ 2 + 2 * B ^ 2 - (2 * d) ^ 2) -
          ((B : ℤ) ^ 2 - A ^ 2) ^ 2 := by push_cast; ring
    _ = _ := by rw [hm, hdiff]; ring

/-- The area equation becomes a Pythagorean condition after dividing the four-factor
Heron product by sixteen. Its positivity also excludes the degenerate circle endpoints. -/
private lemma height {A B d w r : ℕ} (hAB : A ≤ B) (hBC : B ≤ 2 * d)
    (hCA : 2 * d < A + B) (ha : d ^ 2 + w ^ 2 = A ^ 2 + 4 * r)
    (hb : d ^ 2 + w ^ 2 + 4 * r = B ^ 2)
    (h : IsSquare (((A + B + ↑(2 * d) : ℤ) * (-A + B + ↑(2 * d)) *
      (A - B + ↑(2 * d)) * (A + B - ↑(2 * d)) : ℤ) : ℚ)) :
    2 * r < d * w ∧ IsSquare ((d * w) ^ 2 - 4 * r ^ 2) := by
  let P : ℤ := (A + B + ↑(2 * d) : ℤ) * (-A + B + ↑(2 * d)) *
    (A - B + ↑(2 * d)) * (A + B - ↑(2 * d))
  have hpos : 0 < P := by
    exact mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have heq : P = 16 * (((d : ℤ) * w) ^ 2 - 4 * r ^ 2) := by
    exact height_identity ha hb
  have ht : 4 * r ^ 2 < (d * w) ^ 2 := by
    zify
    linarith
  constructor
  · by_contra! hle
    nlinarith [Nat.pow_le_pow_left hle 2]
  · apply Rat.isSquare_natCast_iff.mp
    obtain ⟨x, hx⟩ := h.exists_sq
    change (P : ℚ) = x ^ 2 at hx
    rw [heq] at hx
    push_cast at hx
    refine ⟨x / 4, ?_⟩
    rw [Nat.cast_sub ht.le]
    push_cast
    linarith

/-- Even half-base and odd median opposite the base. -/
def H1 : Prop :=
  ¬ ∃ d w r : ℕ, Even d ∧ Odd w ∧ Nat.gcd d (Nat.gcd w r) = 1 ∧
    2 * r < d * w ∧ w ^ 2 + 4 * r < 3 * d ^ 2 ∧
    IsSquare ((d * w) ^ 2 - 4 * r ^ 2) ∧
    IsSquare (d ^ 2 + w ^ 2 - 4 * r) ∧ IsSquare (d ^ 2 + w ^ 2 + 4 * r) ∧
    IsSquare (9 * d ^ 2 + w ^ 2 - 12 * r) ∧ IsSquare (9 * d ^ 2 + w ^ 2 + 12 * r)

/-- Odd half-base and even median opposite the base. -/
def H2 : Prop :=
  ¬ ∃ d w r : ℕ, Odd d ∧ Even w ∧ Nat.gcd d (Nat.gcd w r) = 1 ∧
    2 * r < d * w ∧ w ^ 2 + 4 * r < 3 * d ^ 2 ∧
    IsSquare ((d * w) ^ 2 - 4 * r ^ 2) ∧
    IsSquare (d ^ 2 + w ^ 2 - 4 * r) ∧ IsSquare (d ^ 2 + w ^ 2 + 4 * r) ∧
    IsSquare (9 * d ^ 2 + w ^ 2 - 12 * r) ∧ IsSquare (9 * d ^ 2 + w ^ 2 + 12 * r)

theorem main : H1 → H2 → OMA.R_arxiv_2107_03197_R1.H1 := by
  rintro h1 h2 ⟨A, B, C, _, hAB, hBC, hCA, hg, hc, hP, hM, hN, hL⟩
  obtain ⟨M, hm⟩ := integral_median hM
  obtain ⟨N, hn⟩ := integral_median hN
  obtain ⟨L, hl⟩ := integral_median hL
  obtain ⟨_, hob, ha2, hb2⟩ := odd_sides hg hc hm
  have hlt : B < C := hBC.lt_of_ne (by
    intro he
    exact Nat.not_even_iff_odd.mpr hob (he.symm ▸ hc))
  obtain ⟨d, rfl⟩ := even_iff_two_dvd.mp hc
  rw [mul_pow] at hm hn hl
  have hev : Even L := by
    rcases square_classes L with h | h
    · exact h.1
    · omega
  obtain ⟨w, rfl⟩ := even_iff_two_dvd.mp hev
  rw [mul_pow 2 w] at hl
  obtain ⟨r, hr⟩ : ∃ r : ℕ, B ^ 2 = A ^ 2 + 8 * r := by
    have := Nat.pow_le_pow_left hAB 2
    exact ⟨(B ^ 2 - A ^ 2) / 8, by omega⟩
  have ha : d ^ 2 + w ^ 2 = A ^ 2 + 4 * r := by omega
  have hb : d ^ 2 + w ^ 2 + 4 * r = B ^ 2 := by omega
  have hw : w ^ 2 + 4 * r < 3 * d ^ 2 := by nlinarith
  obtain ⟨hpos, hu⟩ := height hAB hBC hCA ha hb hP
  have hp := primitive_parameters hg ha hb
  have hsa : IsSquare (d ^ 2 + w ^ 2 - 4 * r) := ⟨A, by rw [← sq]; omega⟩
  have hsb : IsSquare (d ^ 2 + w ^ 2 + 4 * r) := ⟨B, by rw [← sq]; omega⟩
  have hsn : IsSquare (9 * d ^ 2 + w ^ 2 - 12 * r) := ⟨N, by rw [← sq]; omega⟩
  have hsm : IsSquare (9 * d ^ 2 + w ^ 2 + 12 * r) := ⟨M, by rw [← sq]; omega⟩
  rcases square_classes d with hd | hd <;> rcases square_classes w with hv | hv
  · omega
  · exact h1 ⟨d, w, r, hd.1, hv.1, hp, hpos, hw, hu, hsa, hsb, hsn, hsm⟩
  · exact h2 ⟨d, w, r, hd.1, hv.1, hp, hpos, hw, hu, hsa, hsb, hsn, hsm⟩
  · omega

private lemma primitive_sides {A B d w r : ℕ}
    (hpar : (Even d ∧ Odd w) ∨ (Odd d ∧ Even w))
    (hg : Nat.gcd d (Nat.gcd w r) = 1)
    (ha : d ^ 2 + w ^ 2 = A ^ 2 + 4 * r)
    (hb : d ^ 2 + w ^ 2 + 4 * r = B ^ 2) :
    Nat.gcd A (Nat.gcd B (2 * d)) = 1 := by
  apply Nat.coprime_of_dvd'
  intro p hp hA hBC
  have hB := hBC.trans (Nat.gcd_dvd_left B (2 * d))
  have hC := hBC.trans (Nat.gcd_dvd_right B (2 * d))
  have hA2 : p ∣ A ^ 2 := dvd_pow hA (by decide)
  have h2 : ¬ p ∣ 2 := by
    intro hp2
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst p
    have hodd : Odd (d ^ 2 + w ^ 2) := by
      rcases hpar with ⟨hd, hw⟩ | ⟨hd, hw⟩
      · exact (hd.pow_of_ne_zero (by decide)).add_odd hw.pow
      · exact hd.pow.add_even (hw.pow_of_ne_zero (by decide))
    rw [Nat.odd_iff] at hodd
    omega
  have hd : p ∣ d := (hp.dvd_mul.mp hC).resolve_left h2
  have hr : p ∣ r := by
    have h8 : ¬ p ∣ 8 := fun h => h2 (hp.dvd_of_dvd_pow (n := 3) h)
    have hsum : p ∣ A ^ 2 + 8 * r := by
      rw [show A ^ 2 + 8 * r = B ^ 2 by omega]
      exact dvd_pow hB (by decide)
    exact (hp.dvd_mul.mp ((Nat.dvd_add_iff_right hA2).mpr hsum)).resolve_left h8
  have hw : p ∣ w := hp.dvd_of_dvd_pow (n := 2) (by
    apply (Nat.dvd_add_iff_right (dvd_pow hd (by decide : 2 ≠ 0))).mpr
    rw [ha]
    exact dvd_add hA2 (dvd_mul_of_dvd_right hr 4))
  rw [← hg]
  exact Nat.dvd_gcd hd (Nat.dvd_gcd hw hr)

/-- Reconstruct the triangle in the opposite direction. Strict inequalities ensure
that none of the natural-number subtractions can mask a negative radicand. -/
private lemma reconstruct {d w r : ℕ}
    (hpar : (Even d ∧ Odd w) ∨ (Odd d ∧ Even w))
    (hg : Nat.gcd d (Nat.gcd w r) = 1) (hpos : 2 * r < d * w)
    (hmax : w ^ 2 + 4 * r < 3 * d ^ 2)
    (hu : IsSquare ((d * w) ^ 2 - 4 * r ^ 2))
    (hsa : IsSquare (d ^ 2 + w ^ 2 - 4 * r))
    (hsb : IsSquare (d ^ 2 + w ^ 2 + 4 * r))
    (hsn : IsSquare (9 * d ^ 2 + w ^ 2 - 12 * r))
    (hsm : IsSquare (9 * d ^ 2 + w ^ 2 + 12 * r)) :
    ¬ OMA.R_arxiv_2107_03197_R1.H1 := by
  obtain ⟨A, hA⟩ := hsa.exists_sq
  obtain ⟨B, hb⟩ := hsb.exists_sq
  obtain ⟨N, hN⟩ := hsn.exists_sq
  obtain ⟨M, hm⟩ := hsm.exists_sq
  obtain ⟨U, hU⟩ := hu.exists_sq
  have ha0 : 4 * r < d ^ 2 + w ^ 2 := by
    zify at hpos ⊢
    linarith only [hpos, sq_nonneg ((d : ℤ) - w)]
  have hn0 : 12 * r < 9 * d ^ 2 + w ^ 2 := by
    zify at hpos ⊢
    linarith only [hpos, sq_nonneg (3 * (d : ℤ) - w)]
  have hu0 : 4 * r ^ 2 < (d * w) ^ 2 := by
    simpa only [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] using Nat.pow_lt_pow_left hpos two_ne_zero
  have ha : d ^ 2 + w ^ 2 = A ^ 2 + 4 * r := by omega
  have hn : 9 * d ^ 2 + w ^ 2 = N ^ 2 + 12 * r := by omega
  have hev : (d * w) ^ 2 = U ^ 2 + 4 * r ^ 2 := by omega
  have hprim := primitive_sides hpar hg ha hb
  have hab : A ≤ B := (Nat.pow_le_pow_iff_left two_ne_zero).mp (by omega)
  have hbc : B ≤ 2 * d := (Nat.pow_le_pow_iff_left two_ne_zero).mp (by rw [mul_pow]; omega)
  have hUpos : 0 < U ^ 2 := by omega
  let P : ℤ := (A + B + ↑(2 * d) : ℤ) * (-A + B + ↑(2 * d)) *
    (A - B + ↑(2 * d)) * (A + B - ↑(2 * d))
  have hP : P = 16 * (U : ℤ) ^ 2 := by
    zify at hev
    unfold P
    rw [height_identity ha hb]
    linarith only [hev]
  have hca : 2 * d < A + B := by
    by_contra! hle
    have hnonpos : P ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
    zify at hUpos
    omega
  intro impossible
  apply impossible
  refine ⟨A, B, 2 * d, by omega, hab, hbc, hca, hprim, even_two_mul d, ?_, ?_, ?_, ?_⟩
  · apply Rat.isSquare_intCast_iff.mpr
    refine ⟨4 * (U : ℤ), ?_⟩
    change P = _
    rw [hP]
    ring
  · apply Rat.isSquare_intCast_iff.mpr
    refine ⟨(M : ℤ), ?_⟩
    zify at ha hb hm
    push_cast
    linarith only [ha, hb, hm]
  · apply Rat.isSquare_intCast_iff.mpr
    refine ⟨(N : ℤ), ?_⟩
    zify at ha hb hn
    push_cast
    linarith only [ha, hb, hn]
  · apply Rat.isSquare_intCast_iff.mpr
    refine ⟨2 * (w : ℤ), ?_⟩
    zify at ha hb
    push_cast
    linarith only [ha, hb]

/-- Neither branch introduces spurious solutions. -/
theorem necessary : OMA.R_arxiv_2107_03197_R1.H1 → H1 ∧ H2 := by
  intro h
  constructor
  · rintro ⟨d, w, r, hd, hw, hg, hp, hm, hu, ha, hb, hn, hM⟩
    exact reconstruct (Or.inl ⟨hd, hw⟩) hg hp hm hu ha hb hn hM h
  · rintro ⟨d, w, r, hd, hw, hg, hp, hm, hu, ha, hb, hn, hM⟩
    exact reconstruct (Or.inr ⟨hd, hw⟩) hg hp hm hu ha hb hn hM h

end OMA.R_arxiv_2107_03197_R1_H1_R1
