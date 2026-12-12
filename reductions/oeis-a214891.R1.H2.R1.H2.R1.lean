import OMAReductions.R_oeis_a214891_R1_H2_R1
import Mathlib

/-!
# A214891: reduce the three remaining residue classes to sums of two squares

The parent reduction by @MBimrose (PR #230999) handles the bounded cases.
Here the fourth powers have the same parity. Their parity is forced for
residues 8 and 12 modulo 16. Removing the exact power of two from the
remaining sum of two squares leaves an odd number tested by its prime
factorization. In residue 8 the next bit of the target determines whether
the two halved fourth-power bases have the same parity.

The theorem `necessary` also proves the converse of the reduction.
-/

namespace OMA.R_oeis_a214891_R1_H2_R1_H2_R1

/-- Multiplication by 2, 4 or 8 does not change the two-square criterion. -/
private theorem scale_test {s r : ℕ} (hs : s = 2 ∨ s = 4 ∨ s = 8) :
    (∃ a b : ℕ, s*r = a^2 + b^2) ↔
      ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r) := by
  constructor
  · intro h q hq hmod
    obtain ⟨pq, qdv, hr⟩ := Nat.mem_primeFactors.mp hq
    have sn : s ≠ 0 := by omega
    have qsr : q ∈ (s*r).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pq, dvd_mul_of_dvd_right qdv s, mul_ne_zero sn hr⟩
    have nq : ¬ q ∣ s := by
      intro hdiv
      have h8 : s ∣ 2^3 := by rcases hs with rfl | rfl | rfl <;> decide
      have hle := Nat.le_of_dvd (by decide : 0 < 2) (pq.dvd_of_dvd_pow (hdiv.trans h8))
      omega
    have : Fact q.Prime := ⟨pq⟩
    have hval := Nat.eq_sq_add_sq_iff.mp h q qsr hmod
    rwa [padicValNat.mul sn hr, padicValNat.eq_zero_of_not_dvd nq, zero_add] at hval
  · intro h
    obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr h
    rcases hs with rfl | rfl | rfl
    · exact Nat.sq_add_sq_mul (show 2 = 1^2 + 1^2 by decide) hxy
    · exact Nat.sq_add_sq_mul (show 4 = 0^2 + 2^2 by decide) hxy
    · exact Nat.sq_add_sq_mul (show 8 = 2^2 + 2^2 by decide) hxy

private theorem fourth_mod (c : ℕ) : c^4 % 16 = c % 2 := by
  have t : ∀ i : Fin 16, i.val^4 % 16 = i.val % 2 := by decide
  rw [Nat.pow_mod]
  have h := t ⟨c % 16, by omega⟩
  change (c % 16)^4 % 16 = c % 16 % 2 at h
  omega

private theorem square_mod (a : ℕ) :
    a^2 % 16 = 0 ∨ a^2 % 16 = 1 ∨ a^2 % 16 = 4 ∨ a^2 % 16 = 9 := by
  have t : ∀ i : Fin 16, i.val^2 % 16 = 0 ∨ i.val^2 % 16 = 1 ∨
      i.val^2 % 16 = 4 ∨ i.val^2 % 16 = 9 := by decide
  rw [Nat.pow_mod]
  exact t ⟨a % 16, by omega⟩

private theorem shapes {m a b c d : ℕ} (hm : m % 4 = 0) (hn : m % 16 ≠ 0)
    (he : m = a^2 + b^2 + c^4 + d^4) :
    (c % 2 = 0 ∧ d % 2 = 0 ∧ (m % 16 = 4 ∨ m % 16 = 8)) ∨
    (c % 2 = 1 ∧ d % 2 = 1 ∧ (m % 16 = 4 ∨ m % 16 = 12)) := by
  have ha := square_mod a
  have hb := square_mod b
  have hc := fourth_mod c
  have hd := fourth_mod d
  omega

private theorem odd_square_sum {r : ℕ} (ho : r % 2 = 1)
    (ht : ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) :
    r % 4 = 1 := by
  obtain ⟨x, y, he⟩ := Nat.eq_sq_add_sq_iff.mpr ht
  have hx := square_mod x
  have hy := square_mod y
  omega

/-- For a target congruent to 8 mod 16, division by 8 leaves
`r + 2*(c^4+d^4)`. Its residue mod 4 records the parity of `c+d`. -/
private theorem next_bit {m c d r : ℕ} (h : m = 8*r + 16*(c^4 + d^4))
    (hr : r % 4 = 1) : m % 32 = 8 ↔ c % 2 = d % 2 := by
  have hc := fourth_mod c
  have hd := fourth_mod d
  omega

/-- Extract the two fourth-power bases and the odd part of the sum of squares. -/
private theorem normalize {m : ℕ} (hm : m % 4 = 0) (hn : m % 16 ≠ 0)
    (h : ∃ a b c d : ℕ, m = a^2 + b^2 + c^4 + d^4) :
    ∃ c d r : ℕ, (∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) ∧
      ((m % 16 = 4 ∧ m = 4*r + 16*(c^4 + d^4) ∧ r % 4 = 1) ∨
       (m % 16 = 8 ∧ m = 8*r + 16*(c^4 + d^4) ∧ r % 4 = 1 ∧ (m % 32 = 8 ↔ c % 2 = d % 2)) ∨
       ((m % 16 = 4 ∨ m % 16 = 12) ∧ m = 2*r + (2*c+1)^4 + (2*d+1)^4 ∧
        r % 8 = if m % 16 = 4 then 1 else 5)) := by
  obtain ⟨a, b, c, d, he⟩ := h
  let z := a^2 + b^2
  rcases shapes hm hn he with ⟨hc, hd, hm'⟩ | ⟨hc, hd, hm'⟩
  · obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero hc
    obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero hd
    have eq : m = z + 16*(u^4 + v^4) := by rw [he]; dsimp [z]; ring
    rcases hm' with h4 | h8
    · have hdiv : 4*(z/4) = z := by omega
      refine ⟨u, v, z/4, (scale_test (s := 4) (by decide)).mp ⟨a, b, hdiv⟩, ?_⟩
      exact Or.inl ⟨h4, by omega, by omega⟩
    · have hdiv : 8*(z/8) = z := by omega
      have ht := (scale_test (s := 8) (r := z/8) (by decide)).mp ⟨a, b, hdiv⟩
      have hr := odd_square_sum (by omega : z/8 % 2 = 1) ht
      have eq' : m = 8*(z/8) + 16*(u^4 + v^4) := by omega
      exact ⟨u, v, z/8, ht, Or.inr (Or.inl ⟨h8, eq', hr, next_bit eq' hr⟩)⟩
  · obtain ⟨u, rfl⟩ : ∃ u, c = 2*u+1 := ⟨c/2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, d = 2*v+1 := ⟨d/2, by omega⟩
    change m = z + _ + _ at he
    have hu := fourth_mod (2*u+1)
    have hv := fourth_mod (2*v+1)
    have hdiv : 2*(z/2) = z := by omega
    refine ⟨u, v, z/2, (scale_test (s := 2) (by decide)).mp ⟨a, b, hdiv⟩,
      Or.inr (Or.inr ⟨hm', by omega, ?_⟩)⟩
    split <;> omega

private theorem restore_even {m c d r s : ℕ} (hs : s = 4 ∨ s = 8)
    (he : m = s*r + 16*(c^4+d^4))
    (ht : ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) :
    ∃ a b u v : ℕ, m = a^2 + b^2 + u^4 + v^4 := by
  obtain ⟨x, y, hxy⟩ := (scale_test (Or.inr hs)).mpr ht
  refine ⟨x, y, 2*c, 2*d, ?_⟩
  rw [he, hxy]
  ring

private theorem restore_odd {m c d r : ℕ}
    (he : m = 2*r + (2*c+1)^4 + (2*d+1)^4)
    (ht : ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) :
    ∃ a b u v : ℕ, m = a^2 + b^2 + u^4 + v^4 := by
  obtain ⟨x, y, hxy⟩ := (scale_test (s := 2) (by decide)).mpr ht
  exact ⟨x, y, 2*c+1, 2*d+1, by rw [he, hxy]⟩

/-- In residue 4 either both fourth powers are even, or both are odd. -/
def H1 : Prop := ∀ m : ℕ, 2000 < m → m % 16 = 4 →
  (∃ c d r : ℕ, m = 4*r + 16*(c^4 + d^4) ∧ r % 4 = 1 ∧
    ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) ∨
  (∃ c d r : ℕ, m = 2*r + (2*c+1)^4 + (2*d+1)^4 ∧ r % 8 = 1 ∧
    ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r))

/-- In residue 8 only even fourth powers work. The sole remaining exception is 4024. -/
def H2 : Prop := ∀ m : ℕ, 2000 < m → m % 16 = 8 → m ≠ 4024 →
  ∃ c d r : ℕ, m = 8*r + 16*(c^4 + d^4) ∧ r % 4 = 1 ∧
    (m % 32 = 8 ↔ c % 2 = d % 2) ∧
    ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)

/-- In residue 12 both fourth powers must be odd. -/
def H3 : Prop := ∀ m : ℕ, 2000 < m → m % 16 = 12 →
  ∃ c d r : ℕ, m = 2*r + (2*c+1)^4 + (2*d+1)^4 ∧ r % 8 = 5 ∧
    ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a214891_R1_H2_R1.H2 := by
  intro h4 h8 h12 m hm hd hn hx
  rcases (by omega : m % 16 = 4 ∨ m % 16 = 8 ∨ m % 16 = 12) with h | h | h
  · rcases h4 m hm h with ⟨c, d, r, he, _, ht⟩ | ⟨c, d, r, he, _, ht⟩
    · exact restore_even (by decide) he ht
    · exact restore_odd he ht
  · have ne : m ≠ 4024 := by rintro rfl; exact hx (by decide)
    obtain ⟨c, d, r, he, _, _, ht⟩ := h8 m hm h ne
    exact restore_even (by decide) he ht
  · obtain ⟨c, d, r, he, _, ht⟩ := h12 m hm h
    exact restore_odd he ht

/-- Each of the three tests is necessary as well as sufficient. -/
theorem necessary (h : OMA.R_oeis_a214891_R1_H2_R1.H2) : H1 ∧ H2 ∧ H3 := by
  have reduce (m : ℕ) (hm : 2000 < m) (hd : m % 4 = 0) (hn : m % 16 ≠ 0)
      (hx : m ≠ 4024) := normalize hd hn (h m hm hd hn (by simp; omega))
  refine ⟨?_, ?_, ?_⟩
  · intro m hm h4
    obtain ⟨c, d, r, ht, cases⟩ := reduce m hm (by omega) (by omega) (by omega)
    rcases cases with ⟨_, he, hr⟩ | ⟨h8, _⟩ | ⟨_, he, hr⟩
    · exact Or.inl ⟨c, d, r, he, hr, ht⟩
    · omega
    · exact Or.inr ⟨c, d, r, he, by simpa [h4] using hr, ht⟩
  · intro m hm h8 hx
    obtain ⟨c, d, r, ht, cases⟩ := reduce m hm (by omega) (by omega) hx
    rcases cases with ⟨h4, _⟩ | ⟨_, he, hr, hbit⟩ | ⟨hodd, _⟩
    · omega
    · exact ⟨c, d, r, he, hr, hbit, ht⟩
    · omega
  · intro m hm h12
    obtain ⟨c, d, r, ht, cases⟩ := reduce m hm (by omega) (by omega) (by omega)
    rcases cases with ⟨h4, _⟩ | ⟨h8, _⟩ | ⟨_, he, hr⟩
    · omega
    · omega
    · exact ⟨c, d, r, he, by simpa [h12] using hr, ht⟩

end OMA.R_oeis_a214891_R1_H2_R1_H2_R1
