import OMAReductions.R_oeis_a308394_R2_H2_R1
import Mathlib

/-!
# An effective bound on the smaller prime in the cubic case of A308394

The parent reduction by @Eloitor (PR #260236) lifts the roots ±1 modulo
p to precision p⁴. Here a recurrence lifts either root to arbitrary
precision with explicit control of the size of the representative.
Writing k = ⌊(r+1)/3⌋, the archimedean size of q then forces p ≤ 512^k.
Thus each fixed exponent now leaves finitely many candidate prime pairs.
-/

namespace OMA.R_oeis_a308394_R2_H2_R1_H1_R1

/-- At precision j+1 we replace powers of the displacement δ from the
root by small representatives. Multiplying by 2^d clears the divisions
by the derivative 2. Each recursive call decreases d = 2j + 1 - i. -/
private theorem lift {p δ u : ℤ} {a : ℕ} (hp : 1 ≤ p) (hu : |u| = 1)
    (hd : p ∣ δ) (e : 2*δ + 3*u*δ^2 + δ^3 + p = p^a)
    (d j i : ℕ) (hdim : d = 2*j+1-i) (hj : j < a) :
    ∃ z : ℤ, p^(j+1) ∣ 2^d*δ^i-z ∧ |z| ≤ 5^d*p^j := by
  induction d using Nat.strong_induction_on generalizing j i with
  | h d ih =>
    by_cases large : j < i
    · have hdiv := (pow_dvd_pow p (show j+1 ≤ i from large)).trans (pow_dvd_pow_of_dvd hd i)
      refine ⟨0, by simpa using dvd_mul_of_dvd_right hdiv ((2 : ℤ)^d), ?_⟩
      rw [abs_zero]
      positivity
    cases i with
    | zero =>
      refine ⟨2^d, by simp, ?_⟩
      rw [abs_of_pos (by positivity)]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℤ) ≤ 5) d)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp))
    | succ i =>
      obtain _ | j := j
      · omega
      obtain ⟨b, rfl⟩ : ∃ b, d = b+2 := ⟨d-2, by omega⟩
      obtain ⟨x, dx, bx⟩ := ih (b+1) (by omega) j i (by omega) (by omega)
      obtain ⟨y, dy, by'⟩ := ih (b+1) (by omega) (j+1) (i+2) (by omega) hj
      obtain ⟨z, dz, bz⟩ := ih b (by omega) (j+1) (i+3) (by omega) hj
      refine ⟨-(p*x + 3*u*y + 2*z), ?_, ?_⟩
      · have d₀ := dvd_mul_of_dvd_right
          (pow_dvd_pow p (show j+1+1 ≤ a from hj)) (2^(b+1)*δ^i)
        have d₁ : p^(j+1+1) ∣ p * (2^(b+1)*δ^i - x) := by
          rw [pow_succ', mul_dvd_mul_iff_left (by omega : p ≠ 0)]
          exact dx
        convert dvd_sub (dvd_sub (dvd_sub d₀ d₁) (dvd_mul_of_dvd_right dy (3*u)))
          (dvd_mul_of_dvd_right dz 2) using 1 <;> first | rfl | (rw [← e]; ring)
      · rw [abs_neg]
        refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, hu, abs_of_pos (by omega : 0 < p)]
        norm_num
        rw [show b+2 = b+1+1 by omega, pow_succ (5 : ℤ) (b+1), pow_succ p]
        rw [pow_succ p] at by' bz
        rw [pow_succ (5 : ℤ) b] at bx by' ⊢
        nlinarith only [mul_le_mul_of_nonneg_left bx (by omega : 0 ≤ p), by', bz,
          show 0 ≤ (5 : ℤ)^b*p^j*p by positivity]

/-- The gap between the sizes p^k and p^(k+1) contains q with room
on both sides when p > 512^k. -/
private theorem window {p q : ℤ} {a k : ℕ} (hp : 1 < p) (hpq : p < q)
    (lo : 3*k < a) (hi : a ≤ 3*k+2) (e : p^a + q = q^3 + p)
    (big : 512^k < p) : 8^k*p^k < q ∧ 8^k*q < 2*p^(k+1) := by
  have hp0 : 0 < p := by omega
  have h8 : ((8 : ℤ)^k)^3 = 512^k := by rw [pow_right_comm]; norm_num
  constructor
  · apply lt_of_pow_lt_pow_left₀ 3 (by omega)
    rw [mul_pow, h8, ← pow_mul, mul_comm k 3]
    calc
      _ < p*p^(3*k) := mul_lt_mul_of_pos_right big (by positivity)
      _ = p^(3*k+1) := (pow_succ' _ _).symm
      _ ≤ p^a := pow_le_pow_right₀ hp.le lo
      _ < q^3 := by omega
  · apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [mul_pow, h8, mul_pow, ← pow_mul, show (k+1)*3 = 3*k+2+1 by omega, pow_succ' p]
    have h₁ := pow_le_pow_right₀ hp.le hi
    have hq0 : 0 < q := by omega
    have hq2 : 2*q ≤ q^3 := by
      have hq : 2 ≤ q^2 := by nlinarith
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hq hq0.le
    have h₂ : q^3 < 2^3*p^(3*k+2) := by norm_num; omega
    calc
      _ < p*q^3 := mul_lt_mul_of_pos_right big (by positivity)
      _ < p*(2^3*p^(3*k+2)) := mul_lt_mul_of_pos_left h₂ hp0
      _ = _ := by ring

/-- A sufficiently small representative cannot be congruent to
4^k times the displacement in the size window above. -/
private theorem prime_bound {p q u : ℤ} {a k : ℕ}
    (hp : 1 < p) (hpq : p < q) (hk : 4 ≤ k)
    (lo : 3*k < a) (hi : a ≤ 3*k+2) (e : p^a + q = q^3 + p)
    (hu : u = 1 ∨ u = -1) (hd : p ∣ q-u) : p ≤ 512^k := by
  by_contra! big
  obtain ⟨hl, hh⟩ := window hp hpq lo hi e big
  have hu' : |u| = 1 := by rcases hu with rfl | rfl <;> norm_num
  have he : 2*(q-u) + 3*u*(q-u)^2 + (q-u)^3 + p = p^a := by
    rcases hu with rfl | rfl <;> linarith
  obtain ⟨z, dz, bz⟩ := lift hp.le hu' hd he (2*k) k 1 (by omega) (by omega)
  rw [pow_mul, show (2 : ℤ)^2 = 4 by norm_num, pow_one] at dz
  rw [pow_mul, show (5 : ℤ)^2 = 25 by norm_num] at bz
  have low : |z| < 4^k*(q-u) := calc
    _ ≤ 25^k*p^k := bz
    _ < 32^k*p^k := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (by norm_num : (25 : ℤ) < 32) (by norm_num) (by omega : k ≠ 0))
      (by positivity)
    _ = 4^k*(8^k*p^k) := by rw [← mul_assoc, ← mul_pow (4 : ℤ) 8]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have high : 2*(4^k*(q-u)) < p^(k+1) := by
    have h₈ : (8 : ℤ) ≤ 2^k := by
      exact le_trans (by norm_num : (8 : ℤ) ≤ 2^4) (pow_le_pow_right₀ (by norm_num) hk)
    have h₉ : (8 : ℤ)^k = 2^k*4^k := by rw [← mul_pow]; norm_num
    have hq : 0 < q := by omega
    have step : 2*(2*(4^k*(q-u))) ≤ 8^k*q := calc
      _ ≤ 2*(2*(4^k*(2*q))) := by gcongr; omega
      _ = 8*(4^k*q) := by ring
      _ ≤ 2^k*(4^k*q) := mul_le_mul_of_nonneg_right h₈ (by positivity)
      _ = 8^k*q := by rw [h₉, mul_assoc]
    omega
  have hpos : 0 < 4^k*(q-u)-z := by linarith [le_abs_self z]
  have hlt : 4^k*(q-u)-z < p^(k+1) := by linarith [neg_le_abs z]
  exact (not_le_of_gt hlt) (Int.le_of_dvd hpos dz)

/-- For the least prime divisor m of r, any nonzero residue of p
modulo m has order dividing both r and m-1, hence has order one. -/
private theorem least_factor {p q r : ℕ} (hr : 13 ≤ r) (hq : 1 ≤ q)
    (div : 2*r ∣ q-1) (e : p^(r+1)+q = q^3+p) :
    r.minFac ∣ p ∨ r.minFac ∣ p-1 := by
  let m := r.minFac
  have hm : m.Prime := Nat.minFac_prime (by omega)
  have : Fact m.Prime := ⟨hm⟩
  have hmr : m ∣ r := Nat.minFac_dvd r
  have hmq : m ∣ q-1 := dvd_trans (dvd_mul_of_dvd_right hmr 2) div
  have hq1 : (q : ZMod m) = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hmq
    rw [Nat.cast_sub hq, Nat.cast_one, sub_eq_zero] at this
    exact this
  by_cases hp : m ∣ p
  · exact Or.inl hp
  right
  have hp0 : (p : ZMod m) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hp
  have he := congrArg (fun x : ℕ => (x : ZMod m)) e
  push_cast at he
  rw [hq1, one_pow, add_comm 1, add_left_inj, pow_succ] at he
  have ho : orderOf (p : ZMod m) ∣ r :=
    orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel₀ hp0 (he.trans (one_mul _).symm))
  have h₁ : orderOf (p : ZMod m) ∣ m-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hp0)
  have h₂ : orderOf (p : ZMod m) ≤ m-1 :=
    Nat.le_of_dvd (by have := hm.two_le; omega) h₁
  have h₃ : orderOf (p : ZMod m) = 1 := by
    have pos := Nat.pos_of_dvd_of_pos ho (by omega)
    by_contra h
    have h₄ : m ≤ orderOf (p : ZMod m) := Nat.minFac_le_of_dvd (by omega) ho
    omega
  have hp1 : (p : ZMod m) = 1 := by simpa [h₃] using pow_orderOf_eq_one (p : ZMod m)
  have hp' : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  apply (ZMod.natCast_eq_zero_iff _ m).mp
  rw [Nat.cast_sub hp', Nat.cast_one, hp1, sub_self]

/-- The two possible roots of q³-q modulo p for distinct primes. -/
private theorem roots {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (e : p^(r+1)+q = q^3+p) :
    p ∣ q-1 ∨ p ∣ q+1 := by
  have hq1 := hq.one_le
  have he : (p : ℤ)^(r+1)+q = (q : ℤ)^3+p := by exact_mod_cast e
  have hdiv : (p : ℤ) ∣ q * (((q : ℤ)-1)*(q+1)) := by
    refine ⟨(p : ℤ)^r-1, ?_⟩
    rw [pow_succ] at he
    linarith
  have hpq' : ¬ (p : ℤ) ∣ q := by
    rw [Int.ofNat_dvd]
    exact fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hp' := Nat.prime_iff_prime_int.mp hp
  have h := hp'.dvd_or_dvd ((hp'.dvd_or_dvd hdiv).resolve_left hpq')
  rw [← Int.ofNat_dvd, ← Int.ofNat_dvd, Nat.cast_sub hq1, Nat.cast_add, Nat.cast_one]
  exact h

/-- Positive root modulo p. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → 73 ≤ p → p%24 = 1 → p < q →
    13 ≤ r → Odd r → Nat.Coprime 3 (r+1) → 2*r ∣ q-1 →
    p ∣ q-1 → p ≤ 512^((r+1)/3) → (r.minFac ∣ p ∨ r.minFac ∣ p-1) →
    p^(r+1)+q = q^3+p → False

/-- Negative root modulo p. -/
def H2 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → 73 ≤ p → p%24 = 1 → p < q →
    13 ≤ r → Odd r → Nat.Coprime 3 (r+1) → 2*r ∣ q-1 →
    p ∣ q+1 → p ≤ 512^((r+1)/3) → r.minFac ∣ p-1 →
    p^(r+1)+q = q^3+p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R2_H2_R1.H1 := by
  intro h₁ h₂ p q r hp hq hp73 h24 hpq hr odd cop _ _ div e
  have fac := least_factor hr hq.one_le div e
  have he : (p : ℤ)^(r+1)+q = (q : ℤ)^3+p := by exact_mod_cast e
  have rem : ¬ 3 ∣ r+1 := by
    intro h
    have : 3 ∣ 1 := by rw [← cop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl h
    omega
  have lo : 3*((r+1)/3) < r+1 := by omega
  have hbound (u : ℤ) := prime_bound (u := u) (by omega : (1 : ℤ) < p)
    (by omega : (p : ℤ) < q) (by omega : 4 ≤ (r+1)/3) lo (by omega) he
  rcases roots hp hq hpq e with pos | neg
  · have hd : (p : ℤ) ∣ (q : ℤ)-1 := by
      have := Int.ofNat_dvd.mpr pos
      rwa [Nat.cast_sub hq.one_le, Nat.cast_one] at this
    have bound := hbound 1 (Or.inl rfl) hd
    exact h₁ p q r hp hq hp73 h24 hpq hr odd cop div pos (by exact_mod_cast bound) fac e
  · have hd : (p : ℤ) ∣ (q : ℤ)-(-1) := by
      rw [sub_neg_eq_add]
      exact_mod_cast neg
    have bound := hbound (-1) (Or.inr rfl) hd
    have hf : ¬ r.minFac ∣ p := by
      intro h
      have m := Nat.minFac_prime (show r ≠ 1 by omega)
      have hd₁ : r.minFac ∣ q-1 :=
        dvd_trans (dvd_mul_of_dvd_right (Nat.minFac_dvd r) 2) div
      have eq := (Nat.prime_dvd_prime_iff_eq m hp).mp h
      rw [eq] at hd₁
      have hd₂ := Nat.dvd_sub neg hd₁
      rw [show q+1-(q-1) = 2 by omega] at hd₂
      exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hd₂)
    exact h₂ p q r hp hq hp73 h24 hpq hr odd cop div neg (by exact_mod_cast bound)
      (fac.resolve_left hf) e

end OMA.R_oeis_a308394_R2_H2_R1_H1_R1
