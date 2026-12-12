import OMAStatements.S_arxiv_2501_03754
import Mathlib

/-!
# Prime-power obstructions for shifted partition numbers

Mircea Merca, Ken Ono and Wei-Lun Tsai, *Do perfect powers repel partition
numbers?*, Conjecture 1, p. 3, https://arxiv.org/pdf/2501.03754.
Lean statement by @jarrettbranch.

Write P(n) for the partition number. A prime q dividing the original exponent
suffices, and each possible integer shift c can be studied separately.
For X = P(n) + c > 0, the search for an obstruction only needs prime divisors
p of X and residues modulo p^(νₚ(X)+1). At this prime all lower powers of p
have the zero residue as a solution. A prime divisor with 0 < νₚ(X) < q
already supplies this obstruction. Thus the two remaining hypotheses,
for squares and odd prime exponents, only concern q-full values, in which
every prime divisor occurs with exponent at least q.
-/

namespace OMA.R_arxiv_2501_03754_R1

open Filter Finset

/-- Distinguish the hooks (n-i, 1, ..., 1) by their number of parts. -/
private lemma hook_bound (n : ℕ) : n ≤ Fintype.card (Nat.Partition n) := by
  let hook (i : Fin n) : Nat.Partition n :=
    ⟨(n - i.val) ::ₘ Multiset.replicate i.val 1, by
      intro j hj
      rcases Multiset.mem_cons.mp hj with rfl | hj
      · omega
      · have : j = 1 := (Multiset.mem_replicate.mp hj).2
        omega,
      by simp [Multiset.sum_replicate]⟩
  have inj : Function.Injective hook := by
    intro i j h
    have := congrArg (fun t : Nat.Partition n => t.parts.card) h
    simpa [hook, Fin.ext_iff] using this
  simpa using Fintype.card_le_of_injective hook inj

/-- Exponents divisible by q give an explicit global q-th root. -/
private lemma root_of_exponents {X q : ℕ} (hX : 0 < X)
    (h : ∀ p ∈ X.primeFactors, q ∣ X.factorization p) : ∃ m : ℕ, m ^ q = X := by
  refine ⟨∏ p ∈ X.primeFactors, p ^ (X.factorization p / q), ?_⟩
  rw [← Finset.prod_pow]
  calc
    _ = ∏ p ∈ X.primeFactors, p ^ X.factorization p := by
      apply prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (h p hp)]
    _ = X := Nat.prod_factorization_pow_eq_self hX.ne'

/-- The first power of p beyond its valuation distinguishes X from all q-th
powers whenever q does not divide the valuation. -/
private lemma obstruct {X q p : ℕ} (hX : 0 < X) (hp : p.Prime)
    (h : ¬ q ∣ X.factorization p) (r : ℕ) :
    ¬ Nat.ModEq (p ^ (X.factorization p + 1)) (r ^ q) X := by
  intro he
  let e := X.factorization p
  have low : p ^ e ∣ r ^ q :=
    (he.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr
      ((hp.pow_dvd_iff_le_factorization hX.ne').mpr le_rfl)
  have high : ¬ p ^ (e + 1) ∣ r ^ q := by
    rw [he.dvd_iff (dvd_refl _), hp.pow_dvd_iff_le_factorization hX.ne']
    exact Nat.not_succ_le_self _
  have nz : r ^ q ≠ 0 := fun h0 => high (h0.symm ▸ dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization nz] at low high
  have ev : X.factorization p = (r ^ q).factorization p := by
    change e = _
    omega
  apply h
  rw [ev, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- A non-power has a bounded, finite certificate. Conversely, testing all
residues at one such prime suffices to rule out a global root. -/
private lemma local_criterion {X q : ℕ} (hX : 0 < X) :
    (¬ ∃ m : ℕ, m ^ q = X) ↔
      ∃ p ∈ X.primeFactors,
        ∀ r < p ^ (X.factorization p + 1), ¬ Nat.ModEq (p ^ (X.factorization p + 1)) (r ^ q) X := by
  constructor
  · intro hn
    obtain ⟨p, hp, he⟩ : ∃ p ∈ X.primeFactors, ¬ q ∣ X.factorization p := by
      by_contra! h
      exact hn (root_of_exponents hX h)
    exact ⟨p, hp, fun r _ => obstruct hX (Nat.prime_of_mem_primeFactors hp) he r⟩
  · rintro ⟨p, hp, ho⟩ ⟨m, hm⟩
    let M := p ^ (X.factorization p + 1)
    have hM : 0 < M := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    apply ho (m % M) (Nat.mod_lt _ hM)
    exact ((Nat.mod_modEq m M).pow q).trans (hm ▸ Nat.ModEq.refl _)

/-- The certificate modulus never exceeds X² and smaller powers of the same
prime cannot work, since the zero residue is then a root. -/
private lemma precision {X q p : ℕ} (hX : 0 < X) (hq : 0 < q)
    (hp : p ∈ X.primeFactors) :
    p ^ (X.factorization p + 1) ≤ X ^ 2 ∧
      ∀ j ≤ X.factorization p, Nat.ModEq (p ^ j) (0 ^ q) X := by
  have prime := Nat.prime_of_mem_primeFactors hp
  constructor
  · rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.le_of_dvd hX
      ((prime.pow_dvd_iff_le_factorization hX.ne').mpr le_rfl))
      (Nat.le_of_dvd hX (Nat.dvd_of_mem_primeFactors hp))
  · intro j hj
    rw [zero_pow hq.ne']
    exact (Nat.modEq_zero_iff_dvd.mpr
      ((prime.pow_dvd_iff_le_factorization hX.ne').mpr hj)).symm

/-- For each fixed shift it suffices to find obstructions on squarefull values. -/
def H1 : Prop :=
  ∀ c : ℤ, ∀ᶠ n : ℕ in atTop,
    let X := ((Fintype.card (Nat.Partition n) : ℤ) + c).toNat
    1 < X → (∀ p ∈ X.primeFactors, p ^ 2 ∣ X) → ∃ p ∈ X.primeFactors,
      ∀ r < p ^ (X.factorization p + 1), ¬ Nat.ModEq (p ^ (X.factorization p + 1)) (r ^ 2) X

/-- The corresponding question for a single fixed odd prime exponent. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → ∀ c : ℤ, ∀ᶠ n : ℕ in atTop,
    let X := ((Fintype.card (Nat.Partition n) : ℤ) + c).toNat
    1 < X → (∀ p ∈ X.primeFactors, p ^ q ∣ X) → ∃ p ∈ X.primeFactors,
      ∀ r < p ^ (X.factorization p + 1), ¬ Nat.ModEq (p ^ (X.factorization p + 1)) (r ^ q) X

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_03754.main := by
  intro h₁ h₂ k hk d
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk.ne'
  -- There are only 2d+1 signed shifts. Choose a common threshold for them.
  have avoid : ∀ᶠ n : ℕ in atTop, ∀ c ∈ Set.Icc (-(d : ℤ)) d,
      ¬ ∃ m : ℕ, m ^ q = ((Fintype.card (Nat.Partition n) : ℤ) + c).toNat := by
    refine (eventually_all_finite (Set.finite_Icc _ _)).mpr ?_
    intro c hc
    have certificates : ∀ᶠ n : ℕ in atTop,
        let X := ((Fintype.card (Nat.Partition n) : ℤ) + c).toNat
        1 < X → (∀ p ∈ X.primeFactors, p ^ q ∣ X) → ∃ p ∈ X.primeFactors,
          ∀ r < p ^ (X.factorization p + 1), ¬ Nat.ModEq (p ^ (X.factorization p + 1)) (r ^ q) X := by
      rcases hq.eq_two_or_odd with h | h
      · subst q; exact h₁ c
      · exact h₂ q hq (Nat.odd_iff.mpr h) c
    filter_upwards [certificates, eventually_gt_atTop (d + 1)] with n hn hnd
    let X := ((Fintype.card (Nat.Partition n) : ℤ) + c).toNat
    have large : 1 < X := by
      have := hook_bound n
      have := hc.1
      unfold X
      omega
    have positive : 0 < X := by omega
    apply (local_criterion positive).mpr
    by_cases full : ∀ p ∈ X.primeFactors, p ^ q ∣ X
    · exact hn large full
    push Not at full
    obtain ⟨p, hp, small⟩ := full
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := (prime.dvd_iff_one_le_factorization positive.ne').mp
      (Nat.dvd_of_mem_primeFactors hp)
    rw [prime.pow_dvd_iff_le_factorization positive.ne'] at small
    have miss : ¬ q ∣ X.factorization p := fun h => small (Nat.le_of_dvd pos h)
    exact ⟨p, hp, fun r _ => obstruct positive prime miss r⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp avoid
  refine (Set.finite_Iio N).subset ?_
  rintro n ⟨m, hm⟩
  change n < N
  apply lt_of_not_ge
  intro hn
  let c := (m : ℤ) ^ k - (Fintype.card (Nat.Partition n) : ℤ)
  have hc : c ∈ Set.Icc (-(d : ℤ)) d := by
    rw [Set.mem_Icc]
    unfold c
    rw [abs_le] at hm
    omega
  apply hN n hn c hc
  refine ⟨m ^ (k / q), ?_⟩
  rw [← pow_mul, Nat.div_mul_cancel hqk]
  rw [show (Fintype.card (Nat.Partition n) : ℤ) + c = (m : ℤ) ^ k by unfold c; ring,
    ← Nat.cast_pow, Int.toNat_natCast]

end OMA.R_arxiv_2501_03754_R1
