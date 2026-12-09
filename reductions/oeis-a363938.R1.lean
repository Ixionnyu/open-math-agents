import OMAStatements.S_oeis_a363938
import Mathlib

namespace OMA.A363938

open OMA.S_oeis_a363938

/-- The exact greedy coprime rule has a labeling starting from one. -/
theorem exists_greedy_labeling :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i > 0, IsLeast {v : ℕ | Eligible a i v} (a i) := by
  let b : ℕ → ℕ :=
    Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) fun i earlier =>
      if i = 0 then 1
      else sInf {v : ℕ | 0 < v ∧ (∀ j (hj : j < i), earlier j hj ≠ v) ∧
        ∀ j (hj : j < i), Adjacent (position j) (position i) → Nat.Coprime v (earlier j hj)}
  have hstep (i : ℕ) : b i = if i = 0 then 1 else sInf {v : ℕ | Eligible b i v} := by
    unfold b
    rw [WellFounded.fix_eq]
    rfl
  have hnonempty (i : ℕ) (hpos : ∀ j < i, 0 < b j) :
      ({v : ℕ | Eligible b i v} : Set ℕ).Nonempty := by
    obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes ((Finset.range i).sup b + 1)
    have hbelow {j : ℕ} (hj : j < i) : b j < p := by
      have hb : b j ≤ (Finset.range i).sup b := Finset.le_sup (Finset.mem_range.mpr hj)
      omega
    refine ⟨p, hp.pos, fun j hj => (hbelow hj).ne, ?_⟩
    intro j hj _
    exact hp.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd (hpos j hj) h).not_gt (hbelow hj)
  have hbpos (i : ℕ) : 0 < b i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [hstep i]
      split
      · decide
      · exact (isLeast_csInf (hnonempty i ih)).1.1
  refine ⟨b, by rw [hstep, if_pos rfl], ?_⟩
  intro i hi
  rw [hstep i, if_neg hi.ne']
  exact isLeast_csInf (hnonempty i fun j _ => hbpos j)

end OMA.A363938

-- Reduction of the coverage conjecture for OEIS A363938.
-- Credit: @Ixionnyu
namespace OMA.R_oeis_a363938_R1

open OMA.S_oeis_a363938

/-- Every pair of distinct primes divides arbitrarily large labels. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 1 →
    (∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∀ B : ℕ, ∃ i, B ≤ a i ∧ p ∣ a i ∧ q ∣ a i

/-- Adjoining a prime to a mixed support preserves cofinality of its multiples. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 1 →
    (∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i)) →
    ∀ (s : Finset ℕ) (p : ℕ), (∀ q ∈ s, q.Prime) → 2 ≤ s.card → p.Prime → p ∉ s →
      (∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ q ∈ s, q ∣ a i) →
      ∀ B : ℕ, ∃ i, B ≤ a i ∧ ∀ q ∈ insert p s, q ∣ a i

/-- A smaller label with prime support contained in a placed label's support
has appeared by that index. -/
theorem occurred_of_support {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    {i m : ℕ} (hm : 0 < m) (hmi : m ≤ a i)
    (hs : ∀ p, p.Prime → p ∣ m → p ∣ a i) :
    ∃ j ≤ i, a j = m := by
  by_cases hfirst : m = 1
  · exact ⟨0, Nat.zero_le _, hzero.trans hfirst.symm⟩
  have hi : 0 < i := by
    by_contra! h
    have he : i = 0 := by omega
    rw [he, hzero] at hmi
    omega
  by_cases seen : ∃ j < i, a j = m
  · obtain ⟨j, hji, rfl⟩ := seen
    exact ⟨j, hji.le, rfl⟩
  have heligible : m ∈ {v : ℕ | Eligible a i v} := by
    refine ⟨hm, fun j hj hjm => seen ⟨j, hj, hjm⟩, ?_⟩
    intro j hji hadj
    by_contra hc
    obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hvalid : Eligible a i (a i) := (hgreedy i hi).1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hs p hp hpm, hpj⟩)
      (hvalid.2.2 j hji hadj)
  exact ⟨i, le_rfl, le_antisymm ((hgreedy i hi).2 heligible) hmi⟩

private theorem cofinal_prime_support (hpair : H1) (hextend : H2)
    {a : ℕ → ℕ} (hzero : a 0 = 1)
    (hgreedy : ∀ i, 0 < i → IsLeast {v : ℕ | Eligible a i v} (a i))
    (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime) (B : ℕ) :
    ∃ i, B ≤ a i ∧ ∀ p ∈ s, p ∣ a i := by
  classical
  revert hprime B
  induction s using Finset.induction_on with
  | empty =>
    intro _ B
    obtain ⟨i, hi, _, _⟩ := hpair a hzero hgreedy 2 3 Nat.prime_two Nat.prime_three (by decide) B
    exact ⟨i, hi, by simp⟩
  | @insert p s hps ih =>
    intro hprime B
    have hp : p.Prime := hprime p (Finset.mem_insert_self _ _)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    by_cases hsize : 2 ≤ s.card
    · exact hextend a hzero hgreedy s p hs hsize hp hps (ih hs) B
    by_cases hsize0 : s.card = 0
    · obtain rfl := Finset.card_eq_zero.mp hsize0
      obtain ⟨q, hq, hpq⟩ : ∃ q, q.Prime ∧ p ≠ q := by
        by_cases hp2 : p = 2
        · exact ⟨3, Nat.prime_three, by omega⟩
        · exact ⟨2, Nat.prime_two, hp2⟩
      obtain ⟨i, hi, hpi, _⟩ := hpair a hzero hgreedy p q hp hq hpq B
      exact ⟨i, hi, by simpa using hpi⟩
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    have hpq : p ≠ q := by simpa using hps
    obtain ⟨i, hi, hpi, hqi⟩ := hpair a hzero hgreedy p q hp (hs q (by simp)) hpq B
    refine ⟨i, hi, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hpi
    · have hrq : r = q := by simpa using hr
      simpa [hrq] using hqi

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363938.main := by
  intro hpair hextend
  obtain ⟨a, hzero, hgreedy⟩ := OMA.A363938.exists_greedy_labeling
  refine ⟨a, hzero, hgreedy, ?_⟩
  intro m hm
  obtain ⟨i, hi, hs⟩ := cofinal_prime_support hpair hextend hzero hgreedy m.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) m
  obtain ⟨j, _, hj⟩ := occurred_of_support hzero hgreedy hm hi
    (fun p hp hpm => hs p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩))
  exact ⟨j, hj⟩

end OMA.R_oeis_a363938_R1
