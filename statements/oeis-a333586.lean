import Mathlib

/-!
# A333586: Skewes numbers for prime tuples with first gap two

Source: https://oeis.org/A333586
Reference: László Tóth, *On the Asymptotic Density of Prime k-tuples and a
Conjecture of Hardy and Littlewood*, https://arxiv.org/abs/1910.02636
Credit: @Ixionnyu

The claim is that the OEIS sequence is defined for every index n ≥ 2.
The entry selects admissible patterns of minimum span and first gap 2,
using its lexicographic tie-break. Admissibility excludes exceptional small tuples such as
(3, 5, 7), consistent with the entry's minimum span 6 for n = 3.

For A333586 we count consecutive prime tuples. The cutoff bounds the
starting prime inclusively, and we take the first strict excess over the
Hardy–Littlewood prediction. We use these conventions
and integrate from 2 to the starting prime, as in the entry's n = 6
example and Tóth's algorithm. Tóth's general tuple counts need not require
consecutiveness.
-/

namespace OMA.S_oeis_a333586

/-- The number of residue classes occupied by the offsets modulo q. -/
def residueCount (H : Finset ℕ) (q : ℕ) : ℕ :=
  (H.image fun d => d % q).card

/-- Admissible offset patterns of the required size and first gap.
Admissibility modulo 2 and the presence of zero force all offsets to be even. -/
def IsPattern (n : ℕ) (H : Finset ℕ) : Prop :=
  H.card = n ∧ 0 ∈ H ∧ 2 ∈ H ∧
    ∀ q : ℕ, q.Prime → residueCount H q < q

/-- The maximum offset is the span because the first offset is zero. -/
def span (H : Finset ℕ) : ℕ := H.sup id

/-- Among patterns of minimum span, compare the sorted offsets lexicographically.
Their first differing offsets order the gap lists in the same way. -/
def IsSelectedPattern (n : ℕ) (H : Finset ℕ) : Prop :=
  IsPattern n H ∧
    ∀ K : Finset ℕ, IsPattern n K →
      span H < span K ∨
        (span H = span K ∧ (H = K ∨ List.Lex (· < ·) H.sort K.sort))

/-- The primes between p and p + span H, including the endpoints, are exactly
the translates of the offsets in H. -/
def StartsPattern (H : Finset ℕ) (p : ℕ) : Prop :=
  ∀ d ∈ Finset.range (span H + 1), (p + d).Prime ↔ d ∈ H

/-- Count starting primes up to and including the cutoff. -/
noncomputable def occurrenceCount (H : Finset ℕ) (cutoff : ℕ) : ℕ := by
  classical
  exact ((Finset.range (cutoff + 1)).filter (StartsPattern H)).card

/-- The Euler product over all primes, including the factor at 2. -/
noncomputable def singularSeries (H : Finset ℕ) : ℝ :=
  ∏' q : {q : ℕ // q.Prime},
    (1 - (residueCount H q.val : ℝ) / q.val) / (1 - 1 / (q.val : ℝ)) ^ H.card

noncomputable def prediction (H : Finset ℕ) (cutoff : ℕ) : ℝ :=
  singularSeries H * ∫ t : ℝ in (2 : ℝ)..(cutoff : ℝ), 1 / (Real.log t) ^ H.card

/-- Every admissible pattern selected by the OEIS rule has a first occurrence
at which the count strictly exceeds the Hardy–Littlewood prediction. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ H : Finset ℕ, IsSelectedPattern n H ∧
      ∃ p : ℕ, IsLeast
        {q : ℕ | StartsPattern H q ∧ prediction H q < (occurrenceCount H q : ℝ)} p := by
  sorry

end OMA.S_oeis_a333586