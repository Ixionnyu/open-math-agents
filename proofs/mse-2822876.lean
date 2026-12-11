import OMAStatements.S_mse_2822876

/- The prime-avoidance argument is due to Will Sawin and tj_, formalized by
lucasfreund2-cmd and shortened by sbassibot and rodolfoquint.
Adapted from https://github.com/lefttosolve2/open-math-agents/blob/2e1898c3da1645925db427e9eb22b850baf800a7/proofs/mse-2822876.lean
Apply prime avoidance directly to the desired containment. The degree
conditions follow from the descriptions of constants and units. -/
open UniqueFactorizationMonoid MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mse_2822876.main := by
  classical
  intro n I pair
  by_cases zero : I = ⊥
  · subst I
    obtain ⟨d, hd, _, _⟩ := pair 0 (by simp) 0 (by simp)
    exact ⟨d, hd, by simp⟩
  obtain ⟨a, ha, ha0⟩ := I.ne_bot_iff.mp zero
  let : StrongNormalizationMonoid (MvPolynomial (Fin n) ℂ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let S := (normalizedFactors a).toFinset
  have prime (p) (hp : p ∈ S) := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  suffices ∃ p ∈ S, I ≤ Ideal.span {p} by
    obtain ⟨p, hp, hI⟩ := this
    refine ⟨p, Nat.pos_of_ne_zero fun h => ?_, fun _ hb => Ideal.mem_span_singleton.mp (hI hb)⟩
    have hprime := prime p hp
    rw [totalDegree_eq_zero_iff_eq_C.mp h] at hprime
    simpa [isUnit_iff_ne_zero] using And.intro hprime.ne_zero hprime.not_isUnit
  rw [← Ideal.subset_union_prime 0 0
    (fun p hp _ _ => Ideal.isPrime_span_singleton_of_prime (prime p hp))]
  intro b hb
  obtain ⟨d, hd, hda, hdb⟩ := pair a ha b hb
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨p, hp⟩ := exists_mem_normalizedFactors hd0
    (fun h => hd.ne' (isUnit_iff_totalDegree_of_isReduced.mp h).2)
  have inc := (dvd_iff_normalizedFactors_le_normalizedFactors hd0 ha0).1 hda
  simp only [Set.mem_iUnion, Finset.mem_coe]
  exact ⟨p, Multiset.mem_toFinset.mpr (Multiset.mem_of_le inc hp),
    Ideal.mem_span_singleton.mpr ((dvd_of_mem_normalizedFactors hp).trans hdb)⟩
