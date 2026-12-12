import OMAStatements.S_oeis_a306345
-- Earlier proof by @anmolspace (#6584).
-- https://github.com/lefttosolve2/open-math-agents/blob/db58017638aed85dbb8fb400aa88fb85b8a3220d/proofs/oeis-a306345.lean
-- Charlie Neder's parity argument, using the product of exponent increments.

open Finset Nat OMA.S_oeis_a306345

theorem OMA.solution : type_of% @OMA.S_oeis_a306345.main := by
  intro n hn
  have sub : n.primeFactors ⊆ n.divisors.erase 1 := fun p hp =>
    mem_erase.mpr ⟨(prime_of_mem_primeFactors hp).ne_one,
      mem_divisors.mpr ⟨dvd_of_mem_primeFactors hp,hn.ne'⟩⟩
  have eq : a n = 0 ↔ n.divisors.card = 2*n.primeFactors.card + 1 := by
    have := card_le_card sub
    have := card_erase_add_one (one_mem_divisors.mpr hn.ne')
    rw [a,card_sdiff_of_subset sub,Nat.dist]
    omega
  rw [eq]
  constructor
  · intro h
    by_cases h1 : n = 1
    · exact .inl h1
    have fac := (card_divisors hn.ne').symm.trans h
    have lo : 3 ^ n.primeFactors.card ≤ 2*n.primeFactors.card+1 := by
      rw [← prod_const]
      refine le_trans (prod_le_prod' ?_) fac.le
      intro p hp
      have := (prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
        (dvd_of_mem_primeFactors hp)
      have hd := dvd_prod_of_mem (fun q => n.factorization q + 1) hp
      rw [fac] at hd
      by_contra! h
      rw [show n.factorization p+1=2 by omega] at hd
      omega
    have grow (k : ℕ) (hk : 2 ≤ k) : 2*k+1 < 3^k := by
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k _ ih => rw [pow_succ]; omega
    have hpow : IsPrimePow n := by
      apply isPrimePow_iff_card_primeFactors_eq_one.mpr
      have := (divisors_card_eq_one_iff n).not.mpr h1
      by_contra ne
      exact (grow _ (show 2 ≤ n.primeFactors.card by omega)).not_ge lo
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    simp [primeFactors_prime_pow hk.ne' hp, hp.factorization_pow] at fac
    exact .inr ⟨p,hp,by rw [show k=2 by omega]⟩
  · rintro (rfl|⟨p,hp,rfl⟩)
    · simp
    simp [card_divisors hn.ne', primeFactors_prime_pow (by decide : 2 ≠ 0) hp, hp.factorization_pow]
