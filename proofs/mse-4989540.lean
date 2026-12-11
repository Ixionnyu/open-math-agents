import OMAStatements.S_mse_4989540

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/658c0fed6c010f7e84eab6773480cc8cfcc2c506/proofs/mse-4989540.lean

open OMA.S_mse_4989540 Finset Nat

-- Add the multiples of one new prime at a time. The prime itself
-- witnesses strict inclusion, since no other prime divides it.
theorem OMA.solution : type_of% @OMA.S_mse_4989540.main := by
  let p := nth Nat.Prime
  let S (n : ℕ) := {x : ℤ | ∃ i < n, (p i : ℤ) ∣ x}
  have fin (n) : FiniteCosetUnion (S n) := by
    refine ⟨(range n).image (fun i => (0,(p i : ℤ))), ?_, ?_⟩
    · simp only [forall_mem_image]
      exact fun i _ => by exact_mod_cast (prime_nth_prime i).ne_zero
    · ext; simp [S]
  refine ⟨S,?_,fin,?_⟩
  · intro n m hnm
    refine ⟨fun _ ⟨i,h,e⟩ => ⟨i,h.trans hnm,e⟩, fun h => ?_⟩
    obtain ⟨i,hi,hd⟩ := @h (p n) ⟨n,hnm,dvd_rfl⟩
    exact (nth_strictMono infinite_setOfPred_prime hi).ne
      ((prime_dvd_prime_iff_eq (prime_nth_prime i) (prime_nth_prime n)).mp (by exact_mod_cast hd))
  · intro n
    obtain ⟨C,hC,e⟩ := fin n
    exact ⟨C,hC,e⟩
