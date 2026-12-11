import OMAStatements.S_mo_471586

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/fed25fef9d3f908a27d7e318c88682d610854df7/proofs/mo-471586.lean

open Finset

-- As in the previous proof, raise selected bases from exponent one to two.
-- Eight bases already cover an interval wide enough for successive translates
-- by the next increment to overlap.
private theorem increments (m : ℕ) (hm : 8 ≤ m) (d : ℕ)
    (lo : 68 ≤ d) (hi : d ≤ 68 + (m+1)*(m+2)) (even : d % 2 = 0) :
    ∃ K ⊆ range m, d = ∑ k ∈ K, (k+1)*(k+2) := by
  induction m, hm using Nat.le_induction generalizing d with
  | base =>
    have base : ∀ t ∈ Icc 68 158, t % 2 = 0 →
        ∃ K ∈ (range 8).powerset, t = ∑ k ∈ K, (k+1)*(k+2) := by decide +kernel
    obtain ⟨K,hK,e⟩ := base d (mem_Icc.mpr ⟨lo, hi⟩) even
    exact ⟨K, mem_powerset.mp hK, e⟩
  | succ m hm ih =>
    have sub : range m ⊆ range (m+1) := range_mono (by omega)
    by_cases h : d ≤ 68 + (m+1)*(m+2)
    · obtain ⟨K,hK,e⟩ := ih d lo h even
      exact ⟨K, hK.trans sub, e⟩
    change d ≤ 68 + (m+2)*(m+3) at hi
    have hinc : (m+2)*(m+3) ≤ 2*((m+1)*(m+2)) := by nlinarith
    have he : ((m+1)*(m+2)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self (m+1))
    obtain ⟨K,hK,e⟩ := ih (d-(m+1)*(m+2)) (by omega) (by omega) (by omega)
    have hn : m ∉ K := fun h => (Nat.lt_irrefl m) (mem_range.mp (hK h))
    exact ⟨insert m K, insert_subset (mem_range.mpr (by omega)) (hK.trans sub),
      by rw [sum_insert hn, ← e]; omega⟩

-- Increasing the prefix length by four preserves parity, so choose the
-- longest such prefix leaving at least 68 for the increments.
theorem OMA.solution : type_of% @OMA.S_mo_471586.main := by
  refine ⟨133, fun a ha => ?_⟩
  let S (m : ℕ) := ∑ k ∈ range m, (k+2)
  let M (n : ℕ) := 8 + 2*(a%2) + 4*n
  have step (n : ℕ) : S (M (n+1)) = S (M n) + 4*M n + 14 := by
    rw [show M (n+1) = M n + 4 by dsimp [M]; omega]
    unfold S
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    ring
  have start : S (M 0) ≤ 65 ∧ S (M 0) % 2 = a % 2 := by
    dsimp only [M]
    rcases (by omega : a%2=0 ∨ a%2=1) with e | e <;> rw [e] <;> decide
  have parity (n : ℕ) : S (M n) % 2 = a % 2 := by
    induction n with
    | zero => exact start.2
    | succ n ih => rw [step]; omega
  have ex : ∃ n, a < S (M (n+1)) + 68 :=
    ⟨a, by rw [step]; dsimp only [M]; omega⟩
  let n := Nat.find ex
  have small : S (M n) + 68 ≤ a := by
    by_cases hn : n = 0
    · rw [hn]; omega
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      Nat.find_min ex (show n-1 < n by omega)
  have big := Nat.find_spec ex
  change a < S (M (n+1)) + 68 at big
  rw [step] at big
  have hm : 8 ≤ M n := by dsimp [M]; omega
  have hw : 4*M n + 14 ≤ (M n+1)*(M n+2) := by nlinarith
  obtain ⟨K,hK,e⟩ := increments (M n) hm (a-S (M n)) (by omega) (by omega)
    (by have := parity n; omega)
  refine ⟨M n - 1, fun k => if k ∈ K then 2 else 1, fun k _ => by dsimp only; split <;> decide, ?_⟩
  have lift (k : ℕ) : (k+2) ^ (if k ∈ K then 2 else 1) =
      k+2 + if k ∈ K then (k+1)*(k+2) else 0 := by split <;> ring
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ M n), lift]
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hK, ← e]
  exact (Nat.add_sub_of_le (by omega : S (M n) ≤ a)).symm
