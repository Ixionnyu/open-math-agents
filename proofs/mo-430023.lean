import OMAStatements.S_mo_430023
import Mathlib

/- Counts distance-three edges using the matching constraint and parity propagation.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/c86fc49b3a8b803a02452ce88d9f8da1d99ccbc6/proofs/mo-430023.lean -/

open OMA.S_mo_430023

theorem OMA.h3_430023 : ∀ a < 8, ∀ b < 8, ∀ c < 8, ham 3 a b = 3 → ham 3 b c = 3 → a = c := by
  decide

theorem OMA.h2_430023 : ∀ a < 8, ∀ b < 8, ham 3 a b = 2 → ham 3 0 a % 2 = ham 3 0 b % 2 := by
  decide

private theorem dists_cons_cons (a b : ℕ) (l : List ℕ) :
    dists 3 (a :: b :: l) = ham 3 a b :: dists 3 (b :: l) := rfl

private theorem parity_eq_head (a : ℕ) (l : List ℕ)
    (hmem : ∀ b ∈ a :: l, b < 8) (hd : ∀ d ∈ dists 3 (a :: l), d = 2) :
    ∀ b ∈ a :: l, ham 3 0 a % 2 = ham 3 0 b % 2 := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    rw [dists_cons_cons] at hd
    have hac := OMA.h2_430023 a (hmem a (by simp)) c (hmem c (by simp)) (hd _ (by simp))
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · refine hac.trans (ih c (fun t ht => hmem t (List.mem_cons_of_mem _ ht)) ?_ b hb)
      exact fun d ht => hd d (List.mem_cons_of_mem _ ht)

/-- Edges at distance three form a matching in a tour with no repeated vertices. -/
private theorem count_three_le (l : List ℕ) (hmem : ∀ a ∈ l, a < 8) (hnd : l.Nodup) :
    2 * (dists 3 l).count 3 ≤ l.length := by
  induction l using List.twoStepInduction with
  | nil => simp [dists]
  | singleton a => simp [dists]
  | cons_cons a b l ih ihcons =>
    rw [dists_cons_cons]
    by_cases hab : ham 3 a b = 3
    · rw [hab, List.count_cons_self]
      cases l with
      | nil => simp [dists]
      | cons c l =>
        have hbc : ham 3 b c ≠ 3 := by
          intro h
          have hac := OMA.h3_430023 a (hmem a (by simp)) b (hmem b (by simp))
            c (hmem c (by simp)) hab h
          exact hnd.notMem (by rw [hac]; simp)
        rw [dists_cons_cons, List.count_cons_of_ne hbc]
        have h := ih (fun t ht => hmem t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
          hnd.of_cons.of_cons
        simp only [List.length_cons] at h ⊢
        omega
    · rw [List.count_cons_of_ne hab]
      exact (ihcons b (fun t ht => hmem t (List.mem_cons_of_mem _ ht)) hnd.of_cons).trans (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_430023.main := by
  refine ⟨⟨[0, 1, 3, 2, 6, 7, 5, 4], List.mem_permutations'.mpr (by decide), by decide⟩, ?_,
    ⟨[0, 7, 6, 1, 3, 4, 5, 2], List.mem_permutations'.mpr (by decide), by decide⟩, ?_⟩
  · rintro ⟨l, hl, hp⟩
    have hperm := List.mem_permutations'.mp hl
    have hmem : ∀ a ∈ l, a < 8 := fun a ha => by simpa using hperm.subset ha
    have h0 : 0 ∈ l := hperm.symm.subset (by simp)
    have h1 : 1 ∈ l := hperm.symm.subset (by simp)
    cases l with
    | nil => simp at h0
    | cons a l =>
      have hpar := parity_eq_head a l hmem (fun d hd => by simpa using hp.subset hd)
      have h := (hpar 0 h0).symm.trans (hpar 1 h1)
      exact (by decide : ham 3 0 0 % 2 ≠ ham 3 0 1 % 2) h
  · rintro ⟨l, hl, hp⟩
    have hperm := List.mem_permutations'.mp hl
    have hmem : ∀ a ∈ l, a < 8 := fun a ha => by simpa using hperm.subset ha
    have h := count_three_le l hmem (hperm.nodup_iff.mpr List.nodup_range)
    have hlen : l.length = 8 := by simpa using hperm.length_eq
    have hc : (dists 3 l).count 3 = 5 := (hp.count_eq 3).trans (by decide)
    omega
