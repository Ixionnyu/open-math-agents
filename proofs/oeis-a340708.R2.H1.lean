import OMAReductions.R_oeis_a340708_R2

/-!
The two networks, terminal paths and voltages are the original certificates
by Air-crypto (PR #175551). Check coverage of each edge by the four listed
paths directly as a finite proposition.
-/

namespace OMA.A340708Witness

open OMA.S_oeis_a340708

private structure TerminalPath {n : ℕ} (edges : Resistors n) (s t : Vertex n) where
  length : ℕ
  vertices : Fin (length + 1) → Vertex n
  path : Fin length → Fin n
  start : vertices 0 = s
  finish : vertices (Fin.last length) = t
  injective : Function.Injective vertices
  joins : ∀ j, edges (path j) = (vertices j.castSucc, vertices j.succ) ∨
    edges (path j) = (vertices j.succ, vertices j.castSucc)

private theorem all_on_paths {n k : ℕ} {edges : Resistors n} {s t : Vertex n}
    (paths : Fin k → TerminalPath edges s t)
    (covers : ∀ e : Fin n, ∃ p : Fin k, ∃ j, (paths p).path j = e) :
    ∀ e, OnTerminalPath edges s t e := by
  intro e
  obtain ⟨p, j, hj⟩ := covers e
  exact ⟨_, _, _, (paths p).start, (paths p).finish, (paths p).injective,
    (paths p).joins, j, hj⟩

private theorem resistance_scaled {n : ℕ} (edges : Resistors n) (s t : Vertex n) (hst : s ≠ t)
    (paths : ∀ e, OnTerminalPath edges s t e) (volts : Vertex n → ℤ) (d : ℤ)
    (hd : 0 < d)
    (balance : ∀ v : Vertex n,
      (∑ e : Fin n,
        ((if (edges e).1 = v then volts v - volts (edges e).2 else 0) +
         (if (edges e).2 = v then volts v - volts (edges e).1 else 0))) =
           (if v = s then d else if v = t then -d else 0)) :
    IsResistance n (((volts s - volts t : ℤ) : ℚ) / (d : ℚ)) := by
  refine ⟨edges, s, t, hst, paths, (fun v => (volts v : ℚ) / (d : ℚ)), ?_, ?_⟩
  · rw [Int.cast_sub, sub_div]
  · intro v
    have h := congrArg (fun a : ℤ => (a : ℚ) / (d : ℚ)) (balance v)
    have hne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast at h
    simpa only [Finset.sum_div, add_div, ite_div, sub_div, zero_div, div_self hne,
       neg_div, Int.cast_one] using h

private theorem case_19 : 22233 ∈ Denominators 19 := by
  let edges : Resistors 19 := ![(4,1), (7,6), (1,5), (5,6), (7,0), (3,1),
    (1,0), (2,4), (2,9), (8,0), (9,5), (3,6), (2,0), (8,4), (4,6), (7,9), (7,3), (2,3), (8,5)]
  let volts : Vertex 19 → ℤ := ![0, 10039, 4152, 5932, 5920, 6071, 5492, 4045, 3997, 4756,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let paths : Fin 4 → TerminalPath edges 1 0 := ![
    ⟨9, ![1, 4, 2, 9, 7, 3, 6, 5, 8, 0], ![0, 7, 8, 15, 16, 11, 3, 18, 9],
      by decide, by decide, by decide, by decide⟩,
    ⟨9, ![1, 3, 2, 9, 5, 8, 4, 6, 7, 0], ![5, 17, 8, 10, 18, 13, 14, 1, 4],
      by decide, by decide, by decide, by decide⟩,
    ⟨9, ![1, 5, 8, 4, 6, 3, 7, 9, 2, 0], ![2, 18, 13, 14, 11, 16, 15, 8, 12],
      by decide, by decide, by decide, by decide⟩,
    ⟨1, ![1, 0], ![6], by decide, by decide, by decide, by decide⟩]
  have hvolts : volts 1 - volts 0 = 10039 := by decide
  refine ⟨(10039 : ℚ)/22233, ?_, ?_⟩
  · have h := resistance_scaled edges 1 0 (by decide)
      (all_on_paths paths (by decide)) volts 22233 (by decide) (by decide)
    simpa [hvolts] using h
  · exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime (a := 10039) (b := 22233) (by decide) (by decide))

private theorem case_20 : 39918 ∈ Denominators 20 := by
  let edges : Resistors 20 := ![(6,5), (9,2), (10,6), (7,6), (5,8), (10,4),
    (0,4), (4,5), (9,0), (3,1), (5,1), (10,1), (8,0), (3,7), (2,4), (6,2), (7,0), (3,2), (8,3), (1,9)]
  let volts : Vertex 20 → ℤ := ![0, 23629, 12017, 13333, 10350, 13889, 12503, 8612, 9074, 11882, 15494,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let paths : Fin 4 → TerminalPath edges 1 0 := ![
    ⟨10, ![1, 5, 8, 3, 7, 6, 10, 4, 2, 9, 0], ![10, 4, 18, 13, 3, 2, 5, 14, 1, 8],
      by decide, by decide, by decide, by decide⟩,
    ⟨8, ![1, 10, 4, 5, 6, 2, 3, 7, 0], ![11, 5, 7, 0, 15, 17, 13, 16],
      by decide, by decide, by decide, by decide⟩,
    ⟨10, ![1, 9, 2, 3, 7, 6, 10, 4, 5, 8, 0], ![19, 1, 17, 13, 3, 2, 5, 7, 4, 12],
      by decide, by decide, by decide, by decide⟩,
    ⟨7, ![1, 3, 8, 5, 6, 10, 4, 0], ![9, 18, 4, 0, 2, 5, 6],
      by decide, by decide, by decide, by decide⟩]
  have hvolts : volts 1 - volts 0 = 23629 := by decide
  refine ⟨(23629 : ℚ)/39918, ?_, ?_⟩
  · have h := resistance_scaled edges 1 0 (by decide)
      (all_on_paths paths (by decide)) volts 39918 (by decide) (by decide)
    simpa [hvolts] using h
  · exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime (a := 23629) (b := 39918) (by decide) (by decide))

end OMA.A340708Witness

theorem OMA.solution : OMA.R_oeis_a340708_R2.H1 :=
  ⟨OMA.A340708Witness.case_19, OMA.A340708Witness.case_20⟩
