import OMAStatements.S_mo_383940
import Mathlib

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/25b23c5fd046474bb5f8e9aef2f8b289df4f3b10/proofs/mo-383940.lean

open OMA.S_mo_383940

lemma dist5 (a b c d : ℝ) (h : (a - c)^2 + (b - d)^2 = 5) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = Real.sqrt 5 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs, h]

lemma ne_pt (a b c d : ℝ) (h : a ≠ c ∨ b ≠ d) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[c, d] := by
  intro e
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e
  simp at e0 e1
  rcases h with h | h
  · exact h e0
  · exact h e1

lemma span_top (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ affineSpan ℝ (Set.range s.points) := by
  rw [s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)]
  exact AffineSubspace.mem_top _ _ _

lemma rad (f : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hf : f = ![!₂[(0:ℝ), 0], !₂[(4:ℝ), 0], !₂[(1:ℝ), 3], !₂[(1:ℝ), 1]])
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (hs : Set.range s.points ⊆ Set.range f) : s.circumradius = Real.sqrt 5 := by
  -- One of the four vertices is omitted from this triangle.
  have hm : ∀ i, ∃ k, f k = s.points i := fun i => hs ⟨i, rfl⟩
  choose σ hσ using hm
  have hns : ¬ Function.Surjective σ := by
    intro h
    have := Fintype.card_le_of_surjective σ h
    simp at this
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨j, hj⟩ := hns
  -- The center indexed by j is equidistant from the other three vertices.
  let centers : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[(3:ℝ), 2], !₂[(-1:ℝ), 2], !₂[(2:ℝ), -1], !₂[(2:ℝ), 1]]
  have hc (i k : Fin 4) (hne : i ≠ k) : dist (f i) (centers k) = Real.sqrt 5 := by
    subst hf
    fin_cases i <;> fin_cases k <;> first | exact (hne rfl).elim | exact dist5 _ _ _ _ (by norm_num)
  refine (s.eq_circumradius_of_dist_eq (span_top s (centers j)) ?_).symm
  intro i
  rw [← hσ i]
  exact hc _ _ (hj i)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383940.main) := by
  intro h
  set f : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[(0:ℝ), 0], !₂[(4:ℝ), 0], !₂[(1:ℝ), 3], !₂[(1:ℝ), 1]] with hf
  have hrad : ∀ s t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      Set.range s.points ⊆ Set.range f → Set.range t.points ⊆ Set.range f →
      s.circumradius = t.circumradius :=
    fun s t hs ht => (rad f hf s hs).trans (rad f hf t ht).symm
  have i1 : AffineIndependent ℝ ![!₂[(0:ℝ), 0], !₂[(4:ℝ), 0], !₂[(1:ℝ), 3]] := by
    refine EuclideanGeometry.Cospherical.affineIndependent_of_ne
      ⟨!₂[(2:ℝ), 1], Real.sqrt 5, ?_⟩ (ne_pt _ _ _ _ (by norm_num)) (ne_pt _ _ _ _ (by norm_num))
      (ne_pt _ _ _ _ (by norm_num))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro p (rfl | rfl | rfl) <;> exact dist5 _ _ _ _ (by norm_num)
  have i2 : AffineIndependent ℝ ![!₂[(0:ℝ), 0], !₂[(4:ℝ), 0], !₂[(1:ℝ), 1]] := by
    refine EuclideanGeometry.Cospherical.affineIndependent_of_ne
      ⟨!₂[(2:ℝ), -1], Real.sqrt 5, ?_⟩ (ne_pt _ _ _ _ (by norm_num)) (ne_pt _ _ _ _ (by norm_num))
      (ne_pt _ _ _ _ (by norm_num))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro p (rfl | rfl | rfl) <;> exact dist5 _ _ _ _ (by norm_num)
  let s1 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨_, i1⟩
  let s2 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨_, i2⟩
  have c1 : s1.circumcenter = !₂[(2:ℝ), 1] := by
    refine (s1.eq_circumcenter_of_dist_eq (span_top s1 _) (r := Real.sqrt 5) ?_).symm
    intro i; fin_cases i <;> exact dist5 _ _ _ _ (by norm_num)
  have c2 : s2.circumcenter = !₂[(2:ℝ), -1] := by
    refine (s2.eq_circumcenter_of_dist_eq (span_top s2 _) (r := Real.sqrt 5) ?_).symm
    intro i; fin_cases i <;> exact dist5 _ _ _ _ (by norm_num)
  have r1 : Set.range s1.points ⊆ Set.range f := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have r2 : Set.range s2.points ⊆ Set.range f := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  have key := h 2 (Set.range f) (Set.finite_range f) hrad s1 s2 r1 r2
  rw [c1, c2] at key
  exact ne_pt _ _ _ _ (by norm_num) key
