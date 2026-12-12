import OMAStatements.S_oeis_a155828
-- Earlier proof by @ivillar (#13395).
-- https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a155828.lean
-- Earlier shortenings by @jeanibarz and @MMexicann.
-- Following Zhi-Wei Sun, count the square roots of unity.
-- Including k = 0 lets us work directly with the entire 2-torsion subgroup.

open Finset OMA.S_oeis_a155828

theorem OMA.solution : type_of% @OMA.S_oeis_a155828.main := by
  intro n hn
  rcases hn.eq_or_lt with h | h
  · subst n
    have ne : ¬ IsSquare (2 : ℕ) := by
      rintro ⟨r, hr⟩
      simpa using (Nat.exists_mul_self 2).1 ⟨r, hr.symm⟩
    exact ⟨0, by simp [a, ne]⟩
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨h⟩
  let H := (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).ker
  have hP : IsPGroup 2 H := by
    intro g
    refine ⟨1, ?_⟩
    have hg := g.2
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hg
    ext
    simp [hg]
  obtain ⟨m, hm⟩ := hP.exists_card_eq
  let R (u : H) := (u.val.val : ZMod n).val
  -- Send each root's least representative r to the unique k with k * n + 1 = r².
  let K (u : H) := (R u ^ 2 - 1) / n
  have eq (u : H) : K u * n + 1 = R u ^ 2 := by
    have hu := u.2
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hu
    have hp : R u ≠ 0 := (ZMod.val_ne_zero _).mpr (Units.ne_zero _)
    have hsq := Nat.one_le_pow 2 (R u) (Nat.pos_of_ne_zero hp)
    have hd : n ∣ R u ^ 2 - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hsq]
      simp [R, ← Units.val_pow_eq_pow_val, hu]
    exact (congrArg (· + 1) (Nat.div_mul_cancel hd)).trans (Nat.sub_add_cancel hsq)
  let S := (Icc 0 n).filter fun k => IsSquare (k * n + 1)
  have size : (univ : Finset H).card = S.card := by
    refine card_bij (fun u _ => K u) ?_ ?_ ?_
    · intro u _
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, R u, by rw [eq, sq]⟩
      have hr : R u < n := ZMod.val_lt _
      nlinarith [eq u]
    · intro u _ v _ e
      have he := eq u
      rw [e, eq v] at he
      have er : R u = R v := by nlinarith
      exact Subtype.ext (Units.ext (ZMod.val_injective _ er))
    · intro k hk
      obtain ⟨hk, r, hr⟩ := mem_filter.mp hk
      have hkn := (mem_Icc.mp hk).2
      have root : (r : ZMod n) * (r : ZMod n) = 1 := by
        simpa using congrArg (fun t : ℕ => (t : ZMod n)) hr.symm
      have lt : r < n := by
        by_contra! hle
        rcases hle.eq_or_lt with rfl | hle
        · simp at root
        nlinarith [Nat.mul_le_mul_right n hkn]
      let y : H := ⟨Units.mkOfMulEqOne r r root, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]
        ext
        simpa [sq] using root⟩
      have ey : R y = r := by simp [R, y, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
      refine ⟨y, mem_univ _, ?_⟩
      apply Nat.eq_of_mul_eq_mul_right hn
      have ht := eq y
      rw [ey, sq, ← hr] at ht
      omega
  have h0 : 0 ∈ S := by simp [S]
  have rem : S.erase 0 = (Icc 1 n).filter (fun k => IsSquare (k * n + 1)) := by
    ext k
    simp [S, Nat.one_le_iff_ne_zero, and_assoc]
  rw [card_univ, ← Nat.card_eq_fintype_card, hm, ← card_erase_add_one h0, rem] at size
  exact ⟨m, by unfold a; omega⟩
