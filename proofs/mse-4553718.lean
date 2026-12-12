import OMAStatements.S_mse_4553718

-- Earlier proof by @ivillar, PR #24460, using the modular model in Qiaochu
-- Yuan's answer. Original result by Angina Seng, https://math.stackexchange.com/a/3759624.
-- https://github.com/lefttosolve2/open-math-agents/blob/db58017638aed85dbb8fb400aa88fb85b8a3220d/proofs/mse-4553718.lean
open OMA.S_mse_4553718

-- A color-preserving power fixes each position: shuffling both cards doubles
-- their displacement, which is impossible at a nonzero maximum.
private theorem rigidity {n k : ℕ} (hn : 0 < n) (h : colorsReturn n k)
    (j : ℕ) (hj : j < 2*n) : (outShuffle n)^[k] j = j := by
  let f := (outShuffle n)^[k]
  let d (i : ℕ) := Nat.dist (f i) i
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (2*n)) d
    ⟨j,Finset.mem_range.mpr hj⟩
  have hc : f i < n ↔ i < n := h i (Finset.mem_range.mp hi)
  have he : f (outShuffle n i) = outShuffle n (f i) :=
    (Function.iterate_succ_apply _ _ _).symm.trans (Function.iterate_succ_apply' _ _ _)
  have hu := hm (outShuffle n i) (Finset.mem_range.mpr (by
    have := Finset.mem_range.mp hi
    unfold outShuffle
    split <;> omega))
  have hv := hm j (Finset.mem_range.mpr hj)
  unfold d Nat.dist at hu hv
  rw [he] at hu
  change f j = j
  unfold outShuffle at hu
  split_ifs at hu <;> omega

theorem OMA.solution : type_of% @OMA.S_mse_4553718.main := by
  intro n hn
  let m := 2*n-1
  have hm : 0 < m := by unfold m; omega
  let : NeZero m := ⟨hm.ne'⟩
  have unit : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr ⟨n-1, by unfold m; omega⟩)
  have shuffle (i : ℕ) (hi : i < m) (k : ℕ) :
      (outShuffle n)^[k] i = 2^k*i % m := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
      conv_rhs => rw [← Nat.mul_mod_mod]
      generalize h : 2^k*i % m = x
      have hx := Nat.mod_lt (2^k*i) hm
      rw [h] at hx
      unfold outShuffle m at *
      split
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
  have modEq (k : ℕ) : (2 : ZMod m)^k = 1 ↔ 2^k % m = 1 % m := by
    simpa using ZMod.natCast_eq_natCast_iff' (2^k) 1 m
  refine ⟨⟨unit.isOfFinOrder.orderOf_pos,?_⟩,?_⟩
  · intro i hi
    by_cases h : i < m
    · rw [shuffle i h, Nat.mul_mod, (modEq _).mp (pow_orderOf_eq_one _),
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt h]
    · have eq : i = m := by unfold m at *; omega
      have last : outShuffle n i = i := by
        unfold m at eq
        unfold outShuffle
        split <;> omega
      rw [Function.iterate_fixed last]
  · rintro k ⟨hk,h⟩
    apply orderOf_le_of_pow_eq_one hk
    rw [modEq]
    by_cases h1 : 1 < m
    · have e := rigidity hn h 1 (by omega)
      rwa [shuffle 1 h1,mul_one,← Nat.mod_eq_of_lt h1] at e
    · rw [show m = 1 by omega]
      simp only [Nat.mod_one]
