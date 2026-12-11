import OMAReductions.R_oeis_a126326_R1

/- For the recurrence of https://github.com/lefttosolve2/open-math-agents/pull/125829
   we exclude products with at most two nonunit factors and products of seed values
   alone. A divisor cannot come from any of the last eight pairs. The remaining
   cases separate products of new values from products also containing a seed.
   The elementary pair identities and membership lemmas adapt our work in
   https://github.com/Ixionnyu/open-math-agents/blob/b2e8205ab0137e020c615c60572a34af0834e42e/reductions/oeis-a126326.R1.H2.R1.lean -/

namespace OMA.R_oeis_a126326_R1_H1_R1

open Finset

/-- A positive increasing triple propagates under the cubic recurrence. -/
private theorem positive (f : ℕ → ℤ) (s : ℕ)
    (recf : ∀ i, f (i+3) = 2 * f (i+2) + 4 * f (i+1) - 2 * f i)
    (base : 0 < f s ∧ f s ≤ f (s+1) ∧ f (s+1) ≤ f (s+2)) :
    ∀ i, s ≤ i → 0 < f i := by
  intro i hi
  suffices 0 < f i ∧ f i ≤ f (i+1) ∧ f (i+1) ≤ f (i+2) from this.1
  induction hi with
  | refl => exact base
  | @step i _ ih =>
    change 0 < f (i+1) ∧ f (i+1) ≤ f (i+2) ∧ f (i+2) ≤ f (i+3)
    have := recf i
    omega

/-- Apply the one-variable test to a row and two row differences, then to every
column. This certifies the whole quadrant from a three-by-three square. -/
private theorem quadrant (f : ℕ → ℕ → ℤ) (s : ℕ)
    (rows : ∀ i j, f i (j+3) = 2 * f i (j+2) + 4 * f i (j+1) - 2 * f i j)
    (cols : ∀ i j, f (i+3) j = 2 * f (i+2) j + 4 * f (i+1) j - 2 * f i j)
    (base :
      let good := fun g : ℕ → ℤ => 0 < g s ∧ g s ≤ g (s+1) ∧ g (s+1) ≤ g (s+2)
      good (f s) ∧ good (fun j => f (s+1) j - f s j) ∧
        good (fun j => f (s+2) j - f (s+1) j)) :
    ∀ i j, s ≤ i → s ≤ j → 0 < f i j := by
  intro i j hi hj
  have diff (a b : ℕ) (k : ℕ) :
      f a (k+3) - f b (k+3) =
        2 * (f a (k+2) - f b (k+2)) + 4 * (f a (k+1) - f b (k+1)) - 2 * (f a k - f b k) := by
    rw [rows, rows b]; ring
  have h₀ := positive _ s (rows s) base.1 j hj
  have h₁ := positive (fun k => f (s+1) k - f s k) s (diff _ _) base.2.1 j hj
  have h₂ := positive (fun k => f (s+2) k - f (s+1) k) s (diff _ _) base.2.2 j hj
  exact positive (fun k => f k j) s (fun k => cols k j) (by omega) i hi

/-- Two consecutive integer multiples bracket a shifted sequence forever if
both margins pass the positivity test. -/
private theorem no_dvd (a b : ℕ → ℕ) (d : ℕ)
    (ra : ∀ i, (a (i+3) : ℤ) = 2 * a (i+2) + 4 * a (i+1) - 2 * a i)
    (rb : ∀ i, (b (i+3) : ℤ) = 2 * b (i+2) + 4 * b (i+1) - 2 * b i)
    (base :
      let m := b (9+d) / a 9
      let good := fun g : ℕ → ℤ => 0 < g 9 ∧ g 9 ≤ g 10 ∧ g 10 ≤ g 11
      good (fun i => (b (i+d) : ℤ) - m * (a i : ℤ)) ∧
      good (fun i => ((m : ℤ)+1) * a i - b (i+d)) ∧
      ∀ i : Fin 9, ¬ a i.val ∣ b (i.val+d)) :
    ∀ i, ¬ a i ∣ b (i+d) := by
  intro i
  by_cases hi : 9 ≤ i
  · let m := b (9+d) / a 9
    have rb' (k : ℕ) : (b (k+3+d) : ℤ) = 2 * b (k+2+d) + 4 * b (k+1+d) - 2 * b (k+d) := by
      simpa only [Nat.add_right_comm k d] using rb (k+d)
    have low := positive (fun k => (b (k+d) : ℤ) - m * (a k : ℤ)) 9
      (by intro k; rw [ra, rb']; ring) base.1 i hi
    have high := positive (fun k => ((m : ℤ)+1) * a k - b (k+d)) 9
      (by intro k; rw [ra, rb']; ring) base.2.1 i hi
    have h₁ : m * a i < b (i+d) := by exact_mod_cast sub_pos.mp low
    have h₂ : b (i+d) < (m+1) * a i := by exact_mod_cast sub_pos.mp high
    rintro ⟨t, ht⟩
    rw [ht, mul_comm (a i)] at h₁ h₂
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right h₁)))
      (Nat.lt_of_mul_lt_mul_right h₂)
  · exact base.2.2 ⟨i, by omega⟩

/-- No product of at least three earlier non-seed terms hits the current pair. -/
def H1 : Prop :=
  let S : List ℕ := [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594]
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l,e,h,d) => let x := 2*e+h-d; (l ++ [x,x+h], x+h, 2*e, h)
  let q := fun i : ℕ => step^[i] (S, 6594, 3936, 1504)
  let X := fun i => 2 * (q i).2.1 + (q i).2.2.1 - (q i).2.2.2
  let Y := fun i => X i + (q i).2.2.1
  ∀ k, ∀ U ⊆ ((q (k-8)).1.toFinset \ S.toFinset), 3 ≤ U.card →
    (∏ u ∈ U, u) ≠ X k ∧ (∏ u ∈ U, u) ≠ Y k

/-- The remaining mixed products contain both a nontrivial seed and a later term. -/
def H2 : Prop :=
  let S : List ℕ := [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594]
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l,e,h,d) => let x := 2*e+h-d; (l ++ [x,x+h], x+h, 2*e, h)
  let q := fun i : ℕ => step^[i] (S, 6594, 3936, 1504)
  let X := fun i => 2 * (q i).2.1 + (q i).2.2.1 - (q i).2.2.2
  let Y := fun i => X i + (q i).2.2.1
  ∀ k, ∀ U ⊆ (q (k-8)).1.toFinset.erase 1, 3 ≤ U.card →
    (∃ u ∈ U, u ∈ S) → (∃ u ∈ U, u ∉ S) →
    (∏ u ∈ U, u) ≠ X k ∧ (∏ u ∈ U, u) ≠ Y k

section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a126326_R1.H1 := by
  intro onlyNew mixed
  let S : List ℕ := [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594]
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l,e,h,d) => let x := 2*e+h-d; (l ++ [x,x+h], x+h, 2*e, h)
  let q := fun i : ℕ => step^[i] (S, 6594, 3936, 1504)
  let X := fun i => 2 * (q i).2.1 + (q i).2.2.1 - (q i).2.2.2
  let Y := fun i => X i + (q i).2.2.1
  have pair_advance (k : ℕ) :
      q (k + 1) = ((q k).1 ++ [X k, Y k], Y k, 2 * (q k).2.1, (q k).2.2.1) := by
    exact Function.iterate_succ_apply' _ _ _

  have pair_invariant (k : ℕ) :
      (q k).2.2.1 < (q k).2.1 ∧ 2 * (q k).2.2.2 < (q k).2.2.1 ∧ 0 < (q k).2.2.2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pair_advance]
      dsimp only [Y, X] at ih ⊢
      omega

  have pair_order (k : ℕ) : X k < Y k ∧ Y k < X (k + 1) := by
    have inv := pair_invariant k
    change X k < X k + (q k).2.2.1 ∧
      Y k < 2 * (q (k + 1)).2.1 + (q (k + 1)).2.2.1 - (q (k + 1)).2.2.2
    rw [pair_advance]
    dsimp only at inv ⊢
    omega

  have xmono : Monotone X :=
    monotone_nat_of_le_succ fun i => ((pair_order i).1.trans (pair_order i).2).le
  have ymono : Monotone Y :=
    monotone_nat_of_le_succ fun i => ((pair_order i).2.trans (pair_order (i + 1)).1).le

  have pair_laws (k : ℕ) :
      (X k : ℤ) = 2 * (q k).2.1 + (q k).2.2.1 - (q k).2.2.2 ∧
      (Y k : ℤ) = X k + (q k).2.2.1 ∧
      ((q (k + 1)).2.1 : ℤ) = Y k ∧
      ((q (k + 1)).2.2.1 : ℤ) = 2 * (q k).2.1 ∧
      ((q (k + 1)).2.2.2 : ℤ) = (q k).2.2.1 := by
    have inv := pair_invariant k
    have hd : (q k).2.2.2 ≤ 2 * (q k).2.1 + (q k).2.2.1 := by omega
    simp only [pair_advance, X, Y, Nat.cast_add, Nat.cast_sub hd,
      Nat.cast_mul, Nat.cast_ofNat, and_self]

  have pair_recurrences (k : ℕ) :
      (X (k + 3) : ℤ) = 2 * X (k + 2) + 4 * X (k + 1) - 2 * X k ∧
      (Y (k + 3) : ℤ) = 2 * Y (k + 2) + 4 * Y (k + 1) - 2 * Y k := by
    obtain ⟨a, b, c, d, e⟩ := pair_laws k
    obtain ⟨f, g, h, i, j⟩ := pair_laws (k + 1)
    obtain ⟨l, m, o, p, r⟩ := pair_laws (k + 2)
    obtain ⟨s, t, _, _, _⟩ := pair_laws (k + 3)
    constructor <;> linarith only [a, b, c, d, e, f, g, h, i, j, l, m, o, p, r, s, t]

  have term_origin (k u : ℕ) (hu : u ∈ (q k).1) :
      u ∈ S ∨ ∃ i < k, u = X i ∨ u = Y i := by
    induction k with
    | zero => exact Or.inl hu
    | succ k ih =>
      rw [pair_advance] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hold | hnew
      · rcases ih hold with hseed | ⟨i, hi, hterm⟩
        · exact Or.inl hseed
        · exact Or.inr ⟨i, hi.trans (Nat.lt_succ_self k), hterm⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hnew⟩

  have pair_mem_next (i : ℕ) : X i ∈ (q (i + 1)).1 ∧ Y i ∈ (q (i + 1)).1 := by
    rw [pair_advance]
    simp

  have prefix_mem_mono {i j u : ℕ} (h : i ≤ j) (hu : u ∈ (q i).1) : u ∈ (q j).1 := by
    induction h with
    | refl => exact hu
    | @step j h ih =>
      rw [pair_advance]
      exact List.mem_append_left _ ih

  have rx (n : ℕ) := (pair_recurrences n).1
  have ry (n : ℕ) := (pair_recurrences n).2
  have seed_free (k : ℕ) : (¬ X k ∣ ∏ u ∈ S.toFinset, u) ∧ (¬ Y k ∣ ∏ u ∈ S.toFinset, u) := by
    let P := ∏ u ∈ S.toFinset, u
    by_cases h : k < 58
    · have hsmall : ∀ i : Fin 58, (¬ X i.val ∣ P) ∧ (¬ Y i.val ∣ P) := by decide +kernel
      exact hsmall ⟨k, h⟩
    · have hpos : 0 < P := by decide +kernel
      have hlt : P < X k := (show P < X 58 by decide +kernel).trans_le (xmono (by omega))
      exact ⟨fun hd => hlt.not_ge (Nat.le_of_dvd hpos hd),
        fun hd => (hlt.trans (pair_order k).1).not_ge (Nat.le_of_dvd hpos hd)⟩
  let Z := fun t : Bool => if t then Y else X
  have rz (t : Bool) (k : ℕ) : (Z t (k+3) : ℤ) =
      2 * Z t (k+2) + 4 * Z t (k+1) - 2 * Z t k := by
    cases t
    · exact rx k
    · exact ry k
  have nearby (u v : Bool) (i k : ℕ) (h : i < k) (h' : k ≤ i+8) : ¬ Z u i ∣ Z v k := by
    have table : ∀ a b : Bool, ∀ e : Fin 8,
        let d := e.val + 1
        let m := Z b (9+d) / Z a 9
        let good := fun g : ℕ → ℤ => 0 < g 9 ∧ g 9 ≤ g 10 ∧ g 10 ≤ g 11
        good (fun j => (Z b (j+d) : ℤ) - m * (Z a j : ℤ)) ∧
        good (fun j => ((m : ℤ)+1) * Z a j - Z b (j+d)) ∧
        ∀ j : Fin 9, ¬ Z a j.val ∣ Z b (j.val+d) := by decide +kernel
    let d : Fin 8 := ⟨k-i-1, by omega⟩
    have eq : k = i+(d.val+1) := by dsimp [d]; omega
    rw [eq]
    exact no_dvd _ _ _ (rz u) (rz v) (table u v d) i
  have large_jump (i : ℕ) : 6594 * Y i < X (i+9) := by
    have ht := positive (fun k => (X (k+9) : ℤ) - 6594 * Y k) 0 (by
      intro k
      simp only [Nat.add_right_comm k 3 9, Nat.add_right_comm k 2 9, Nat.add_right_comm k 1 9]
      rw [rx, ry]; ring) (by decide +kernel) i (Nat.zero_le _)
    exact_mod_cast sub_pos.mp ht
  -- The product of two generated terms falls in a gap just after pair i+j+8.
  let L := fun i j => (X i : ℤ) * X j - Y (i+j+8)
  let H := fun i j => (X (i+j+9) : ℤ) - Y i * (Y j : ℤ)
  have ls (i j : ℕ) : L i j = L j i := by
    dsimp [L]; rw [mul_comm, Nat.add_comm i j]
  have hs (i j : ℕ) : H i j = H j i := by
    dsimp [H]; rw [mul_comm, Nat.add_comm i j]
  have lr (i j : ℕ) : L i (j+3) = 2 * L i (j+2) + 4 * L i (j+1) - 2 * L i j := by
    dsimp [L]
    rw [show i+(j+3)+8 = i+j+8+3 by omega, show i+(j+2)+8 = i+j+8+2 by omega,
      show i+(j+1)+8 = i+j+8+1 by omega, rx j, ry (i+j+8)]
    ring
  have hr (i j : ℕ) : H i (j+3) = 2 * H i (j+2) + 4 * H i (j+1) - 2 * H i j := by
    dsimp [H]
    rw [show i+(j+3)+9 = i+j+9+3 by omega, show i+(j+2)+9 = i+j+9+2 by omega,
      show i+(j+1)+9 = i+j+9+1 by omega, ry j, rx (i+j+9)]
    ring
  have low (i j : ℕ) : Y (i+j+8) < X i * X j := by
    have h := quadrant L 0 lr (by
      intro a b; rw [ls _ b, ls (a+2) b, ls (a+1) b, ls a b]; exact lr _ _)
      (by decide +kernel) i j (Nat.zero_le _) (Nat.zero_le _)
    change 0 < (X i : ℤ) * X j - Y (i+j+8) at h
    exact_mod_cast sub_pos.mp h
  have high (i j : ℕ) (hne : i ≠ 1 ∨ j ≠ 1) : Y i * Y j < X (i+j+9) := by
    have h0 := positive (H 0) 0 (hr 0) (by decide +kernel)
    have h1 := positive (H 1) 2 (hr 1) (by decide +kernel)
    have h2 := quadrant H 2 hr (by
      intro a b; rw [hs _ b, hs (a+2) b, hs (a+1) b, hs a b]; exact hr _ _)
      (by decide +kernel)
    suffices 0 < H i j by
      change 0 < (X (i+j+9) : ℤ) - Y i * (Y j : ℤ) at this
      exact_mod_cast sub_pos.mp this
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact h0 j (Nat.zero_le _)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (h0 i (Nat.zero_le _)).trans_eq (hs 0 i)
    by_cases h : i = 1
    · subst i; exact h1 j (by omega)
    by_cases h' : j = 1
    · subst j; exact (h1 i (by omega)).trans_eq (hs 1 i)
    exact h2 i j (by omega) (by omega)
  have bracket (i j u v : ℕ) (hu : u = X i ∨ u = Y i) (hv : v = X j ∨ v = Y j)
      (hne : v ≠ u) : Y (i+j+8) < u*v ∧ u*v < X (i+j+9) := by
    have := pair_order i
    have := pair_order j
    refine ⟨(low i j).trans_le (Nat.mul_le_mul (by omega) (by omega)), ?_⟩
    by_cases h : i ≠ 1 ∨ j ≠ 1
    · exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) (high i j h)
    push Not at h
    rw [h.1] at hu
    rw [h.2] at hv
    have eq : u*v = X 1 * Y 1 := by
      rcases hu with a | a <;> rcases hv with b | b
      · exact (hne (b.trans a.symm)).elim
      · rw [a, b]
      · rw [a, b, mul_comm]
      · exact (hne (b.trans a.symm)).elim
    rw [eq, h.1, h.2]
    decide +kernel

  have exclude_product (k z : ℕ) (hz : z = X k ∨ z = Y k) (U : Finset ℕ)
      (hU : U ⊆ (q k).1.toFinset) (hp : ∏ u ∈ U, u = z) : False := by
    let T := U.erase 1
    have hT : ∏ u ∈ T, u = z := by
      by_cases h : 1 ∈ U
      · simpa only [T, mul_one, hp] using prod_erase_mul U (fun u => u) h
      · simpa [T, erase_eq_of_notMem h] using hp
    have older (u : ℕ) (hu : u ∈ T) :
        u ∈ S ∨ ∃ i, i+9 ≤ k ∧ (u = X i ∨ u = Y i) := by
      rcases term_origin k u (List.mem_toFinset.mp (hU (mem_of_mem_erase hu))) with
        h | ⟨i, hi, h⟩
      · exact Or.inl h
      refine Or.inr ⟨i, ?_, h⟩
      by_contra! hclose
      have hd : u ∣ z := hT ▸ dvd_prod_of_mem (fun u => u) hu
      have n := fun a b => nearby a b i k hi (by omega)
      rcases h with rfl | rfl <;> rcases hz with rfl | rfl
      · exact n false false hd
      · exact n false true hd
      · exact n true false hd
      · exact n true true hd
    have cut : T ⊆ (q (k-8)).1.toFinset.erase 1 := by
      intro u hu
      refine mem_erase.mpr ⟨ne_of_mem_erase hu, List.mem_toFinset.mpr ?_⟩
      rcases older u hu with h | ⟨i, hi, h⟩
      · exact prefix_mem_mono (Nat.zero_le _) h
      apply prefix_mem_mono (i := i+1) (by omega)
      rcases h with rfl | rfl
      · exact (pair_mem_next i).1
      · exact (pair_mem_next i).2
    obtain ⟨u, hu, hnew⟩ : ∃ u ∈ T, u ∉ S := by
      by_contra! allSeed
      have hd := prod_dvd_prod_of_subset T S.toFinset (fun u => u)
        (fun u h => List.mem_toFinset.mpr (allSeed u h))
      rw [hT] at hd
      rcases hz with rfl | rfl
      · exact (seed_free k).1 hd
      · exact (seed_free k).2 hd
    obtain ⟨i, hi, huv⟩ := (older u hu).resolve_left hnew
    have many : 3 ≤ T.card := by
      by_contra! few
      let v := ∏ t ∈ T.erase u, t
      have eq : u*v = z := by
        rw [mul_comm]
        exact (prod_erase_mul T (fun t => t) hu).trans hT
      have casesV : v ∈ S ∨ (v ≠ u ∧ ∃ j, j+9 ≤ k ∧ (v = X j ∨ v = Y j)) := by
        have he := card_erase_of_mem hu
        by_cases h : (T.erase u).card = 0
        · have hv : v = 1 := by simp [v, card_eq_zero.mp h]
          rw [hv]
          exact Or.inl (by decide)
        obtain ⟨w, hw⟩ := card_eq_one.mp (show (T.erase u).card = 1 by omega)
        have hv : v ∈ T.erase u := by simp [v, hw]
        rcases older v (mem_of_mem_erase hv) with a | b
        · exact Or.inl a
        · exact Or.inr ⟨ne_of_mem_erase hv, b⟩
      have hzlo : X k ≤ z := by have := pair_order k; omega
      have hzhi : z ≤ Y k := by have := pair_order k; omega
      rcases casesV with seed | ⟨hne, j, _, hv⟩
      · have hb : ∀ a ∈ S, a ≤ 6594 := by decide
        have huY : u ≤ Y i := by have := pair_order i; omega
        have hle : u*v ≤ 6594 * Y i := by rw [mul_comm]; exact Nat.mul_le_mul (hb v seed) huY
        exact (hle.trans_lt (large_jump i)).not_ge ((xmono hi).trans (hzlo.trans_eq eq.symm))
      obtain ⟨lo, up⟩ := bracket i j u v huv hv hne
      by_cases h : k ≤ i+j+8
      · exact lo.not_ge (eq.le.trans (hzhi.trans (ymono h)))
      · exact up.not_ge ((xmono (by omega)).trans (hzlo.trans_eq eq.symm))
    have no : (∏ t ∈ T, t) ≠ X k ∧ (∏ t ∈ T, t) ≠ Y k := by
      by_cases h : ∃ s ∈ T, s ∈ S
      · exact mixed k T cut many h ⟨u, hu, hnew⟩
      exact onlyNew k T (fun s hs => mem_sdiff.mpr
        ⟨mem_of_mem_erase (cut hs), fun hm => h ⟨s, hs, List.mem_toFinset.mp hm⟩⟩) many
    exact hz.elim (fun h => no.1 (hT.trans h)) (fun h => no.2 (hT.trans h))

  intro k
  constructor
  · rintro ⟨U, hU, _, hp⟩
    exact exclude_product k (X k) (Or.inl rfl) U hU hp
  · rintro ⟨U, hU, _, hp⟩
    change ∏ u ∈ U, u = Y k at hp
    have no : X k ∉ U := by
      intro h
      have hd : X k ∣ Y k := hp ▸ dvd_prod_of_mem (fun u => u) h
      obtain ⟨t, ht⟩ := hd
      have big := (pair_order k).1
      have ht' : 1 < t := Nat.lt_of_mul_lt_mul_left (show X k * 1 < X k * t by rw [mul_one, ← ht]; exact big)
      have bound : X k * 2 ≤ Y k := (Nat.mul_le_mul_left _ ht').trans_eq ht.symm
      have inv := pair_invariant k
      dsimp only [Y, X] at bound
      omega
    apply exclude_product k (Y k) (Or.inr rfl) U _ hp
    intro u hu
    have h := List.mem_toFinset.mp (hU hu)
    change u ∈ (q k).1 ++ [X k] at h
    simp only [List.mem_append, List.mem_singleton] at h
    exact List.mem_toFinset.mpr (h.resolve_right (fun he => no (he ▸ hu)))

end

end OMA.R_oeis_a126326_R1_H1_R1
