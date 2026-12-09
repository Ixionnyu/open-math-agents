import OMAStatements.S_mo_266737

open OMA.S_mo_266737 Ordinal
open scoped Ordinal

theorem OMA.solution : type_of% @OMA.S_mo_266737.main := by
  refine ⟨fun x => ?_, ?_⟩
  · dsimp only [rationalIndicator]
    split_ifs <;> norm_num
  · rintro ⟨a, ha1, hasucc, halim⟩
    -- An upper semicontinuous function bounded below on an interval-dense set
    -- has the same lower bound everywhere, including both endpoints.
    have bound_of_between (P : ℝ → Prop)
        (between : ∀ a b, a < b → ∃ y, P y ∧ a < y ∧ y < b)
        (g : Set.Icc (0 : ℝ) 1 → ℝ) (c : ℝ) (hg : UpperSemicontinuous g)
        (hP : ∀ x, P x.val → c ≤ g x) (x : Set.Icc (0 : ℝ) 1) : c ≤ g x := by
      by_contra! hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hg.isOpen_preimage c) x hlt
      have hinterval : max 0 (x.val - δ) < min 1 (x.val + δ) :=
        max_lt (lt_min zero_lt_one (by linarith [x.2.1]))
          (lt_min (by linarith [x.2.2]) (by linarith))
      obtain ⟨r, hr, hlo, hhi⟩ := between _ _ hinterval
      have hl := (le_max_right 0 (x.val - δ)).trans_lt hlo
      have hu := hhi.trans_le (min_le_right 1 (x.val + δ))
      let y : Set.Icc (0 : ℝ) 1 :=
        ⟨r, (le_max_left 0 (x.val - δ)).trans hlo.le,
          hhi.le.trans (min_le_left 1 (x.val + δ))⟩
      have hdist : dist y x < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        dsimp only [y]
        exact ⟨by linarith, by linarith⟩
      exact (not_lt_of_ge (hP y hr)) (hball hdist)
    have rat_between (a b : ℝ) (hab : a < b) :
        ∃ y, (∃ q : ℚ, (q : ℝ) = y) ∧ a < y ∧ y < b := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      exact ⟨q, ⟨q, rfl⟩, hq1, hq2⟩
    have husc_rat := bound_of_between _ rat_between
    have husc_irrat := bound_of_between Irrational (fun _ _ => exists_irrational_btwn)
    have hreg_const : ∀ (v w : Set.Icc (0 : ℝ) 1 → ℝ) (c : ℝ), IsReg v w →
        (∀ x, v x ≤ c) → (∀ g, UpperSemicontinuous g → v ≤ g → ∀ x, c ≤ g x) →
        w = fun _ => c := by
      intro v w c hw hle hge
      exact le_antisymm (hw.2 ⟨upperSemicontinuous_const, hle⟩) (hge w hw.1.1 hw.1.2)
    have hrat_val : ∀ x, (∃ q : ℚ, (q : ℝ) = x.val) → rationalIndicator x = 1 := fun x hx => by
      dsimp only [rationalIndicator]
      exact if_pos hx
    have hirr_val : ∀ x, (¬ ∃ q : ℚ, (q : ℝ) = x.val) → rationalIndicator x = 0 := fun x hx => by
      dsimp only [rationalIndicator]
      exact if_neg hx
    have hrat_le : ∀ x, rationalIndicator x ≤ 1 := fun x => by
      dsimp only [rationalIndicator]
      split_ifs <;> norm_num
    have hrat_nonneg : ∀ x, 0 ≤ rationalIndicator x := fun x => by
      dsimp only [rationalIndicator]
      split_ifs <;> norm_num
    have han : ∀ n : ℕ, a ((n + 1 : ℕ) : Ordinal.{0}) = fun _ => ((n + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero =>
        have h1le : (1 : Ordinal.{0}) ≤ ω :=
          le_of_lt (by simpa only [Nat.cast_one] using Ordinal.natCast_lt_omega0 1)
        have hreg := ha1 h1le
        simpa only [zero_add, Nat.cast_one] using hreg_const rationalIndicator (a 1) 1 hreg hrat_le
          (fun g hg hvg => husc_rat g 1 hg fun x hx => by rw [← hrat_val x hx]; exact hvg x)
      | succ k ih =>
        have hpos : (0 : Ordinal.{0}) < ((k + 1 : ℕ) : Ordinal.{0}) := by
          rw [Nat.cast_succ]
          exact lt_of_le_of_lt zero_le (Order.lt_succ_of_le le_rfl)
        have hleω : ((k + 1 : ℕ) : Ordinal.{0}) + 1 ≤ ω := by
          rw [← Nat.cast_succ]
          exact le_of_lt (Ordinal.natCast_lt_omega0 (k + 2))
        obtain ⟨b, hb1, hb2⟩ := hasucc ((k + 1 : ℕ) : Ordinal.{0}) hpos hleω
        rw [ih] at hb1
        have hb : b = fun _ => ((k + 1 : ℕ) : ℝ) := by
          refine hreg_const _ b ((k + 1 : ℕ) : ℝ) hb1 (fun x => by linarith [hrat_nonneg x])
            (fun g hg hvg => husc_irrat g ((k + 1 : ℕ) : ℝ) hg fun x hx => ?_)
          have hgx := hvg x
          dsimp only at hgx
          rw [hirr_val x hx, _root_.sub_zero] at hgx
          exact hgx
        rw [hb, ← Nat.cast_succ] at hb2
        refine hreg_const _ (a ((k + 2 : ℕ) : Ordinal.{0})) ((k + 2 : ℕ) : ℝ) hb2
          (fun x => by push_cast; linarith [hrat_le x])
          (fun g hg hvg => husc_rat g ((k + 2 : ℕ) : ℝ) hg fun x hx => ?_)
        have hgx := hvg x
        dsimp only at hgx
        rw [hrat_val x hx] at hgx
        push_cast at hgx ⊢
        linarith
    have hlim := halim ω Ordinal.isSuccLimit_omega0 le_rfl
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (a ω x₀)
    have hle : a ((N + 1 : ℕ) : Ordinal.{0}) x₀ ≤ a ω x₀ :=
      hlim.1.2 ((N + 1 : ℕ) : Ordinal.{0})
        (by rw [Nat.cast_succ]; exact lt_of_le_of_lt zero_le (Order.lt_succ_of_le le_rfl))
        (Ordinal.natCast_lt_omega0 (N + 1)) x₀
    rw [han N] at hle
    push_cast at hle
    linarith
