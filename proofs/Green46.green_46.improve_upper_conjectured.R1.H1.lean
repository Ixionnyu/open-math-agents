import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1
import Mathlib

/-! A diagonal bound for Green 46. The earlier threshold argument on main
can use the original thresholds directly. See the parent by @dogaozden. -/
open Filter

theorem OMA.solution : OMA.R_Green46_green_46_improve_upper_conjectured_R1.H1 := by
  intro h
  choose T hT using h
  -- Use the largest index whose own threshold is met, without sorting the thresholds.
  let K (n : ℕ) := Nat.findGreatest (fun k => T k ≤ n) n
  have ht : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (T k)] with n a b
    exact Nat.le_findGreatest (P := fun i => T i ≤ n) a b
  refine ⟨fun n => 1 / ((K n : ℝ) + 1), ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
  · rw [Asymptotics.isLittleO_one_iff]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  filter_upwards [eventually_ge_atTop (T 0)] with n hn
  rw [Real.norm_of_nonneg (show 0 ≤ Green46.maxY n from Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
  exact hT (K n) n (Nat.findGreatest_spec (P := fun k => T k ≤ n) (Nat.zero_le _) hn)
