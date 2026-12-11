import OMAStatements.S_mo_218348

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/6a74eeee20b71ca60c938426c75a903662d952b0/proofs/mo-218348.lean

open Polynomial OMA.S_mo_218348

-- Use a finite least-exponent test for the order. The fold updates a
-- coefficient vector by multiplying the polynomial by one linear factor.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218348.main) := by
  intro h
  let L : List (ZMod 67) := [4,10,16,17,19,21,23,26,33,35,36,39,47,49,54,55,56,60,65]
  let A := (6 :: L).toFinset
  have test : ∀ a : ZMod 67, a ∈ A ↔
      a ^ 33 = 1 ∧ ∀ k : Fin 33, 0 < k.val → a ^ k.val ≠ 1 := by decide +kernel
  have ord (a : ZMod 67) : a ∈ A ↔ orderOf a = 33 := by
    rw [test, orderOf_eq_iff (by decide : 0 < 33)]
    exact and_congr_right fun _ => ⟨fun f k hk => f ⟨k, hk⟩, fun f k => f k k.isLt⟩
  apply h 67 33 (by decide) (by decide) (by decide) A ord (by decide) 6 (by decide) 13 (by decide)
  let c (l : List (ZMod 67)) := l.foldr
    (fun b (f : ℕ → ZMod 67) i => (match i with | 0 => 0 | k + 1 => f k) - f i * b)
    (fun i => if i = 0 then 1 else 0)
  have coeff (l : List (ZMod 67)) (i : ℕ) :
      ((l.map fun b => X - C b).prod).coeff i = c l i := by
    induction l generalizing i with
    | nil => simp [c, coeff_one]
    | cons b l ih =>
      rw [List.map_cons, List.prod_cons, mul_comm, mul_sub]
      cases i <;> simp [c, ih, coeff_sub, coeff_mul_C]
  unfold partialOrderFactor
  rw [show A.erase 6 = L.toFinset by decide, List.prod_toFinset _ (by decide : L.Nodup), coeff]
  decide +kernel
