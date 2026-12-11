import OMAStatements.S_mo_490164
import Mathlib

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-490164.lean

open OMA.S_mo_490164

private theorem nz (a b c : ℂ) (h : (a,b,c) ≠ (0 : V)) :
    (starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b + (starRingEnd ℂ) c * c ≠ 0 := by
  intro e
  have p := congrArg Complex.re e
  simp at p
  apply h
  apply Prod.ext <;> try apply Prod.ext
  all_goals apply Complex.ext <;> simp <;>
    nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im,
      sq_nonneg c.re, sq_nonneg c.im]

theorem OMA.solution : type_of% @OMA.S_mo_490164.main := by
  intro x hx
  let n := w2 (c x) x
  have hn : n ≠ 0 := nz x.1 x.2.1 x.2.2 hx
  -- Invert the gauge-fixed map on compatible pairs by the vector triple product.
  let recover (a : ℂ) (z : V) := n⁻¹ • (w0 x a - w1 (c x) z)
  have left (y : V) : recover (w2 (c x) y) (w1 x y) = y := by
    apply Prod.ext <;> try apply Prod.ext
    all_goals simp [recover, w0, w1, w2]; field_simp [hn]; dsimp [n, w2]; ring
  have zero (a : ℂ) : w1 x (w0 x a) = 0 := by
    simp [w0, w1]; constructor <;> [ring; constructor <;> ring]
  have compat (y : V) : w2 x (w1 x y) = 0 := by simp [w2, w1]; ring
  have onto : Function.Surjective (w2 x) := by
    intro a
    refine ⟨w0 (c x) (a / n), ?_⟩
    simp [w0, w2]; field_simp [hn]; dsimp [n, w2]; ring
  refine ⟨?_, ?_, onto, ?_, ?_⟩
  · intro a b h
    apply mul_left_cancel₀ hn
    have e (u : ℂ) : n * u = w2 (c x) (w0 x u) := by simp [n, w2, w0]; ring
    rw [e, e, h]
  · intro y
    constructor
    · intro hy
      refine ⟨w2 (c x) y / n, ?_⟩
      conv_rhs => rw [← left y, hy]
      simp [recover, w0, w1, div_eq_mul_inv, mul_comm, mul_left_comm]
    · rintro ⟨a, rfl⟩
      exact zero a
  · intro a z
    constructor
    · intro h
      refine ⟨recover a z, ⟨?_, ?_⟩, ?_⟩
      · simp [w2, recover, w0, w1]; field_simp [hn]; dsimp [n, w2]; ring
      · dsimp [w2] at h
        apply Prod.ext <;> try apply Prod.ext
        all_goals simp [w1, recover, w0]; field_simp [hn]; dsimp [n, w2]
        · linear_combination -(c x).1 * h
        · linear_combination -(c x).2.1 * h
        · linear_combination -(c x).2.2 * h
      · rintro y ⟨rfl, rfl⟩
        exact (left y).symm
    · rintro ⟨y, ⟨_, rfl⟩, _⟩
      exact compat y
  · intro hs
    obtain ⟨z, hz⟩ := onto 1
    obtain ⟨y, hy⟩ := hs (0, z)
    rw [← show w1 x y = z from congrArg Prod.snd hy, compat] at hz
    exact zero_ne_one hz
