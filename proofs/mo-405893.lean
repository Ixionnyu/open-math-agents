import OMAStatements.S_mo_405893
import Mathlib

/- The witness and the fundamental-unit method go back to @marcusbuffett, PR #77310.
Earlier orbit proof at
https://github.com/lefttosolve2/open-math-agents/blob/823c119b334d39c521ba9383ccf6c8c97cb6f1af/proofs/mo-405893.lean
Use (2 + √3)^5 = 362 + 209√3 ≡ 1 mod 19 to jump five places.
The congruence of the proposed lift also fixes the sign of its norm. -/

open Pell

private abbrev e : Solution₁ 3 := Solution₁.mk 2 1 (by norm_num)

private lemma orbit (n : ℕ) : ¬19 ∣ (e^n).x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 5
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ n)
    specialize ih k (by omega)
    rw [pow_add, Solution₁.x_mul, show (e^5).x = 362 by decide,
        show (e^5).y = 209 by decide]
    omega

private lemma all_powers (n : ℤ) : ¬19 ∣ (e^n).x := by
  cases n with
  | ofNat m => simpa using orbit m
  | negSucc m =>
    rw [zpow_negSucc, Solution₁.x_inv]
    exact orbit (m+1)

theorem OMA.solution : type_of% @OMA.S_mo_405893.main := by
  intro h
  obtain ⟨u,c,hc⟩ := h ⟨0,5⟩ (by norm_num [Zsqrtd.norm_def, Int.ModEq])
  have hr := congrArg Zsqrtd.re hc
  have hi := congrArg Zsqrtd.im hc
  norm_num at hr hi
  have norm : (u : ℤ√3).norm = 1 := by
    rcases Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit _).mp u.isUnit) with ok|bad
    · exact ok
    rw [Zsqrtd.norm_def] at bad
    have ex : (u : ℤ√3).re = -19*c.re := by omega
    have ey : (u : ℤ√3).im = 5-19*c.im := by omega
    rw [ex,ey] at bad
    ring_nf at bad
    omega
  have fund : IsFundamental e := by
    refine ⟨by simp [e], by simp [e], fun {b} hb => ?_⟩
    simp only [e, Solution₁.x_mk]
    omega
  let v : Solution₁ 3 := ⟨u, Unitary.mem_iff_self_mul_star.mpr (by
    rw [← Zsqrtd.norm_eq_mul_conj, norm]; rfl)⟩
  have hd : 19 ∣ v.x := show 19 ∣ (u : ℤ√3).re by omega
  obtain ⟨n, hn | hn⟩ := fund.eq_zpow_or_neg_zpow v <;>
    exact all_powers n (by simpa [hn] using hd)
