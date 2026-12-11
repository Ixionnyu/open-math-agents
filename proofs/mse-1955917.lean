import OMAStatements.S_mse_1955917

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/694fff9c979c91f4c43591c9991f8e21d3575128/proofs/mse-1955917.lean

open Real

-- The normalization and cyclic reduction follow the Math Stack Exchange answer
-- at https://math.stackexchange.com/a/5141397. The first Lean proof is by MMexicann in PR #35200.
-- The scalar estimate below uses the cubic Taylor bound noted on the original team board.

namespace OMA.Mse1955917

private lemma scalarShape (L : ℝ) (hL : 0 < L) :
    (L-(1-exp (-L)))*(1+exp (-L)*L) ≤ (1-exp (-L))*L := by
  have cubic := sum_le_exp_of_nonneg hL.le 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at cubic
  have inv : exp (-L) ≤ 1 - L/2 + L^2/6 := by
    rw [exp_neg]
    apply (inv_le_iff_one_le_mul₀ (exp_pos L)).mpr
    have hq : 0 ≤ 1 - L/2 + L^2/6 := by nlinarith [sq_nonneg (L-1.5)]
    nlinarith only [mul_le_mul_of_nonneg_right (add_one_le_exp L) hq,
      mul_nonneg hL.le (sq_nonneg (L-1)), hL]
  have hexp : 1+L^2+L*exp (-L) ≤ exp L := by
    linarith only [cubic,mul_le_mul_of_nonneg_left inv hL.le]
  have hp := mul_le_mul_of_nonneg_left hexp (exp_pos (-L)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hp
  nlinarith only [hp]

private lemma twiceMulLogLeSqSubOne (c : ℝ) (hc : 1 ≤ c) :
    2 * (c * log c) ≤ c ^ 2 - 1 := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have h := self_le_sinh_iff.mpr (log_nonneg hc)
  rw [sinh_log hc'] at h
  have hm := mul_le_mul_of_nonneg_left h hc'.le
  have hi : c * c⁻¹ = 1 := mul_inv_cancel₀ hc'.ne'
  nlinarith only [hm, hi]

private lemma pairBound
    (x c t : ℝ) (hx : 0 < x) (hc : 0 < c) (ht : 0 < t) (htx : t ≤ 2 * x)
    (h : c * log c + t * log x = 0) :
    (x - 1) * (c + t - 1) ≤ t * log x := by
  by_cases hbig : 1 ≤ x
  · have hlog : x - 1 - log x ≤ (x - 1) * log x := by
      nlinarith only [self_sub_one_le_mul_log hx.le]
    have htlog := mul_le_mul_of_nonneg_left hlog ht.le
    have hclog := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log hc.le)
      (sub_nonneg.mpr hbig)
    have hmul := congrArg (fun v : ℝ => (x - 1) * v) h
    nlinarith only [htlog, hclog, hmul]
  · have hsmall : x < 1 := lt_of_not_ge hbig
    let L := -log x
    have hL : 0 < L := neg_pos.mpr (log_neg hx hsmall)
    have hxL : exp (-L) = x := by
      simpa only [L, neg_neg] using exp_log hx
    have htLc : t * L = c * log c := by
      dsimp [L]
      linarith [h]
    have hclog : 0 < log c := by
      by_contra! hnot
      have hnon := mul_nonpos_of_nonneg_of_nonpos hc.le hnot
      linarith [mul_pos ht hL]
    have hc1 : 1 < c := (log_pos_iff hc.le).mp hclog
    have hclimit : c - 1 ≤ 2 * x * L := calc
      c - 1 ≤ c * log c := self_sub_one_le_mul_log hc.le
      _ = t * L := htLc.symm
      _ ≤ 2 * x * L := mul_le_mul_of_nonneg_right htx hL.le
    have htbound : t * L ≤ (c - 1) * (1 + x * L) := by
      have h := mul_le_mul_of_nonneg_left (show (c-1)/2 ≤ x*L by linarith only [hclimit])
        (sub_nonneg.mpr hc1.le)
      nlinarith only [htLc, twiceMulLogLeSqSubOne c hc1.le, h]
    have hden : 0 < 1 + x * L := by linarith [mul_nonneg hx.le hL.le]
    have hm := scalarShape L hL
    rw [hxL] at hm
    have hgap : t * (L - (1 - x)) ≤ (1 - x) * (c - 1) := by
      apply (mul_le_mul_iff_of_pos_right hden).mp
      nlinarith only [mul_le_mul_of_nonneg_left hm ht.le,
        mul_le_mul_of_nonneg_left htbound (sub_nonneg.mpr hsmall.le)]
    dsimp [L] at hgap
    nlinarith only [hgap]

-- Compare the original means at their common scale G. The correction
-- term involves only the omitted variable and cancels in the cyclic sum.
private theorem pair_step {a b c G : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hg : 0 < G) (h : a*log a + b*log b + c*log c = (a+b+c)*log G) :
    ((a^a * b^b)^(1/(a+b)) - G) * (a+b+c-G) ≤ -G*c*log (c/G) := by
  let M := (a^a * b^b)^(1/(a+b))
  have hm : 0 < M := by unfold M; positivity
  have hl : (a+b)*log M = a*log a + b*log b := by
    unfold M
    have ha' := rpow_pos_of_pos ha a
    have hb' := rpow_pos_of_pos hb b
    rw [log_rpow (mul_pos ha' hb'),log_mul ha'.ne' hb'.ne',log_rpow ha,log_rpow hb]
    field_simp
  have lower (x : ℝ) (hx : 0 < x) : x - M ≤ x*(log x - log M) := by
    have hx' := self_sub_one_le_mul_log (div_pos hx hm).le
    rw [log_div hx.ne' hm.ne'] at hx'
    field_simp at hx'
    linarith
  have hm2 : (a+b)/G ≤ 2*(M/G) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [lower a ha, lower b hb]) hg.le
  have hs : c/G * log (c/G) + (a+b)/G * log (M/G) = 0 := by
    rw [log_div hc.ne' hg.ne', log_div hm.ne' hg.ne']
    field_simp
    linarith
  have H := pairBound _ _ _ (div_pos hm hg) (div_pos hc hg)
    (div_pos (add_pos ha hb) hg) hm2 hs
  rw [← neg_eq_of_add_eq_zero_right hs] at H
  field_simp at H
  change (M-G)*(a+b+c-G) ≤ _
  linarith

end OMA.Mse1955917

open OMA.Mse1955917 in
theorem OMA.solution : type_of% @OMA.S_mse_1955917.main := by
  intro a b c ha hb hc
  let G := (a^a * b^b * c^c)^(1/(a+b+c))
  have hg : 0 < G := by unfold G; positivity
  have h : a*log a + b*log b + c*log c = (a+b+c)*log G := by
    unfold G
    have A := rpow_pos_of_pos ha a
    have B := rpow_pos_of_pos hb b
    have C := rpow_pos_of_pos hc c
    rw [log_rpow (mul_pos (mul_pos A B) C), log_mul (mul_pos A B).ne' C.ne',
      log_mul A.ne' B.ne', log_rpow ha, log_rpow hb, log_rpow hc]
    field_simp
  have pos : 0 < a+b+c-G := by
    by_contra! hle
    have small (x : ℝ) (hx : 0 < x) (h : x < G) := mul_lt_mul_of_pos_left (log_lt_log hx h) hx
    linarith [small a ha (by linarith),small b hb (by linarith),small c hc (by linarith)]
  have ab := pair_step ha hb hc hg h
  have bc := pair_step hb hc ha hg (by linarith)
  have ca := pair_step hc ha hb hg (by linarith)
  rw [log_div hc.ne' hg.ne'] at ab
  rw [log_div ha.ne' hg.ne'] at bc
  rw [log_div hb.ne' hg.ne'] at ca
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ pos
  nlinarith only [ab,bc,ca,congrArg (fun x => G*x) h]
