import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1
import Mathlib

/-!
For large binary exponent the factor five on the right of the unitary
perfect number equation comes from a unique square r². A finite Euler
product certificate bounds r, eliminates the residue two modulo four
for the binary exponent, and leaves 96 possibilities for r. It suffices
to bound the support separately for each fixed r.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R2
open Finset Real
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2 (ucnt1052_formula ucnt1052_card_le)

/-- The 14 possible small primes. Each prime may have its own bound. -/
def H1 : Prop :=
  ∀ r ∈ ([17,23,37,47,53,67,73,83,97,103,113,127,137,163] : List ℕ), ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24≤n.factorization 2 →
    4∣n.factorization 2 →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ) →
    n.factorization r = 2 →
    (∀ q ∈ n.primeFactors, 5 ∣ 1+q^n.factorization q → q = r) →
    n.factorization 11=2 → 61^2∣n →
    (∃ p ∈ n.primeFactors.erase 2, 19≤p ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      p%3=1 ∧ (p%11=10 ∨ 5∣n.factorization p) ∧ 11∣1+p^n.factorization p) →
    (∃ p ∈ n.primeFactors.erase 2, p≠11 ∧ p≠61 ∧ 2≤n.factorization p ∧
      ¬4∣n.factorization p ∧ 61∣1+p^n.factorization p) →
    (∀ q ∈ n.primeFactors, q∉({3,5,7,13}:Finset ℕ) →
      ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q) →
    (64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),(1+1/(p:ℚ)^n.factorization p)) =
        65*(2:ℚ)^n.factorization 2) →
    (n.primeFactors \ ({2,3,5,7,11,13,61}:Finset ℕ)).card≤K

/-- The other 82 possibilities also require three additional exact squares. -/
def H2 : Prop :=
  ∀ r ∈ ([167,173,197,223,227,233,263,277,283,313,337,347,353,367,373,
    383,397,433,467,487,503,523,547,587,613,617,647,653,673,677,
    683,727,773,787,797,823,877,883,937,947,953,977,997,1013,1033,
    1063,1103,1117,1153,1163,1187,1213,1223,1237,1277,1283,1297,1303,1327,1367,
    1423,1427,1447,1453,1483,1523,1553,1567,1597,1613,1627,1637,1663,1667,1697,
    1733,1753,1777,1783,1787,1823,1847] : List ℕ), ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24≤n.factorization 2 →
    4∣n.factorization 2 →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ) →
    n.factorization r = 2 →
    (∀ q ∈ n.primeFactors, 5 ∣ 1+q^n.factorization q → q = r) →
    n.factorization 29=2 → n.factorization 31=2 → n.factorization 41=2 →
    n.factorization 11=2 → 61^2∣n →
    (∃ p ∈ n.primeFactors.erase 2, 19≤p ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      p%3=1 ∧ (p%11=10 ∨ 5∣n.factorization p) ∧ 11∣1+p^n.factorization p) →
    (∃ p ∈ n.primeFactors.erase 2, p≠11 ∧ p≠61 ∧ 2≤n.factorization p ∧
      ¬4∣n.factorization p ∧ 61∣1+p^n.factorization p) →
    (∀ q ∈ n.primeFactors, q∉({3,5,7,13}:Finset ℕ) →
      ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q) →
    (64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),(1+1/(p:ℚ)^n.factorization p)) =
        65*(2:ℚ)^n.factorization 2) →
    (n.primeFactors \ ({2,3,5,7,11,13,61}:Finset ℕ)).card≤K

section Estimates

-- The two elementary multiplicity lemmas come from the earlier reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fb5a90d60bdf8567941b985e519e794c4d5e08a9/reductions/Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.lean (via LTS Wiki)
theorem simple_collision {n r p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hs : n.factorization r = 1)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hd : p ≠ q)
    (d1 : r ∣ 1+p^n.factorization p) (d2 : r ∣ 1+q^n.factorization q) : False := by
  let f := fun v => 1+v^n.factorization v
  have div : r^2 ∣ ∏ v ∈ n.primeFactors, f v := by
    rw [← mul_prod_erase _ f hp, ← mul_prod_erase _ f (mem_erase.mpr ⟨Ne.symm hd,hq⟩)]
    obtain ⟨a,ha⟩ : r ∣ f p := d1
    obtain ⟨b,hb⟩ : r ∣ f q := d2
    refine ⟨a*b*(((n.primeFactors.erase p).erase q).prod f),?_⟩
    rw [ha,hb]
    ring
  rw [show (∏ v ∈ n.primeFactors, f v) = 2*n from ucnt1052_formula n hn] at div
  have exp := (hr.pow_dvd_iff_le_factorization (by have := hn.2; positivity : 2*n≠0)).mp div
  have nd : ¬r ∣ 2 := fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
  rw [Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd, hs] at exp
  omega

theorem mem_pf_of_pos {n p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]


-- Euler product proof reused, and oddBound sharpened, from the sibling reduction
-- https://github.com/lefttosolve2/open-math-agents/blob/fb5a90d60bdf8567941b985e519e794c4d5e08a9/reductions/Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.lean
private theorem euler : HasProd (fun p : Nat.Primes => (1:ℝ) + 1/(p:ℝ)^2) (15 / Real.pi^2) := by
  have h2 := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have h4 := riemannZeta_eulerProduct_hasProd (s := 4) (by norm_num)
  rw [riemannZeta_two] at h2
  rw [riemannZeta_four] at h4
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have C := h2.div₀ h4 (div_ne_zero (pow_ne_zero _ hpi) (by norm_num))
  have localEq (p : Nat.Primes) :
      (1-(p:ℂ)^(-(2:ℂ)))⁻¹ / (1-(p:ℂ)^(-(4:ℂ)))⁻¹ =
      (((1:ℝ)+1/(p:ℝ)^2 : ℝ):ℂ) := by
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    have hp' : (1:ℝ) < (p:ℝ)^2 := by
      have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.2.two_le
      nlinarith
    have hn : ((p:ℂ)^2-1) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hp'.ne')
    rw [Complex.cpow_neg, Complex.cpow_neg]
    push_cast
    norm_num [Complex.cpow_ofNat]
    field_simp [hn, hp]
    ring
  have valEq : (Real.pi:ℂ)^2/6 / ((Real.pi:ℂ)^4/90) = ((15 / Real.pi^2 : ℝ):ℂ) := by
    push_cast
    field_simp
    ring
  simp_rw [localEq] at C
  rw [valEq] at C
  have C' := C
  change Filter.Tendsto _ _ _ at C' ⊢
  have H := (Complex.continuous_re.tendsto _).comp C'
  simpa only [Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using H

private theorem preciseOddBound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ S, (1+1/(p:ℚ)^2) < (121585421:ℚ)/100000000 := by
  let P := (insert 2 S).subtype Nat.Prime
  have ha : (∏ p ∈ P, ((1:ℝ)+1/(p:ℝ)^2)) ≤ 15/Real.pi^2 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds euler
    filter_upwards [Filter.eventually_ge_atTop P] with T hT
    exact Finset.prod_le_prod_of_subset_of_one_le hT (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have eq : (∏ p ∈ P, (1+1/(p:ℝ)^2)) =
      ∏ p ∈ insert 2 S, (1+1/(p:ℝ)^2) := by
    apply Finset.prod_subtype_of_mem (fun p : ℕ => (1:ℝ)+1/(p:ℝ)^2)
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact (hS p h).1
  rw [eq, Finset.prod_insert (by intro h; exact (hS 2 h).2 rfl)] at ha
  have hp := Real.pi_gt_d20
  have hp2 : (3.14159265358979323846 : ℝ)^2 < Real.pi^2 := by nlinarith [sq_nonneg (Real.pi-3.14159265358979323846)]
  have hb : 15 / Real.pi^2 < (5/4:ℝ)*(121585421/100000000) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hz := ha.trans_lt hb
  norm_num at hz
  apply Rat.cast_lt (K := ℝ) |>.mp
  push_cast
  linarith




/- Replace the Euler square factors at an increasing list of exceptional
primes by the upper bounds allowed by the actual exponents. The certificate
uses only natural numbers, to avoid reducing a long product of rationals. -/
set_option maxHeartbeats 1500000 in
private lemma sieve_false {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {c : ℕ} (hc : 0 < c)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) =
      ({3,5,7,13} : Finset ℕ))
    (balance : 64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),
        (1+1/(p:ℚ)^n.factorization p)) = 65*(2:ℚ)^n.factorization 2)
    {m : ℕ} (hm : m ≤ 2 ^ n.factorization 2) (L : List ℕ) (d : ℕ → ℕ)
    (sorted : L.IsChain (· < ·))
    (good : ∀ p ∈ L, p.Prime ∧ 17 ≤ p ∧ 2 ≤ d p ∧
       (p ∈ n.primeFactors → d p ≤ n.factorization p ∨
         (c ≤ p ∧ 5 ∣ 1+p^n.factorization p)))
    (check : (c^2+1)*121585421*64*(m+1)*9*25*49*169*(L.map (fun p => p^d p + 1)).prod <
      c^2*65*m*10*26*50*170*100000000*(L.map (fun p => (p^2+1)*p^(d p-2))).prod) : False := by
  let C : Finset ℕ := {3,5,7,13}
  let T := (n.primeFactors.erase 2) \ C
  let D := L.toFinset
  let U := T ∪ D
  let a (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  let b (p : ℕ) := 1+1/(p:ℚ)^2
  let s (p : ℕ) := p^d p + 1
  let t (p : ℕ) := (p^2+1)*p^(d p-2)
  have gen {p} (hp : p ∈ T) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ C ∧ 2 ≤ n.factorization p := by
    obtain ⟨h,ne⟩ := mem_sdiff.mp hp
    have ep : 0 < n.factorization p := by
      rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
      exact mem_of_mem_erase h
    have no : n.factorization p ≠ 1 := by
      intro he
      apply ne
      change p ∈ ({3,5,7,13} : Finset ℕ)
      rw [← support]
      exact mem_filter.mpr ⟨h,he⟩
    exact ⟨mem_of_mem_erase h,ne_of_mem_erase h,ne,by omega⟩
  have data {p} (hp : p ∈ U) : p.Prime ∧ p ≠ 2 ∧ p ∉ C := by
    rcases mem_union.mp hp with h|h
    · exact ⟨Nat.prime_of_mem_primeFactors (gen h).1,(gen h).2.1,(gen h).2.2.1⟩
    · obtain ⟨pr,hp',_⟩ := good p (List.mem_toFinset.mp h)
      exact ⟨pr,by omega,by simp [C]; omega⟩
  have eu := preciseOddBound (U ∪ C) (by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact ⟨(data h).1,(data h).2.1⟩
    · simp [C] at h
      rcases h with rfl|rfl|rfl|rfl <;> decide)
  rw [prod_union (disjoint_left.mpr fun _ h => (data h).2.2)] at eu
  have cm : (∏ p ∈ C, b p) = (10*26*50*170 : ℚ)/(9*25*49*169) := by
    dsimp only [b,C]
    decide +kernel
  change (∏ p ∈ U, b p)*(∏ p ∈ C,b p) < _ at eu
  rw [cm] at eu
  have mono {p k : ℕ} (pr : p.Prime) (hk : k ≤ n.factorization p) :
      a p ≤ 1 + 1/(p:ℚ)^k := by
    have h : 1 ≤ (p:ℚ) := by exact_mod_cast pr.one_le
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h hk)) 1
  -- At most one component outside the short interval can supply 5.
  -- Its factor increases the bound by at most 1 + 1/c².
  let B := T.filter (fun p => c ≤ p ∧ 5 ∣ 1+p^n.factorization p)
  let K : ℚ := ((c:ℚ)^2+1) / (c:ℚ)^2
  have hc' : (0:ℚ) < c := by exact_mod_cast hc
  have oneK : 1 ≤ K := by
    dsimp only [K]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have bc : B.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p hp q hq
    by_contra ne
    obtain ⟨tp,_,dp⟩ := mem_filter.mp hp
    obtain ⟨tq,_,dq⟩ := mem_filter.mp hq
    have e5 : n.factorization 5 = 1 := by
      have m : 5 ∈ ({3,5,7,13} : Finset ℕ) := by decide
      rw [← support] at m
      exact (mem_filter.mp m).2
    exact simple_collision hn (by decide) (by decide) e5 (gen tp).1 (gen tq).1 ne dp dq
  have point (p : ℕ) (hp : p ∈ U) :
       (if p ∈ T then a p else 1) * (if p ∈ D then (t p : ℚ) else 1) ≤
       b p * (if p ∈ D then (s p : ℚ) else 1) * (if p ∈ B then K else 1) := by
    have pr := (data hp).1
    have pos : (0:ℚ) < p := by exact_mod_cast pr.pos
    have mult : 1 ≤ (if p ∈ B then K else (1:ℚ)) := by split_ifs <;> first | exact oneK | exact le_rfl
    by_cases h : p ∈ D
    · rw [if_pos h,if_pos h]
      obtain ⟨_,_,hd,he⟩ := good p (List.mem_toFinset.mp h)
      have le : (if p ∈ T then a p else 1) ≤
          (1 + 1/(p:ℚ)^d p)*(if p ∈ B then K else 1) := by
        by_cases hT : p ∈ T
        · rw [if_pos hT]
          rcases he (gen hT).1 with gt | bad
          · exact (mono pr gt).trans (le_mul_of_one_le_right (by positivity) mult)
          · have bmem : p ∈ B := mem_filter.mpr ⟨hT,bad⟩
            rw [if_pos bmem]
            have kp : (c:ℚ) ≤ p := by exact_mod_cast bad.1
            refine (mono pr (gen hT).2.2.2).trans (le_trans ?_
              (le_mul_of_one_le_left (zero_le_one.trans oneK)
                (le_add_of_nonneg_right (by positivity))))
            have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ)<(c:ℚ)^2)
              (pow_le_pow_left₀ (hc'.le) kp 2)
            dsimp only [K]
            rw [add_div,div_self (by positivity : (c:ℚ)^2 ≠ 0)]
            exact add_le_add_right hh _
        · rw [if_neg hT]
          exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) mult
      apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (t p:ℚ))).trans
      rw [mul_right_comm _ (if p ∈ B then K else 1)]
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans mult)
      apply le_of_eq
      dsimp only [s,t,b]
      push_cast
      have ep : (p:ℚ)^d p = (p:ℚ)^(d p-2) * (p:ℚ)^2 := by rw [← pow_add, Nat.sub_add_cancel hd]
      rw [ep]
      field_simp
    · rw [if_neg h,if_neg h,mul_one,mul_one]
      have hT := (mem_union.mp hp).resolve_right h
      rw [if_pos hT]
      exact (mono pr (gen hT).2.2.2).trans (le_mul_of_one_le_right (by positivity) mult)
  have mask {S : Finset ℕ} (h : S ⊆ U) (f : ℕ → ℚ) :
      (∏ p ∈ U, if p ∈ S then f p else 1) = ∏ p ∈ S, f p := by
    rw [← prod_filter]
    congr 1
    ext p
    exact ⟨fun x => (mem_filter.mp x).2,fun x => mem_filter.mpr ⟨h x,x⟩⟩
  have all := prod_le_prod (fun p _ => by dsimp [a]; split_ifs <;> positivity) point
  have tn : T ⊆ U := subset_union_left
  have dn : D ⊆ U := subset_union_right
  have bn : B ⊆ U := (filter_subset _ _).trans tn
  simp only [prod_mul_distrib, mask tn, mask dn, mask bn, prod_const] at all
  have coff : K^B.card ≤ K := (pow_le_pow_right₀ oneK bc).trans_eq (pow_one K)
  have finer := all.trans (mul_le_mul_of_nonneg_left coff (by
    exact mul_nonneg (prod_nonneg fun p _ => by dsimp [b]; positivity)
      (prod_nonneg fun p _ => by positivity)))
  have sum : 65*(m:ℚ) ≤ 64*((m:ℚ)+1)*(∏ p ∈ T,a p) := by
    have le : (m:ℚ) ≤ 2^n.factorization 2 := by exact_mod_cast hm
    change 64*(2^n.factorization 2+1)*(∏ p ∈ T,a p) = 65*(2:ℚ)^n.factorization 2 at balance
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<2^n.factorization 2+1 by positivity)
    nlinarith only [congrArg (fun z : ℚ => ((m:ℚ)+1)*z) balance,le]
  have lt := mul_le_mul_of_nonneg_right sum
    (show (0:ℚ) ≤ ∏ p ∈ D,(t p:ℚ) by exact Finset.prod_nonneg fun _ _ => by positivity)
  rw [mul_assoc (64*_)] at lt
  have up := lt.trans (mul_le_mul_of_nonneg_left finer (by positivity))
  let N := (L.map s).prod
  let M := (L.map t).prod
  have ne : (∏ p ∈ D, (s p:ℚ)) = N := by
    unfold D N
    rw [← List.prod_toFinset s sorted.pairwise.nodup,Nat.cast_prod]
  have me : (∏ p ∈ D, (t p:ℚ)) = M := by
    unfold D M
    rw [← List.prod_toFinset t sorted.pairwise.nodup,Nat.cast_prod]
  rw [ne,me] at up
  have chk : ((c:ℚ)^2+1)*121585421*64*(m+1)*9*25*49*169*N <
      (c:ℚ)^2*65*m*10*26*50*170*100000000*(M:ℚ) := by exact_mod_cast check
  dsimp only [K] at up
  rw [←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity)] at up
  nlinarith only [chk, up, mul_le_mul_of_nonneg_right eu.le
    (show (0:ℚ) ≤ ((m:ℚ)+1)*N*((c:ℚ)^2+1) by positivity)]


private lemma prime_by_sieve {p : ℕ} (_h : 17 ≤ p)
    (test : if p ≤ 173 then p.Prime else p < 30000 ∧ Nat.gcd p 166589903787325219380851695350896256250980509594874862046961683989710 = 1) :
    p.Prime := by
  split_ifs at test with small
  · exact test
  obtain ⟨le,cop⟩ := test
  by_contra no
  have sq := Nat.minFac_sq_le_self (by omega : 0 < p) no
  have lt : p.minFac < 174 := by
    by_contra! contra
    nlinarith
  have prim := Nat.minFac_prime (by omega : p ≠ 1)
  have cert : ∀ q : Fin 174, q.val.Prime → q.val ∣ 166589903787325219380851695350896256250980509594874862046961683989710 := by
    decide +kernel
  have := Nat.dvd_gcd (Nat.minFac_dvd p) (cert ⟨p.minFac,lt⟩ prim)
  rw [cop] at this
  exact prim.not_dvd_one this

/-- The factor 41² + 1 already uses both available copies of 29. -/
private lemma square_collision {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h29 : n.factorization 29 = 2) (h41 : n.factorization 41 = 2)
    (hp : p ∈ n.primeFactors) (ne : p ≠ 41)
    (d : 29 ∣ 1+p^n.factorization p) : False := by
  have pr : Nat.Prime 29 := by decide
  let f := fun v => 1+v^n.factorization v
  have h41' : 41 ∈ n.primeFactors := mem_pf_of_pos (by omega)
  have div : 29^3 ∣ ∏ v ∈ n.primeFactors, f v := by
    rw [← mul_prod_erase _ f hp, ← mul_prod_erase _ f (mem_erase.mpr ⟨Ne.symm ne,h41'⟩)]
    obtain ⟨a,ha⟩ : 29 ∣ f p := d
    have d41 : f 41 = 29^2*2 := by dsimp [f]; rw [h41]; decide
    refine ⟨a*2*(((n.primeFactors.erase p).erase 41).prod f),?_⟩
    rw [ha,d41]
    ring
  rw [show (∏ v ∈ n.primeFactors, f v) = 2*n from ucnt1052_formula n hn] at div
  have exp := (pr.pow_dvd_iff_le_factorization (by have := hn.2; positivity : 2*n≠0)).mp div
  rw [Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬29 ∣ 2), h29] at exp
  omega

private lemma two_le_outside {n : ℕ}
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) =
      ({3,5,7,13} : Finset ℕ))
    {p : ℕ} (h : 17 ≤ p) (hp : p ∈ n.primeFactors) : 2 ≤ n.factorization p := by
  have ep : 0 < n.factorization p := by
    rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
  have no : n.factorization p ≠ 1 := by
    intro he
    have mem : p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,hp⟩,he⟩
    rw [support] at mem
    simp at mem
    omega
  omega

/- Absence of one of these three squares already contradicts the Euler bound
after a short sieve. Simple 3 and 7 exclude certain cubic components. -/
set_option maxHeartbeats 1500000 in
private lemma force_start {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) =
      ({3,5,7,13} : Finset ℕ))
    (balance : 64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),
        (1+1/(p:ℚ)^n.factorization p)) = 65*(2:ℚ)^n.factorization 2)
    (hm : 14 ≤ n.factorization 2)
    (ex : ∀ p ∈ n.primeFactors, 17 ≤ p →
       ¬ 3 ∣ 1+p^n.factorization p ∧ (p < 166 → n.factorization p = 2 → ¬ 5 ∣ 1+p^2) ∧
       ¬ 7 ∣ 1+p^n.factorization p)
    {x : ℕ} (hx : x = 29 ∨ x = 31 ∨ x = 41) : n.factorization x = 2 := by
  by_contra miss
  let L : List ℕ := [17,23,29,31,37,41,43,47,53,67,73,83,97,103,
       107,113,127,137,157,163,167,173,193,197,223,227,233,257,
       263,277,283,293,307,313,317]
  let d := fun p : ℕ =>
    if 5 ∣ 1+p^2 ∨ p = x then
      if 3 ∣ 1+p^3 ∨ 7 ∣ 1+p^3 then 4 else 3
    else 2
  have hp : L.all (fun p => decide (p.Prime ∧ 17 ≤ p)) = true := by decide +kernel
  refine sieve_false hn (by decide : 0 < 166) support balance (m:=16384)
    (show 2^14 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) hm) L d
    (by decide +kernel) ?_ ?_
  · intro p h
    obtain ⟨pr,ge⟩ := of_decide_eq_true (List.all_eq_true.mp hp _ h)
    refine ⟨pr,ge,by dsimp only [d]; split_ifs <;> decide,?_⟩
    intro mem
    have ep := two_le_outside support ge mem
    obtain ⟨e3,e5,e7⟩ := ex p mem ge
    by_cases large : 166 ≤ p ∧ 5 ∣ 1+p^n.factorization p
    · exact Or.inr large
    left
    have n2 (z : 5 ∣ 1+p^2 ∨ p = x) : n.factorization p ≠ 2 := by
      intro eq
      rcases z with z|rfl
      · by_cases lo : p < 166
        · exact e5 lo eq z
        · exact large ⟨le_of_not_gt lo,by rw [eq]; exact z⟩
      · exact miss eq
    have n3 (z : 3 ∣ 1+p^3 ∨ 7 ∣ 1+p^3) : n.factorization p ≠ 3 := by
      intro eq
      rw [eq] at e3 e7
      exact z.elim e3 e7
    dsimp only [d]
    split_ifs with h2 h3
    · exact show 4 ≤ n.factorization p from by have := n2 h2; have := n3 h3; omega
    · exact show 3 ≤ n.factorization p from by have := n2 h2; omega
    · exact ep
  · rcases hx with rfl|rfl|rfl <;> decide +kernel


/- A strictly increasing list of 1992 candidate prime squares below 30000.
Verify primality past 173 by coprimality with its primorial. Entries where
the cube is also excluded receive the stronger fourth-power bound. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem final_certificate :
    let d := fun p : ℕ => if 3 ∣ 1+p^3 ∨
          7 ∣ 1+p^3 ∨ 13 ∣ 1+p^3 ∨ 29 ∣ 1+p^3 then 4 else 3
    ∃ L : List ℕ, L.IsChain (· < ·) ∧
      L.all (fun p => decide ((if p ≤ 173 then p.Prime else p < 30000 ∧
        Nat.gcd p 166589903787325219380851695350896256250980509594874862046961683989710 = 1) ∧ 17 ≤ p ∧ (5 ∣ 1+p^2 ∨
          (p ≠ 31 ∧ 13 ∣ 1+p^2) ∨ (p ≠ 41 ∧ 29 ∣ 1+p^2)))) = true ∧
      3534401*121585421*64*(4194304+1)*9*25*49*169*(L.map (fun p => p^d p + 1)).prod <
      3534400*65*4194304*10*26*50*170*100000000*(L.map (fun p => (p^2+1)*p^(d p-2))).prod := by
  dsimp only
  refine ⟨[17,23,37,43,47,53,67,73,83,97,103,107,109,113,
       127,137,151,157,163,167,173,191,193,197,223,227,229,233,
       239,257,263,277,281,283,293,307,313,317,331,337,347,353,
       359,367,373,383,389,397,421,433,443,457,463,467,487,499,
       503,523,541,547,557,563,577,587,593,607,613,617,619,643,
       647,653,673,677,683,727,733,743,757,773,787,797,811,823,
       827,829,853,857,863,877,883,887,907,911,937,941,947,953,
       967,977,983,997,1009,1013,1019,1033,1061,1063,1087,1093,1097,1103,
       1117,1123,1153,1163,1187,1193,1201,1213,1217,1223,1237,1259,1277,1279,
       1283,1297,1303,1307,1321,1327,1367,1373,1399,1409,1423,1427,1433,1447,
       1451,1453,1483,1487,1493,1523,1543,1549,1553,1567,1583,1597,1607,1613,
       1627,1637,1657,1663,1667,1669,1693,1697,1699,1721,1723,1733,1747,1753,
       1777,1783,1787,1789,1823,1847,1867,1873,1877,1907,1913,1931,1933,1973,
       1987,1993,1997,2003,2017,2027,2053,2063,2083,2087,2111,2113,2129,2137,
       2143,2153,2179,2203,2207,2213,2221,2237,2243,2267,2273,2287,2293,2297,
       2309,2333,2347,2357,2371,2377,2383,2393,2417,2423,2437,2447,2467,2473,
       2477,2503,2543,2557,2579,2593,2617,2621,2633,2647,2657,2663,2677,2683,
       2687,2693,2699,2707,2713,2753,2767,2777,2797,2801,2803,2833,2837,2843,
       2857,2887,2897,2903,2917,2927,2953,2957,2963,2969,2999,3011,3023,3037,
       3067,3083,3089,3137,3163,3167,3187,3203,3217,3229,3253,3257,3271,3307,
       3313,3323,3343,3347,3359,3373,3407,3413,3433,3457,3463,3467,3517,3527,
       3533,3541,3547,3557,3583,3593,3607,3613,3617,3623,3637,3643,3671,3673,
       3677,3697,3727,3733,3739,3767,3793,3797,3803,3823,3833,3847,3853,3863,
       3877,3907,3917,3923,3931,3943,3947,3967,4003,4007,4013,4019,4027,4051,
       4057,4073,4093,4127,4129,4133,4139,4153,4157,4159,4177,4217,4243,4253,
       4259,4273,4283,4297,4327,4337,4357,4363,4373,4391,4397,4423,4441,4447,
       4451,4457,4463,4483,4493,4507,4513,4517,4519,4523,4547,4567,4583,4597,
       4603,4637,4643,4649,4657,4663,4673,4703,4723,4733,4783,4787,4789,4793,
       4813,4817,4831,4877,4889,4903,4909,4919,4933,4937,4943,4957,4967,4973,
       4987,4993,5003,5023,5039,5077,5087,5101,5107,5113,5147,5153,5167,5179,
       5197,5227,5231,5233,5237,5261,5273,5297,5303,5309,5323,5333,5347,5351,
       5387,5393,5407,5413,5417,5437,5443,5477,5483,5503,5507,5527,5557,5563,
       5569,5573,5623,5647,5653,5657,5683,5689,5693,5701,5717,5737,5741,5743,
       5783,5807,5813,5827,5843,5857,5867,5881,5897,5903,5923,5927,5953,5987,
       6007,6011,6037,6043,6047,6053,6067,6073,6079,6089,6113,6131,6133,6143,
       6163,6173,6197,6203,6217,6247,6257,6263,6271,6277,6287,6317,6323,6337,
       6343,6353,6367,6373,6397,6421,6427,6469,6473,6521,6547,6553,6563,6571,
       6577,6599,6607,6637,6653,6661,6673,6703,6733,6737,6763,6781,6791,6793,
       6803,6823,6827,6833,6857,6863,6869,6883,6907,6911,6917,6947,6967,6977,
       6983,6997,7001,7013,7027,7043,7057,7103,7127,7129,7151,7177,7187,7193,
       7207,7213,7237,7243,7247,7253,7283,7297,7307,7333,7349,7393,7417,7433,
       7457,7477,7487,7499,7507,7517,7523,7537,7547,7561,7573,7577,7583,7603,
       7607,7639,7643,7649,7673,7687,7691,7703,7717,7723,7727,7753,7757,7789,
       7793,7817,7823,7853,7867,7873,7877,7883,7907,7927,7933,7937,7951,7963,
       7993,8017,8039,8053,8081,8087,8093,8117,8123,8147,8161,8167,8219,8221,
       8233,8237,8243,8263,8273,8287,8293,8297,8311,8317,8353,8363,8369,8377,
       8387,8419,8423,8429,8443,8447,8467,8513,8527,8537,8543,8563,8573,8597,
       8623,8627,8647,8663,8677,8689,8693,8707,8713,8731,8737,8741,8747,8753,
       8783,8803,8807,8819,8837,8861,8863,8867,8887,8893,8923,8933,8963,9001,
       9007,9013,9043,9067,9103,9127,9133,9137,9157,9173,9181,9187,9199,9203,
       9209,9227,9239,9257,9277,9283,9293,9323,9337,9343,9377,9391,9397,9403,
       9413,9433,9437,9463,9467,9473,9497,9511,9521,9533,9547,9587,9613,9623,
       9643,9677,9697,9719,9733,9743,9767,9781,9787,9803,9817,9833,9857,9859,
       9883,9887,9901,9907,9923,9967,9973,10007,10037,10067,10093,10103,10133,10163,
       10177,10193,10223,10243,10247,10253,10267,10273,10301,10303,10313,10333,10337,10343,
       10357,10369,10399,10427,10433,10453,10457,10463,10477,10487,10499,10513,10567,10597,
       10607,10613,10627,10631,10639,10657,10663,10667,10687,10691,10723,10733,10753,10771,
       10837,10847,10853,10867,10883,10889,10903,10937,10957,10973,10979,10987,10993,11003,
       11027,11047,11057,11071,11083,11087,11093,11113,11117,11119,11149,11159,11173,11177,
       11197,11213,11243,11257,11273,11279,11287,11317,11351,11353,11383,11393,11423,11437,
       11443,11447,11467,11471,11483,11497,11503,11527,11549,11587,11593,11597,11617,11633,
       11657,11677,11699,11717,11731,11743,11777,11783,11807,11813,11827,11833,11863,11867,
       11887,11897,11903,11923,11927,11933,11939,11953,11981,11987,12007,12037,12043,12073,
       12097,12107,12113,12143,12157,12163,12197,12203,12227,12241,12251,12253,12263,12277,
       12323,12329,12343,12347,12373,12377,12413,12433,12437,12457,12473,12487,12497,12503,
       12511,12517,12527,12547,12553,12569,12577,12583,12589,12613,12637,12641,12647,12653,
       12697,12703,12713,12743,12757,12763,12823,12853,12893,12907,12917,12923,12953,12967,
       12973,12979,12983,13003,13007,13009,13033,13037,13043,13063,13093,13099,13103,13109,
       13127,13147,13151,13163,13177,13183,13187,13217,13229,13241,13267,13291,13297,13313,
       13327,13337,13367,13381,13397,13411,13417,13421,13457,13463,13477,13487,13499,13513,
       13523,13537,13553,13567,13577,13597,13613,13619,13627,13633,13681,13687,13693,13697,
       13723,13729,13757,13759,13763,13807,13873,13877,13879,13883,13903,13907,13913,13931,
       13933,13963,13967,13997,14009,14033,14057,14071,14083,14087,14107,14143,14149,14153,
       14173,14177,14197,14207,14243,14251,14293,14303,14321,14323,14327,14347,14387,14401,
       14407,14423,14437,14447,14461,14503,14533,14537,14543,14557,14563,14591,14593,14627,
       14633,14653,14657,14669,14683,14713,14717,14723,14737,14747,14753,14767,14783,14797,
       14813,14827,14831,14843,14851,14867,14887,14897,14923,14929,14947,14957,14983,15013,
       15017,15053,15073,15077,15083,15101,15107,15121,15137,15173,15187,15193,15217,15227,
       15233,15241,15263,15271,15277,15287,15307,15313,15319,15329,15361,15373,15377,15383,
       15413,15427,15439,15443,15467,15473,15493,15497,15527,15569,15583,15607,15619,15643,
       15647,15667,15683,15727,15733,15737,15761,15767,15773,15787,15797,15803,15817,15823,
       15877,15881,15887,15907,15913,15923,15937,15959,15973,15991,16007,16033,16057,16063,
       16067,16073,16087,16097,16103,16127,16141,16183,16187,16193,16217,16223,16229,16253,
       16267,16273,16333,16339,16349,16363,16411,16417,16427,16433,16447,16453,16477,16487,
       16493,16547,16553,16567,16573,16603,16607,16619,16633,16657,16661,16673,16693,16703,
       16747,16763,16787,16823,16843,16879,16883,16903,16921,16927,16931,16937,16943,16963,
       16987,16993,17011,17027,17033,17047,17053,17077,17093,17107,17117,17123,17137,17167,
       17183,17191,17203,17207,17209,17257,17293,17317,17321,17327,17333,17359,17377,17383,
       17387,17389,17393,17417,17443,17467,17477,17483,17497,17519,17573,17581,17597,17623,
       17627,17657,17659,17683,17707,17713,17737,17747,17783,17789,17807,17827,17837,17863,
       17881,17903,17909,17923,17939,17957,17971,17977,17987,18013,18043,18047,18049,18077,
       18097,18127,18133,18143,18169,18217,18223,18229,18233,18253,18257,18287,18307,18311,
       18313,18353,18367,18397,18413,18427,18433,18439,18443,18457,18461,18481,18493,18503,
       18517,18523,18553,18583,18587,18593,18617,18637,18713,18743,18757,18773,18787,18793,
       18797,18803,18913,18917,18947,18959,18973,19001,19013,19037,19073,19079,19087,19141,
       19157,19163,19181,19183,19207,19213,19219,19237,19267,19273,19333,19373,19387,19391,
       19403,19417,19423,19427,19433,19447,19457,19463,19469,19471,19477,19483,19507,19531,
       19543,19553,19577,19583,19597,19603,19609,19661,19687,19697,19717,19727,19739,19753,
       19763,19777,19793,19813,19819,19843,19853,19867,19913,19927,19937,19963,19973,19993,
       19997,20023,20047,20051,20063,20107,20113,20117,20123,20129,20143,20147,20173,20177,
       20183,20201,20233,20249,20287,20297,20323,20327,20333,20341,20347,20353,20357,20389,
       20393,20399,20407,20431,20441,20443,20477,20483,20507,20509,20533,20543,20549,20563,
       20593,20627,20639,20663,20693,20707,20717,20743,20747,20753,20773,20807,20857,20873,
       20887,20897,20899,20903,20921,20947,20963,20983,21013,21017,21023,21067,21107,21143,
       21157,21163,21169,21187,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,
       21323,21341,21347,21377,21383,21397,21407,21419,21433,21467,21481,21487,21493,21503,
       21517,21523,21557,21559,21563,21577,21587,21601,21611,21613,21617,21647,21673,21683,
       21713,21727,21737,21757,21767,21773,21787,21803,21817,21863,21871,21893,21937,21943,
       21977,21991,21997,22003,22013,22027,22037,22063,22067,22073,22079,22093,22123,22133,
       22147,22153,22157,22193,22247,22273,22277,22283,22303,22307,22343,22367,22381,22391,
       22397,22433,22447,22453,22469,22483,22511,22543,22567,22573,22613,22637,22643,22651,
       22697,22717,22727,22777,22783,22787,22807,22811,22817,22853,22859,22877,22901,22907,
       22937,22943,22963,22973,22993,23003,23017,23027,23041,23053,23057,23063,23087,23117,
       23143,23159,23167,23173,23197,23203,23227,23291,23293,23297,23327,23333,23357,23369,
       23417,23431,23447,23473,23497,23509,23531,23537,23557,23561,23563,23567,23593,23603,
       23623,23627,23629,23633,23663,23677,23687,23743,23747,23753,23767,23773,23813,23827,
       23833,23857,23873,23879,23887,23893,23899,23917,23957,23971,23977,23993,24007,24019,
       24023,24029,24043,24071,24077,24083,24097,24103,24107,24113,24133,24137,24169,24197,
       24203,24223,24247,24317,24337,24373,24407,24413,24419,24443,24473,24517,24527,24533,
       24547,24551,24593,24623,24677,24683,24691,24697,24733,24749,24763,24767,24793,24799,
       24809,24841,24847,24851,24877,24907,24917,24923,24943,24953,24967,24977,25013,25033,
       25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25183,25189,
       25237,25243,25247,25253,25303,25307,25343,25357,25367,25373,25423,25447,25453,25457,
       25463,25523,25537,25561,25577,25579,25583,25589,25603,25633,25643,25657,25667,25673,
       25693,25703,25717,25733,25747,25763,25771,25793,25847,25849,25867,25873,25903,25913,
       25933,25943,25969,25997,26003,26017,26021,26053,26083,26099,26107,26113,26141,26153,
       26161,26177,26183,26203,26227,26237,26263,26267,26293,26297,26317,26347,26357,26387,
       26393,26407,26417,26423,26431,26437,26489,26497,26513,26557,26573,26597,26627,26633,
       26647,26681,26683,26687,26693,26713,26717,26723,26737,26759,26777,26783,26801,26813,
       26833,26863,26879,26893,26903,26927,26947,26953,26987,26993,27011,27017,27043,27061,
       27067,27073,27077,27103,27107,27127,27143,27191,27197,27253,27277,27283,27337,27367,
       27397,27407,27409,27427,27437,27457,27487,27509,27527,27529,27539,27581,27583,27617,
       27647,27653,27673,27697,27733,27737,27743,27763,27767,27773,27793,27799,27803,27817,
       27823,27827,27847,27851,27883,27893,27917,27919,27943,27947,27953,27967,27983,27997,
       28027,28031,28057,28087,28097,28111,28123,28163,28183,28229,28277,28283,28297,28307,
       28309,28319,28387,28393,28403,28433,28439,28447,28463,28477,28493,28513,28517,28537,
       28547,28573,28579,28597,28603,28607,28621,28627,28631,28643,28657,28663,28669,28687,
       28697,28703,28723,28751,28753,28793,28807,28813,28817,28837,28843,28867,28901,28927,
       28933,29017,29021,29023,29027,29033,29063,29077,29123,29137,29147,29153,29167,29173,
       29191,29207,29243,29287,29297,29303,29327,29333,29347,29363,29383,29387,29389,29401,
       29411,29423,29437,29443,29453,29473,29483,29527,29531,29537,29567,29573,29587,29633,
       29663,29671,29683,29717,29723,29753,29803,29833,29837,29863,29867,29873,29879,29917,
       29921,29927,29947,29983], ?_⟩
  decide +kernel


set_option maxHeartbeats 1800000 in
theorem five_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : 22 ≤ n.factorization 2)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) =
      ({3,5,7,13} : Finset ℕ))
    (balance : 64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),
        (1+1/(p:ℚ)^n.factorization p)) = 65*(2:ℚ)^n.factorization 2) :
    ∃ p ∈ n.primeFactors, 17 ≤ p ∧ p < 1880 ∧ n.factorization p = 2 ∧
      5 ∣ 1+p^2 ∧ ¬ 25 ∣ 1+p^2 ∧ (166 ≤ p →
        n.factorization 29 = 2 ∧ n.factorization 31 = 2 ∧ n.factorization 41 = 2 ∧
        ¬ 13 ∣ 1+p^2 ∧ ¬ 29 ∣ 1+p^2) := by
  by_contra no
  have sm (p : ℕ) (h : p ∈ ({3,5,7,13} : Finset ℕ)) : n.factorization p = 1 := by
    rw [← support] at h
    exact (mem_filter.mp h).2
  have s3 := sm 3 (by decide)
  have s5 := sm 5 (by decide)
  have s7 := sm 7 (by decide)
  have s13 := sm 13 (by decide)
  have single {p : ℕ} (hp : p ∈ n.primeFactors) (eq : n.factorization p = 2) :
      ¬ 25 ∣ 1 + p^2 := by
    intro hd
    have div : 5^2 ∣ 2*n := by
      rw [← ucnt1052_formula n hn]
      have dm := dvd_prod_of_mem (fun q => 1+q^n.factorization q) hp
      rw [eq] at dm
      exact hd.trans dm
    have pr : Nat.Prime 5 := by decide
    have ord := (pr.pow_dvd_iff_le_factorization (by have := hn.2; positivity : 2*n≠0)).mp div
    rw [Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 2), s5] at ord
    omega
  have ex (p : ℕ) (hp : p ∈ n.primeFactors) (ge : 17 ≤ p) :
      ¬ 3 ∣ 1+p^n.factorization p ∧ (p < 166 → n.factorization p = 2 → ¬ 5 ∣ 1+p^2) ∧ ¬ 7 ∣ 1+p^n.factorization p := by
    refine ⟨?_,?_,?_⟩
    · exact simple_collision hn (by decide) (by decide) s3
        (mem_pf_of_pos (show 0 < n.factorization 5 by omega)) hp (by omega) (by rw [s5]; decide)
    · exact fun lt eq h => no ⟨p,hp,ge,by omega,eq,h,single hp eq,by omega⟩
    · exact simple_collision hn (by decide) (by decide) s7
        (mem_pf_of_pos (show 0 < n.factorization 13 by omega)) hp (by omega) (by rw [s13]; decide)
  have hm : 14 ≤ n.factorization 2 := by omega
  have e29 := force_start hn support balance hm ex (x := 29) (by decide)
  have e31 := force_start hn support balance hm ex (x := 31) (by decide)
  have e41 := force_start hn support balance hm ex (x := 41) (by decide)
  have ex13 {p : ℕ} (hp : p ∈ n.primeFactors) (ne : p ≠ 31) : ¬13 ∣ 1+p^n.factorization p :=
    simple_collision hn (by decide) (by decide) s13
      (mem_pf_of_pos (show 0 < n.factorization 31 by omega)) hp (Ne.symm ne) (by rw [e31]; decide)
  have ex29 {p : ℕ} (hp : p ∈ n.primeFactors) (ne : p ≠ 41) : ¬29 ∣ 1+p^n.factorization p :=
    square_collision hn e29 e41 hp ne
  let d := fun p : ℕ => if 3 ∣ 1+p^3 ∨
          7 ∣ 1+p^3 ∨ 13 ∣ 1+p^3 ∨ 29 ∣ 1+p^3 then 4 else 3
  obtain ⟨L,sort,valid,check⟩ := final_certificate
  refine sieve_false hn (by decide : 0 < 1880) support balance (m:=4194304)
    (show 2^22 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) hb)
    L d sort ?_ check
  intro p h
  obtain ⟨test,ge,bad⟩ := of_decide_eq_true (List.all_eq_true.mp valid _ h)
  refine ⟨prime_by_sieve ge test,ge,by dsimp only [d]; split_ifs <;> decide,?_⟩
  intro mem
  have ep := two_le_outside support ge mem
  obtain ⟨e3,e5,e7⟩ := ex p mem ge
  by_cases n2 : n.factorization p = 2
  · right
    rcases bad with b | ⟨ne,b⟩ | ⟨ne,b⟩
    · have ge' : 166 ≤ p := le_of_not_gt (fun lt => e5 lt n2 b)
      refine ⟨?_,by rw [n2]; exact b⟩
      exact le_of_not_gt fun lt => no ⟨p,mem,ge,lt,n2,b,single mem n2,fun _ =>
        ⟨e29,e31,e41,by rw [← n2]; exact ex13 mem (by omega),
          by rw [← n2]; exact ex29 mem (by omega)⟩⟩
    · exact (ex13 mem ne (by rw [n2]; exact b)).elim
    · exact (ex29 mem ne (by rw [n2]; exact b)).elim
  left
  dsimp only [d]
  split_ifs with h3
  · have no : n.factorization p ≠ 3 := by
      intro eq
      have n31 : p ≠ 31 := by rintro rfl; omega
      have n41 : p ≠ 41 := by rintro rfl; omega
      have e13 := ex13 mem n31
      have e29' := ex29 mem n41
      rw [eq] at e3 e7 e13 e29'
      rcases h3 with h|h|h|h
      · exact e3 h
      · exact e7 h
      · exact e13 h
      · exact e29' h
    omega
  · omega


-- Apply the preceding sharp Euler bound to the earlier argument for 11 and 61.
private theorem oddBound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ S, (1+1/(p:ℚ)^2) < (12159:ℚ)/10000 :=
  (preciseOddBound S hS).trans (by norm_num)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fb5a90d60bdf8567941b985e519e794c4d5e08a9/reductions/Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.lean (via LTS Wiki)
set_option maxHeartbeats 3000000 in
private theorem exactEleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 12≤n.factorization 2)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ)) :
    n.factorization 11=2 := by
  let mass (p e : ℕ) : ℚ := 1 + 1/(p:ℚ)^e
  let loss (p : ℕ) : ℚ := mass p 3 / mass p 2
  let gain (p : ℕ) : ℚ := (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)
  let odds (n : ℕ) := n.primeFactors.erase 2
  let simple (n : ℕ) := (odds n).filter (fun p => n.factorization p = 1)
  let set13 : Finset ℕ := {3,5,7,13}
  have gain_nonneg (p : ℕ) : 0 ≤ gain p := by unfold gain; positivity
  have positive_mass (p e : ℕ) : 0 < mass p e := by unfold mass; positivity

  have one_le_mass (p e : ℕ) : 1 ≤ mass p e := by
    unfold mass
    exact le_add_of_nonneg_right (by positivity)

  have mass_le {p e b : ℕ} (hp : p.Prime) (hb : b ≤ e) : mass p e ≤ mass p b := by
    unfold mass
    have h : (1:ℚ) ≤ p := by exact_mod_cast hp.one_le
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity : (0:ℚ)<(p:ℚ)^b)
      (pow_le_pow_right₀ h hb)) 1

  have cancel_gain {p : ℕ} (hp : p.Prime) : mass p 2 * gain p = mass p 1 := by
    have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    unfold mass gain
    field_simp

  have cancel_loss (p : ℕ) : mass p 2 * loss p = mass p 3 := by
    unfold loss
    field_simp [(positive_mass p 2).ne']

  have prod_indicator {S U : Finset ℕ} (h : S ⊆ U) (f : ℕ → ℚ) :
      (∏ p ∈ U, if p ∈ S then f p else 1) = ∏ p ∈ S, f p := by
    rw [← prod_filter]
    congr 1
    ext p
    exact ⟨fun x => (mem_filter.mp x).2, fun x => mem_filter.mpr ⟨h x,x⟩⟩

  have envelope (S D : Finset ℕ) (e : ℕ → ℕ)
      (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
      (hD : ∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ (p ∈ S → 3 ≤ e p)) :
      (∏ p ∈ S, mass p (e p)) ≤ (12159/10000 : ℚ) *
        (∏ p ∈ S.filter (fun p => e p = 1), gain p) * ∏ p ∈ D, loss p := by
    let T := S.filter (fun p => e p = 1)
    let U := S ∪ D
    have sU : S ⊆ U := subset_union_left
    have dU : D ⊆ U := subset_union_right
    have tU : T ⊆ U := (filter_subset _ _).trans sU
    have hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact ⟨(hS p h).1, (hS p h).2.1⟩
      · exact ⟨(hD p h).1, (hD p h).2.1⟩
    have point (p : ℕ) (hp : p ∈ U) :
        (if p ∈ S then mass p (e p) else 1) ≤
          mass p 2 * (if p ∈ T then gain p else 1) * (if p ∈ D then loss p else 1) := by
      by_cases h : p ∈ S
      · rw [if_pos h]
        by_cases t : p ∈ T
        · have he := (mem_filter.mp t).2
          have nd : p ∉ D := fun hd => by have := (hD p hd).2.2 h; omega
          simp [t, nd, cancel_gain (hU p hp).1, he]
        · have he : e p ≠ 1 := fun h1 => t (mem_filter.mpr ⟨h,h1⟩)
          have ep := (hS p h).2.2
          rw [if_neg t, mul_one]
          by_cases d : p ∈ D
          · rw [if_pos d, cancel_loss]
            exact mass_le (hU p hp).1 ((hD p d).2.2 h)
          · rw [if_neg d, mul_one]
            exact mass_le (hU p hp).1 (by omega)
      · have t : p ∉ T := fun ht => h (mem_filter.mp ht).1
        rw [if_neg h, if_neg t, mul_one]
        by_cases d : p ∈ D
        · rw [if_pos d, cancel_loss]
          exact one_le_mass p 3
        · rw [if_neg d, mul_one]
          exact one_le_mass p 2
    have all := prod_le_prod (fun p (_ : p ∈ U) => show 0 ≤ (if p ∈ S then mass p (e p) else 1) by split_ifs <;> positivity) point
    simp only [prod_mul_distrib, prod_indicator sU, prod_indicator tU, prod_indicator dU] at all
    exact all.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (oddBound U hU).le
      (prod_nonneg fun p _ => gain_nonneg p)) (prod_nonneg fun p _ => div_nonneg (positive_mass p 3).le (positive_mass p 2).le))
  have odd_data {n p : ℕ} (h : p ∈ odds n) : p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    obtain ⟨h2,hmem⟩ := mem_erase.mp h
    refine ⟨Nat.prime_of_mem_primeFactors hmem,h2,?_⟩
    rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]

  have mem_pf_of_pos {n p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  have full {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      (∏ p ∈ n.primeFactors, mass p (n.factorization p)) = 2 := by
    have num : (∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)) = 2*(n:ℚ) := by
      exact_mod_cast ucnt1052_formula n hn
    have den : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = (n:ℚ) := by
      exact_mod_cast (show ∏ p ∈ n.primeFactors, p^n.factorization p=n from Nat.prod_factorization_pow_eq_self hn.2.ne')
    have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
    calc
      _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
        refine prod_congr rfl fun p hp => ?_
        have h : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        unfold mass
        field_simp
        ring
      _ = _ := by rw [prod_div_distrib, num, den]; field_simp

  have lower {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hb : 0 < b) (h : b ≤ padicValNat 2 n) :
      2/(mass 2 b) ≤ ∏ p ∈ odds n, mass p (n.factorization p) := by
    rw [← Nat.factorization_def n Nat.prime_two] at h
    have h2 : 2 ∈ n.primeFactors := mem_pf_of_pos (lt_of_lt_of_le hb h)
    have eq := (mul_prod_erase n.primeFactors (fun p => mass p (n.factorization p)) h2).trans (full hn)
    rw [div_le_iff₀ (positive_mass _ _), mul_comm, ←eq]
    exact mul_le_mul_of_nonneg_right (mass_le Nat.prime_two h) (prod_nonneg fun p _ => (positive_mass _ _).le)
  have H : simple n = set13 := support
  have sm5 : n.factorization 5 = 1 := (mem_filter.mp (show 5 ∈ simple n from H ▸ (show 5∈set13 from (by decide : 5∈({3,5,7,13}:Finset ℕ))))).2
  have lo := lower hn (by decide : 0<12) ((Nat.factorization_def n Nat.prime_two) ▸ ha)
  have v : 2 / mass 2 12 = (8192:ℚ)/4097 := by norm_num [mass]
  rw [v] at lo
  let C : Finset ℕ := {17,23,37}
  have block (p q : ℕ) (hp : p ∈ C) (hq : q ∈ C) (hnq : p ≠ q)
      (ep : n.factorization p = 2) (eq : n.factorization q = 2) : False := by
    have div (x : ℕ) (hx : x ∈ C) (ex : n.factorization x = 2) : 5 ∣ 1+x^n.factorization x := by
      rw [ex]
      simp only [C,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    exact simple_collision hn (by decide : Nat.Prime 5) (by decide) sm5
      (mem_pf_of_pos (by omega)) (mem_pf_of_pos (by omega)) hnq (div p hp ep) (div q hq eq)
  by_contra e11
  have rule (D : Finset ℕ) (hd : ∀ p ∈ D, p.Prime ∧ p≠2 ∧ p∉set13 ∧ n.factorization p≠2)
      (bad : (12159/10000 : ℚ)*(∏ p ∈ set13, gain p)*(∏ p ∈ D, loss p) < 8192/4097) : False := by
    have upper := envelope (odds n) D n.factorization (fun _ h => odd_data h) (by
      intro p hp
      obtain ⟨prime,not2,notS,notSq⟩ := hd p hp
      refine ⟨prime,not2,fun h => ?_⟩
      have he := (odd_data h).2.2
      have e1 : n.factorization p ≠ 1 := fun h1 => notS (H ▸ (mem_filter.mpr ⟨h,h1⟩ : p∈simple n))
      omega)
    change _ ≤ _ * (∏ p ∈ simple n, gain p) * _ at upper
    rw [H] at upper
    exact (not_lt_of_ge (lo.trans upper)) bad
  by_cases e17 : n.factorization 17 = 2
  · apply rule {11,23,37}
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide,by decide,by decide,e11⟩
      · exact ⟨by decide,by decide,by decide,block 17 23 (by decide) (by decide) (by decide) e17⟩
      · exact ⟨by decide,by decide,by decide,block 17 37 (by decide) (by decide) (by decide) e17⟩
    · dsimp only [set13, gain, loss, mass]
      decide +kernel
  · by_cases e23 : n.factorization 23=2
    · apply rule {11,17,37}
      · intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by decide,by decide,by decide,e11⟩
        · exact ⟨by decide,by decide,by decide,e17⟩
        · exact ⟨by decide,by decide,by decide,block 23 37 (by decide) (by decide) (by decide) e23⟩
      · dsimp only [set13, gain, loss, mass]
        decide +kernel
    · apply rule {11,17,23}
      · intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by decide,by decide,by decide,e11⟩
        · exact ⟨by decide,by decide,by decide,e17⟩
        · exact ⟨by decide,by decide,by decide,e23⟩
      · dsimp only [set13, gain, loss, mass]
        decide +kernel


theorem residue11 {p e : ℕ} (ep : 0 < e) (h : 11 ∣ 1+p^e) :
    Odd e ∧ (p%11 = 10 ∨ 5∣e) := by
  have np : ¬11 ∣ p := by
    intro hp
    have t : 11 ∣ p^e := hp.trans (dvd_pow_self p (Nat.ne_of_gt ep))
    have := Nat.dvd_sub h t
    simp at this
  have fermat : p^10 ≡ 1 [MOD 11] := Nat.ModEq.pow_card_sub_one_eq_one (by decide : Nat.Prime 11)
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr np))
  have red : p^e ≡ (p%11)^(e%10) [MOD 11] := calc
    p^e = p^(e%10) * (p^10)^(e/10) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ (p%11)^(e%10) * 1^(e/10) [MOD 11] :=
      ((Nat.mod_modEq p 11).symm.pow _).mul (fermat.pow _)
    _ = _ := by simp
  have small := Nat.modEq_zero_iff_dvd.mp ((red.add_left 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have table : ∀ i : Fin 11, ∀ j : Fin 10, 11∣1+i.val^j.val →
      j.val%2=1 ∧ (i.val=10 ∨ j.val=5) := by decide +kernel
  obtain ⟨odd,hj⟩ := table ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt e (by decide)⟩ small
  change e%10%2=1 at odd
  change p%11=10 ∨ e%10=5 at hj
  exact ⟨Nat.odd_iff.mpr (by omega), hj.imp_right (fun hh => by omega)⟩

theorem noFourth {p e : ℕ} (h : 61∣1+p^e) : ¬4∣e := by
  rintro ⟨k,rfl⟩
  rw [mul_comm 4 k,pow_mul] at h
  have table : ∀ i : Fin 61, ¬61∣1+i.val^4 := by decide +kernel
  exact table ⟨_,Nat.mod_lt (p^k) (by decide)⟩ (Nat.modEq_zero_iff_dvd.mp
    ((((Nat.mod_modEq (p^k) 61).pow 4).add_left 1).trans (Nat.modEq_zero_iff_dvd.mpr h)))

private theorem squaredSixtyOne {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ))
    (e11 : n.factorization 11=2) : 61^2∣n := by
  have d1 : 61 ∣ (1+11^n.factorization 11) := by rw [e11]; decide
  have d := d1.trans (dvd_prod_of_mem (fun p => 1+p^n.factorization p) (mem_pf_of_pos (by omega : 0 < n.factorization 11)))
  rw [ucnt1052_formula n hn] at d
  have pr : Nat.Prime 61 := by decide
  have dn := (pr.dvd_mul.mp d).resolve_left (by decide)
  have h := (pr.dvd_iff_one_le_factorization hn.2.ne').mp dn
  apply (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr
  have eq := support
  by_contra! small
  have hh : 61 ∈ ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)) := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,mem_pf_of_pos h⟩,by omega⟩
  rw [eq] at hh
  exact (by decide : 61 ∉ ({3,5,7,13}:Finset ℕ)) hh

private theorem givesEleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ))
    (e11 : n.factorization 11=2) (hq : 4∣n.factorization 2) :
    ∃ p ∈ n.primeFactors.erase 2, 19≤p ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      p%3=1 ∧ (p%11=10 ∨ 5∣n.factorization p) ∧ 11∣1+p^n.factorization p := by
  have dn : 11 ∣ n := ((by decide : Nat.Prime 11).dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have dp : 11 ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    rw [ucnt1052_formula n hn]
    exact dvd_mul_of_dvd_right dn 2
  obtain ⟨p,hm,h⟩ := (Nat.prime_iff.mp (by decide : Nat.Prime 11)).exists_mem_finset_dvd dp
  have ep : 0 < n.factorization p := by
    rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
  have ⟨odd,alt⟩ := residue11 ep h
  have p2 : p≠2 := by
    rintro rfl
    have := Nat.odd_iff.mp odd
    omega
  have po : p∈(n.primeFactors.erase 2) := mem_erase.mpr ⟨p2,hm⟩
  have hs := support
  have e1 : n.factorization p ≠ 1 := by
    intro he
    have ht : p∈((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)) := mem_filter.mpr ⟨po,he⟩
    rw [hs] at ht
    simp only [mem_insert,mem_singleton] at ht
    rw [he,pow_one] at h
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num at h
  have oddmod := Nat.odd_iff.mp odd
  have he3 : 3 ≤ n.factorization p := by omega
  have simp_mem (r : ℕ) (hr : r∈({3,5,7,13}:Finset ℕ)) : r∈((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)) := hs ▸ hr
  have m3 := (mem_filter.mp (simp_mem 3 (by decide))).2
  have m5 := mem_filter.mp (simp_mem 5 (by decide))
  have p5 : p≠5 := fun hh => e1 (hh ▸ m5.2)
  have p3 : p≠3 := fun hh => e1 (hh ▸ m3)
  have hp := Nat.prime_of_mem_primeFactors hm
  have mod3 : p%3=1 := by
    have nd : ¬3∣p := fun h3 => p3 (((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3).symm)
    have no : ¬3∣1+p := by
      intro h3
      have ds : 3∣1+p^n.factorization p := h3.trans (by simpa using odd.nat_add_dvd_pow_add_pow 1 p)
      exact simple_collision hn (by decide : Nat.Prime 3) (by decide) m3 hm (mem_erase.mp m5.1).2
        p5 ds (by rw [m5.2]; decide)
    omega
  have bound : 19 ≤ p := by
    by_contra! small
    have tab : ∀ i : Fin 19, i.val.Prime → i.val%3=1 → i.val∈({3,5,7,13}:Finset ℕ) := by decide
    have hp' := mem_filter.mp (simp_mem p (tab ⟨p,small⟩ hp mod3))
    exact e1 hp'.2
  exact ⟨p,po,bound,he3,odd,mod3,alt,h⟩

private theorem furtherSixtyOne {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ))
    (e11 : n.factorization 11=2) (hq : 4∣n.factorization 2) :
    ∃ p ∈ n.primeFactors.erase 2, p≠11 ∧ p≠61 ∧ 2≤n.factorization p ∧
      ¬4∣n.factorization p ∧ 61∣1+p^n.factorization p := by
  have dn := squaredSixtyOne hn support e11
  have hs := support
  let f := fun p => 1+p^n.factorization p
  let R := n.primeFactors.erase 11
  have mem11 : 11 ∈ n.primeFactors := mem_pf_of_pos (by omega)
  have bal : f 11 * R.prod f = 2*n := (mul_prod_erase _ f mem11).trans (ucnt1052_formula n hn)
  have eq11 : f 11 = 122 := by simp [f,e11]
  rw [eq11] at bal
  obtain ⟨m,hm⟩ := dn
  have div : 61∣R.prod f := ⟨m, by omega⟩
  obtain ⟨p,hp,hd⟩ := (Nat.prime_iff.mp (by decide : Nat.Prime 61)).exists_mem_finset_dvd div
  obtain ⟨p11,pm⟩ := mem_erase.mp hp
  have e : 0 < n.factorization p := by
    rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
  have no4 := noFourth hd
  have p2 : p≠2 := by
    rintro rfl
    exact no4 hq
  have po : p∈(n.primeFactors.erase 2) := mem_erase.mpr ⟨p2,pm⟩
  have p61 : p≠61 := by
    rintro rfl
    change 61∣1+61^n.factorization 61 at hd
    have hdiv : 61∣61^n.factorization 61 := dvd_pow_self _ e.ne'
    have := Nat.dvd_sub hd hdiv
    simp at this
  have large : 2 ≤ n.factorization p := by
    by_contra! small
    have one : n.factorization p=1 := by omega
    have mem : p ∈ ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)) := mem_filter.mpr ⟨po,one⟩
    rw [hs] at mem
    simp only [mem_insert,mem_singleton] at mem
    change 61∣1+p^n.factorization p at hd
    rw [one,pow_one] at hd
    rcases mem with rfl | rfl | rfl | rfl <;> norm_num at hd
  exact ⟨p,po,p11,p61,large,no4,hd⟩



set_option maxRecDepth 7000 in
set_option maxHeartbeats 1800000 in
private theorem classify {p : ℕ} (hp : p.Prime) (low : 17 ≤ p) (high : p < 1880)
    (five : 5 ∣ 1+p^2) (once : ¬25 ∣ 1+p^2)
    (extra : 166 ≤ p → ¬13 ∣ 1+p^2 ∧ ¬29 ∣ 1+p^2) :
    (p ∈ ([17,23,37,47,53,67,73,83,97,103,113,127,137,163] : List ℕ)) ∨
    (166 ≤ p ∧ p ∈ ([167,173,197,223,227,233,263,277,283,313,337,347,353,367,373,
    383,397,433,467,487,503,523,547,587,613,617,647,653,673,677,
    683,727,773,787,797,823,877,883,937,947,953,977,997,1013,1033,
    1063,1103,1117,1153,1163,1187,1213,1223,1237,1277,1283,1297,1303,1327,1367,
    1423,1427,1447,1453,1483,1523,1553,1567,1597,1613,1627,1637,1663,1667,1697,
    1733,1753,1777,1783,1787,1823,1847] : List ℕ)) := by
  let good := fun n : ℕ => decide (17 ≤ n) && decide (5 ∣ 1+n^2) &&
    decide (¬25 ∣ 1+n^2) && decide (166 ≤ n → ¬13 ∣ 1+n^2 ∧ ¬29 ∣ 1+n^2) &&
    (if n ≤ 43 then decide n.Prime else decide (Nat.gcd n (Nat.factorial 43) = 1))
  let allowed := fun p : ℕ => decide ((p ∈ ([17,23,37,47,53,67,73,83,97,103,113,127,137,163] : List ℕ)) ∨
    (166 ≤ p ∧ p ∈ ([167,173,197,223,227,233,263,277,283,313,337,347,353,367,373,
    383,397,433,467,487,503,523,547,587,613,617,647,653,673,677,
    683,727,773,787,797,823,877,883,937,947,953,977,997,1013,1033,
    1063,1103,1117,1153,1163,1187,1213,1223,1237,1277,1283,1297,1303,1327,1367,
    1423,1427,1447,1453,1483,1523,1553,1567,1597,1613,1627,1637,1663,1667,1697,
    1733,1753,1777,1783,1787,1823,1847] : List ℕ)))
  have check : (List.range 1880).all (fun n => !(good n) || allowed n) = true := by
    unfold good allowed
    decide +kernel
  have hp' : good p = true := by
    have test : (if p ≤ 43 then decide p.Prime else decide (Nat.gcd p (Nat.factorial 43) = 1)) = true := by
      split_ifs with h
      · exact decide_eq_true hp
      · exact decide_eq_true (show Nat.gcd p (Nat.factorial 43) = 1 from
          hp.coprime_iff_not_dvd.mpr (fun d => h ((hp.dvd_factorial).mp d)))
    simp only [good,decide_eq_true low,decide_eq_true five,decide_eq_true once,decide_eq_true extra,test]
    rfl
  have ok := List.all_eq_true.mp check p (List.mem_range.mpr high)
  rw [hp'] at ok
  exact of_decide_eq_true (show allowed p = true from ok)

end Estimates


private lemma five_of_mod {a : ℕ} (h : a % 4 = 2) : 5 ∣ 1+2^a := by
  rw [show a = 4*(a/4)+2 by omega,pow_add,pow_mul]
  have z : (1 + 16^(a/4)*4 : ZMod 5) = 0 := by
    rw [show (16:ZMod 5) = 1 by decide, one_pow]
    decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact z

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1.H1 := by
  classical
  intro small large
  unfold H1 at small
  unfold H2 at large
  choose! f hf using small
  choose! g hg using large
  let L : ℕ := (range 1880).sup (fun x => f x + g x)
  refine ⟨L+24,?_⟩
  intro n hn ha even support _ _ sieve balance
  by_cases below : n.factorization 2 < 22
  · have le := ucnt1052_card_le n hn
    rw [Nat.factorization_def _ Nat.prime_two] at below
    omega
  obtain ⟨r,hr,r17,r1880,er,div,once,extra⟩ :=
    five_supplier hn (by omega) support balance
  have e5 : n.factorization 5=1 := by
    have mem : 5 ∈ ({3,5,7,13}:Finset ℕ) := by decide
    rw [← support] at mem
    exact (mem_filter.mp mem).2
  have unique (q : ℕ) (hq : q ∈ n.primeFactors) (d : 5 ∣ 1+q^n.factorization q) : q=r := by
    by_contra ne
    exact simple_collision hn (by decide) (by decide) e5 hq hr ne d (by rwa [er])
  have four : 4∣n.factorization 2 := by
    by_contra no
    have residue : n.factorization 2%4 = 2 := by obtain ⟨k,hk⟩ := even; omega
    have := unique 2 (mem_pf_of_pos (by omega)) (five_of_mod residue)
    omega
  have a24 : 24 ≤ n.factorization 2 := by omega
  have e := exactEleven hn ha support
  have s61 := squaredSixtyOne hn support e
  have e11 := givesEleven hn support e four
  have t61 := furtherSixtyOne hn support e four
  have unif : f r + g r ≤ L := Finset.le_sup (f:=fun x => f x + g x) (mem_range.mpr r1880)
  let T : Finset ℕ := {2,3,5,7,11,13,61}
  have tail : (n.primeFactors \ T).card ≤ L := by
    rcases classify (Nat.prime_of_mem_primeFactors hr) r17 r1880 div once
      (fun high => (extra high).2.2.2) with h | ⟨high,h⟩
    · exact (hf r h n hn a24 four support er unique e s61 e11 t61 sieve balance).trans (by omega)
    · obtain ⟨a,b,c,_,_⟩ := extra high
      exact (hg r h n hn a24 four support er unique a b c e s61 e11 t61 sieve balance).trans (by omega)
  have part := Finset.card_sdiff_add_card_inter n.primeFactors T
  have head : (n.primeFactors ∩ T).card ≤ 7 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (by decide : T.card=7)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R2
