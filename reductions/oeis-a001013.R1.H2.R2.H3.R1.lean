import OMAReductions.R_oeis_a001013_R1_H2_R2
import Mathlib

/-!
# A doubly logarithmic gap for products of consecutive integers

Continuation of https://github.com/lefttosolve2/open-math-agents/pull/162922.
See also https://oeis.org/A001013 and https://oeis.org/A034878.
The earlier treatment of the top interval is at
https://github.com/lefttosolve2/open-math-agents/blob/71fb7fd5b673bc6473f830626d26c6fdad75d0f5/reductions/oeis-a001013.R1.H2.R1.lean.

Write N for the binary length of k, and T for the binary length of N.
The theorem block_gap below is independent of the conjecture. If the
last g factors of k! form any product of factorials, 2g ≤ k and N ≥ 64,
then g ≤ T + 6. It gives a lower bound for their 2-adic valuation too.

Legendre bounds the valuation d of the block by g + N. Each factorial
j! in the product has j ≤ g + 2N. The key size bound is j! ≤ B^v₂(j!)
for B ≥ max(256,j). To offset the digit sum lost in Legendre, save a
factor 2 at each of the first ⌊j/2⌋ positions in the factorial.

Taking B = max(256,g+2N) now bounds the block by B^d. Pair the upper
and lower halves of the block to get g ≤ 256N². Substituting this bound
back into B, and then repeating with the new estimate, gives the result.
-/

namespace OMA.R_oeis_a001013_R1_H2_R2_H3_R1

open OMA.S_oeis_a001013

private lemma loss (j : ℕ) :
    j ≤ j.factorial.factorization 2 + Nat.log 2 j + 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · omega
  have sm := (Nat.digits 2 j).sum_le_card_nsmul 1 (fun i hi =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) hi))
  rw [Nat.length_digits _ _ (by decide) hj.ne', smul_eq_mul, mul_one] at sm
  have he := Nat.sub_one_mul_factorization_factorial (n := j) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at he
  omega

private lemma log_square {l : ℕ} (h : 7 ≤ l) : 2 * (l+1)^2 ≤ 2^l := by
  induction l, h using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2 l]
    nlinarith [Nat.mul_le_mul_right l hl]

private lemma fac_budget {j B : ℕ} (h0 : 2 ≤ j) (hb : 256 ≤ B) (hj : j ≤ B) :
    j.factorial ≤ B ^ (j.factorial.factorization 2) := by
  have hB : 0 < B := by omega
  by_cases small : j ≤ 4
  · have pos := Nat.prime_two.factorization_pos_of_dvd (Nat.factorial_pos j).ne'
      (Nat.dvd_factorial (by decide) h0)
    calc
      _ ≤ Nat.factorial 4 := Nat.factorial_le small
      _ ≤ B^1 := by rw [pow_one]; exact le_trans (by decide : Nat.factorial 4 ≤ 256) hb
      _ ≤ _ := Nat.pow_le_pow_right hB pos
  let l := Nat.log 2 j
  let v := j.factorial.factorization 2
  have hv : j ≤ v+l+1 := loss j
  have hp : 2^l ≤ j := Nat.pow_log_le_self _ (by omega)
  have he : j ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).le
  by_cases mid : l ≤ 6
  · have ex : (l+1)*j ≤ 8*v := by
      interval_cases l <;> norm_num at hp ⊢ <;> omega
    calc
      _ ≤ j^j := Nat.factorial_le_pow _
      _ ≤ (2^(l+1))^j := Nat.pow_le_pow_left he _
      _ ≤ (2^8)^v := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) ex
      _ ≤ B^v := Nat.pow_le_pow_left hb _
  have save : j^(l+1) ≤ 2^(j/2) := by
    calc
      _ ≤ (2^(l+1))^(l+1) := Nat.pow_le_pow_left he _
      _ ≤ 2^(j/2) := by
        rw [← pow_mul, ← sq]
        have := (log_square (by omega : 7 ≤ l)).trans hp
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have fact : 2^(j/2) * j.factorial ≤ j^j := by
    let x := j/2
    have le : x ≤ j := by dsimp [x]; omega
    have mul : 2*x ≤ j := by dsimp [x]; omega
    conv_lhs => rhs; rw [← Nat.factorial_mul_descFactorial (Nat.sub_le j x), Nat.sub_sub_self le]
    rw [← mul_assoc]
    calc
      _ ≤ (2*x)^x * j^(j-x) := by
        rw [mul_pow]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.factorial_le_pow _))
          (Nat.descFactorial_le_pow _ _)
      _ ≤ j^x * j^(j-x) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left mul _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le le]
  apply le_trans _ (Nat.pow_le_pow_left hj v)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < j^(l+1))
  calc
    _ ≤ 2^(j/2)*j.factorial := Nat.mul_le_mul_right _ save
    _ ≤ j^j := fact
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)


private lemma spend {k g : ℕ} (hg : g ≤ k) :
    (k.descFactorial g).factorization 2 ≤ g + (Nat.log 2 k + 1) := by
  have he := Nat.factorization_mul (Nat.factorial_pos (k-g)).ne'
    (Nat.descFactorial_pos.mpr hg).ne'
  rw [Nat.factorial_mul_descFactorial hg] at he
  have eq := DFunLike.congr_fun he 2
  rw [Finsupp.add_apply] at eq
  have h := Nat.factorization_factorial_le_div_pred Nat.prime_two k
  norm_num at h
  have h' := Nat.log_mono_right (b := 2) (Nat.sub_le k g)
  have := loss (k-g)
  omega

private lemma prod_budget {B : ℕ} (hb : 256 ≤ B) (s : Multiset ℕ)
    (hs : ∀ j ∈ s, 2 ≤ j ∧ j ≤ B) :
    (s.map Nat.factorial).prod ≤ B ^ ((s.map Nat.factorial).prod.factorization 2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons j s ih =>
    obtain ⟨hl,hu⟩ := hs j (by simp)
    have pos : 0 < (s.map Nat.factorial).prod :=
      Multiset.prod_pos (by
        intro a ha
        obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
        exact Nat.factorial_pos b)
    rw [Multiset.map_cons, Multiset.prod_cons,
      Nat.factorization_mul (Nat.factorial_pos _).ne' pos.ne', Finsupp.add_apply, pow_add]
    exact Nat.mul_le_mul (fac_budget hl hb hu) (ih (fun a ha => hs a (by simp [ha])))

private lemma block_bound {k g : ℕ} (hk : 3 ≤ k) (hg : g ≤ k)
    (hj : IsJordanPolya (k.descFactorial g)) :
    let N := Nat.log 2 k + 1
    let B := max 256 (g + 2*N)
    k.descFactorial g ≤ B^((k.descFactorial g).factorization 2) ∧
    ∀ q : ℕ, q.Prime → q ∣ k.descFactorial g → q ≤ g+2*N := by
  let N := Nat.log 2 k + 1
  let B := max 256 (g + 2*N)
  have hy : 0 < k.descFactorial g := Nat.descFactorial_pos.mpr hg
  obtain ⟨s, hs, he⟩ := hj
  have aux (j : ℕ) (hm : j ∈ s) : j ≤ g+2*N := by
    have div : j.factorial ∣ k.descFactorial g := by
      rw [← he]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hm)
    have hjk : j ≤ k := by
      have hh : j.factorial ∣ k.factorial :=
        div.trans (by rw [← Nat.factorial_mul_descFactorial hg]; exact dvd_mul_left _ _)
      by_contra! h
      have large : k.factorial < j.factorial := by
        calc
          _ < (k+1).factorial := by
            rw [Nat.factorial_succ]
            exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)
          _ ≤ _ := Nat.factorial_le h
      exact large.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) hh)
    have hv := (Nat.factorization_le_iff_dvd (Nat.factorial_pos j).ne' hy.ne').mpr div 2
    have hc := spend hg
    have hlog := Nat.log_mono_right (b := 2) hjk
    have := loss j
    dsimp [N]
    omega
  constructor
  · have hb : 256 ≤ B := le_max_left _ _
    have bound := prod_budget hb s (fun j hm =>
      ⟨hs j hm, (aux j hm).trans (le_max_right _ _)⟩)
    rw [he] at bound
    exact bound
  · intro q hq hd
    rw [← he] at hd
    obtain ⟨j,hj,h⟩ := hq.prime.exists_mem_multiset_map_dvd hd
    exact (hq.dvd_factorial.mp h).trans (aux j hj)

private lemma coarse {k g N B : ℕ} (hN : 1 ≤ N) (hg : 2*g ≤ k)
    (hB : B = max 256 (g + 2*N)) (hK : k < 2^N)
    (size : k.descFactorial g ≤ B^(g+N)) : g ≤ 256 * N^2 := by
  have hn : N ≤ N^2 := by nlinarith
  by_cases small : g < 256 ∨ g < 128 * N
  · omega
  have close : 64 * B ≤ 65 * g := by omega
  have hb : 0 < B := by omega
  have hk : B ≤ 2^N := by omega
  let b := g / 2
  have half : b ≤ g - b := by unfold b; omega
  have hbg : b ≤ g := by omega
  let P := (k + 1 - g) * (k + 1 - b)
  have lower : P^b ≤ k.descFactorial g := by
    unfold P
    rw [← Nat.descFactorial_mul_descFactorial hbg, mul_pow]
    refine Nat.mul_le_mul ?_ (Nat.pow_sub_le_descFactorial k b)
    have h := Nat.pow_sub_le_descFactorial (k-b) (g-b)
    rw [show k - b + 1 - (g - b) = k + 1 - g by omega] at h
    exact (Nat.pow_le_pow_right (by omega : 0 < k + 1 - g) half).trans h
  have factor : 3 * g^2 ≤ 2 * P := by
    have h := Nat.mul_le_mul (by omega : g ≤ k + 1 - g)
      (by omega : 3 * g ≤ 2 * (k + 1 - b))
    unfold P
    nlinarith only [h]
  have ratio : 10 * B^2 ≤ 7 * P := by
    nlinarith only [Nat.pow_le_pow_left close 2, factor, Nat.zero_le (g^2)]
  have step : 2 * B^4 ≤ P^2 := by
    nlinarith only [Nat.pow_le_pow_left ratio 2, Nat.zero_le (B^4)]
  have cap : 2^b ≤ B^(2*N+2) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb (4*b))
    calc
      _ = (2 * B^4)^b := by rw [mul_pow, pow_mul]
      _ ≤ (P^2)^b := Nat.pow_le_pow_left step _
      _ = (P^b)^2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (B^(g+N))^2 := Nat.pow_le_pow_left (lower.trans size) _
      _ ≤ B^(2*N+2) * B^(4*b) := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right hb (by unfold b; omega)
  have exp : 2^b ≤ 2^(N*(2*N+2)) := by
    rw [pow_mul]
    exact cap.trans (Nat.pow_le_pow_left hk _)
  have ub := (Nat.pow_le_pow_iff_right (by decide : 2 ≤ 2)).mp exp
  have room : N * (2*N+2) ≤ 4 * N^2 := by nlinarith
  unfold b at ub
  omega


private lemma rate {k g N d t : ℕ} (hn : 2 ≤ N) (hk : 2^(N-1) ≤ k) (hg : 2*g ≤ k)
    (hd : k.descFactorial g ≤ (max 256 (g+2*N))^d)
    (ht : max 256 (g+2*N) ≤ 2^t) : (N-2)*g ≤ t*d := by
  have low : 2^(N-2) ≤ k+1-g := by
    rw [show N-1 = (N-2)+1 by omega, pow_succ] at hk
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul, pow_mul]
  exact (Nat.pow_le_pow_left low g).trans ((Nat.pow_sub_le_descFactorial _ _).trans
    (hd.trans (Nat.pow_le_pow_left ht _)))

private lemma bootstrap {g N t : ℕ} (h : 2*(t+2) ≤ N)
    (cost : (N-2)*g ≤ t*(g+N)) : g ≤ 2*t := by
  have hn : 0 < N := by omega
  apply Nat.le_of_mul_le_mul_left _ hn
  have en := Nat.sub_add_cancel (by omega : 2 ≤ N)
  nlinarith only [cost, Nat.mul_le_mul_right g h, congrArg (· * g) en]

private lemma short {k g N d T : ℕ} (hn : 64 ≤ N) (hk : 2^(N-1) ≤ k)
    (hg : 2*g ≤ k) (hc : g ≤ 256*N^2)
    (hT : T = Nat.log 2 N + 1) (hd : k.descFactorial g ≤ (max 256 (g+2*N))^d)
    (hv : d ≤ g+N) : g ≤ T+6 ∧ (N-2)*g ≤ (T+2)*d := by
  have tlo : 7 ≤ T := by
    have := Nat.log_mono_right (b := 2) hn
    rw [show Nat.log 2 64 = 6 by decide] at this
    omega
  have tn : 2^(T-1) ≤ N := by rw [hT, Nat.add_sub_cancel]; exact Nat.pow_log_le_self _ (by omega)
  have th : N ≤ 2^T := by rw [hT]; exact (Nat.lt_pow_succ_log_self (by decide) N).le
  have aux (t : ℕ) (h : 7 ≤ t) : 2*(9+2*t+2) ≤ 2^(t-1) := by
    induction t, h using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [show t+1-1 = (t-1)+1 by omega, pow_succ]; omega
  have hroom := (aux T tlo).trans tn
  have large : max 256 (g+2*N) ≤ 2^(9+2*T) := by
    rw [pow_add, mul_comm 2 T, pow_mul]
    have bound : N^2 ≤ (2^T)^2 := Nat.pow_le_pow_left th _
    have hs : N ≤ N^2 := by nlinarith
    norm_num
    omega
  have step := bootstrap hroom ((rate (by omega) hk hg hd large).trans
    (Nat.mul_le_mul_left _ hv))
  have small : max 256 (g+2*N) ≤ 2^(T+2) := by
    rw [pow_add]
    omega
  have final := rate (by omega) hk hg hd small
  have hcost := final.trans (Nat.mul_le_mul_left _ hv)
  have st : g ≤ 2*(T+2) := bootstrap (by omega) hcost
  have sqbound (t : ℕ) (h : 7 ≤ t) : (t+4)^2 ≤ 2*2^(t-1) := by
    induction t, h using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [show t+1-1 = (t-1)+1 by omega, pow_succ 2 (t-1)]
      nlinarith
  have room : g*(T+4) ≤ 4*N := by
    nlinarith only [Nat.mul_le_mul_right (T+4) st, sqbound T tlo, tn, Nat.zero_le T]
  refine ⟨?_, final⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < N)
  have en := congrArg (· * g) (Nat.sub_add_cancel (by omega : 2 ≤ N))
  nlinarith only [hcost, room, en]


private lemma member_sup {s : Multiset ℕ} (h : 0 < s.sup) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | @cons a s ih =>
    rw [Multiset.sup_cons] at h ⊢
    rcases le_total a s.sup with le|le
    · rw [max_eq_right le] at h ⊢
      exact Multiset.mem_cons_of_mem (ih h)
    · rw [max_eq_left le]
      exact Multiset.mem_cons_self _ _

private lemma strip {k : ℕ} {s : Multiset ℕ} (hk : 3 ≤ k)
    (hs : ∀ j ∈ s, 2 ≤ j ∧ j < k) (he : (s.map Nat.factorial).prod = k.factorial)
    (h1 : k-1 ∉ s) (h2 : k-2 ∉ s) :
    ∃ g : ℕ, 3 ≤ g ∧ 2*g ≤ k ∧ IsJordanPolya (k.descFactorial g) := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have sup := OMA.R_oeis_a001013_R1_H2_R2.prev_prime_le_sup k s he p hp (by omega)
  have mem := member_sup (show 0 < s.sup by omega)
  have m := (hs s.sup mem).2
  have neq₁ : s.sup ≠ k-1 := by rintro h; exact h1 (h ▸ mem)
  have neq₂ : s.sup ≠ k-2 := by rintro h; exact h2 (h ▸ mem)
  refine ⟨k-s.sup, by omega, by omega, s.erase s.sup,
    fun j hj => (hs j (Multiset.mem_of_mem_erase hj)).1, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos s.sup)
  rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase mem, he]
  have eq := Nat.factorial_mul_descFactorial (Nat.sub_le k s.sup)
  rw [Nat.sub_sub_self m.le] at eq
  exact eq.symm

/-- Size and valuation constraints on every long enough terminal block. -/
theorem block_gap {k g : ℕ} (hk : 3 ≤ k) (hg : 2*g ≤ k)
    (hj : IsJordanPolya (k.descFactorial g)) :
    let N := Nat.log 2 k + 1
    let T := Nat.log 2 N + 1
    64 ≤ N → g ≤ T+6 ∧ (N-2)*g ≤ (T+2)*((k.descFactorial g).factorization 2) := by
  intro N T hn
  let B := max 256 (g+2*N)
  have gn : g ≤ k := by omega
  have high : k < 2^N := Nat.lt_pow_succ_log_self (by decide) k
  have low : 2^(N-1) ≤ k := Nat.pow_log_le_self _ (by omega)
  have val := spend gn
  have cost := (block_bound hk gn hj).1
  have ub := coarse (by omega : 1 ≤ N) hg (rfl : B = max 256 (g+2*N)) high
    (cost.trans (Nat.pow_le_pow_right (by unfold B; omega : 0 < B) val))
  exact short hn low hg ub rfl cost val


/-- Bounded block search, with the factorization of k! removed. -/
def H1 : Prop :=
  ∀ k g : ℕ, 3 ≤ g → 2*g ≤ k → k ≠ 9 → k ≠ 10 → ¬ (k-1).Prime →
    let N := Nat.log 2 k + 1
    let A := k.descFactorial g
    N < 64 → g ≤ 256*N^2 →
    (∀ q : ℕ, q.Prime → q ∣ A → q ≤ g+2*N) →
    A.factorization 2 ≤ g+N → A ≤ max 256 (g+2*N) ^ (A.factorization 2) →
    IsJordanPolya A → IsJordanPolya k

/-- Only doubly logarithmic gaps, with a large power of two in the block. -/
def H2 : Prop :=
  ∀ k g : ℕ, 3 ≤ g → 2*g ≤ k → ¬ (k-1).Prime →
    let N := Nat.log 2 k + 1
    let T := Nat.log 2 N + 1
    let A := k.descFactorial g
    64 ≤ N → g ≤ T+6 →
    (∀ q : ℕ, q.Prime → q ∣ A → q ≤ g+2*N) →
    A.factorization 2 ≤ g+N → (N-2)*g ≤ (T+2)*(A.factorization 2) →
    IsJordanPolya A → IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a001013_R1_H2_R2.H3 := by
  intro small large k s hk h9 h10 hs he h₁ h₂ np
  obtain ⟨g,hl,hg,hj⟩ := strip hk hs he h₁ h₂
  let N := Nat.log 2 k + 1
  let B := max 256 (g+2*N)
  have gn : g ≤ k := by omega
  have val := spend gn
  obtain ⟨cost,smooth⟩ := block_bound hk gn hj
  rcases lt_or_ge N 64 with l|l
  · have high : k < 2^N := Nat.lt_pow_succ_log_self (by decide) k
    have ub := coarse (by unfold N; omega : 1 ≤ N) hg (rfl : B = max 256 (g+2*N)) high
      (cost.trans (Nat.pow_le_pow_right (by unfold B; omega : 0 < B) val))
    exact small k g hl hg h9 h10 np l ub smooth val cost hj
  obtain ⟨tiny,heavy⟩ := block_gap hk hg hj l
  exact large k g hl hg np l tiny smooth val heavy hj

end OMA.R_oeis_a001013_R1_H2_R2_H3_R1
