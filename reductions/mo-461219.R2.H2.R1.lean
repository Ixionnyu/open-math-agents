import OMAReductions.R_mo_461219_R2

/-!
For a prime divisor p of n = m*p in a counterexample, the interval
p ≤ m < 2p forces a *doubled* prime repunit pattern. In particular
3m+1 ≥ 4p there. Together with the undoubled pattern below p this
settles all products of two distinct primes. The theorem semiprime is
unconditional. The remaining large-prime cases lose one full block of
the divisor sum and are equivalent to explicit tests on two smaller
factors. In the other case every prime divisor p satisfies 2p² ≤ n.
-/

namespace OMA.R_mo_461219_R2_H2_R1

open Finset

/-- All prime divisors lie below the new cutoff. -/
def H1 : Prop := ∀ m p : ℕ, p.Prime → 2*p ≤ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) → ¬ IsPrimePow (m*p) →
    m*p*Nat.totient (2*(m*p)) ∣
      (∑ d ∈ (2*(m*p)-1).divisors, d) * (∑ d ∈ (2*(m*p)+1).divisors, d) →
    (2*(m*p)-1).Prime

/-- The lower neighbour contains the repunit block. -/
def H2 : Prop := ∀ m p a r e : ℕ, 1 < m → ¬ m.Prime → p.Prime → m < 2*p →
    (a = 1 ∨ a = 2) → r.Prime → 3 ≤ r → 2 ≤ e → (e+1).Prime →
    p = ∑ i ∈ range (e+1), r^i → 2*m+(r-1) = 2*a*r^e →
    ¬ m*Nat.totient (2*m)*(p-1) ∣
      (∑ d ∈ (2*a*p-r).divisors, d) * (∑ d ∈ (2*(m*p)+1).divisors, d)

/-- The upper neighbour contains the repunit block. -/
def H3 : Prop := ∀ m p a r e : ℕ, 1 < m → ¬ m.Prime → p.Prime → m < 2*p →
    (a = 1 ∨ a = 2) → r.Prime → 3 ≤ r → 2 ≤ e → (e+1).Prime →
    p = ∑ i ∈ range (e+1), r^i → 2*m = 2*a*r^e+(r-1) →
    m*Nat.totient (2*m)*(p-1) ∣
      (∑ d ∈ (2*a*p+r).divisors, d) * (∑ d ∈ (2*(m*p)-1).divisors, d) →
    (2*(m*p)-1).Prime

section Blocks

-- Reuse the block analysis and the case m < p, through unbalanced_shape.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06eb8193030a1bf2d0de6d01cb0b27561e53c95b/reductions/mo-461219.R3.lean (via LTS Wiki)
theorem select_block {value prime : ℕ} (positive : 0 < value) (primality : prime.Prime)
    (divides : prime ∣ ∑ d ∈ value.divisors, d) :
    ∃ base exponent rest : ℕ, base.Prime ∧ 0 < exponent ∧ 0 < rest ∧ ¬ base ∣ rest ∧
      rest*base^exponent = value ∧ prime ∣ ∑ index ∈ range (exponent+1), base^index := by
  rw [Nat.sum_divisors positive.ne'] at divides
  obtain ⟨base,inside,block⟩ := primality.prime.exists_mem_finset_dvd divides
  have bp := Nat.prime_of_mem_primeFactors inside
  have exactValue := Nat.ordProj_mul_ordCompl_eq_self value base
  change base^value.factorization base * (value / base^value.factorization base) = value at exactValue
  refine ⟨base,value.factorization base,value / base^value.factorization base,bp,
    bp.factorization_pos_of_dvd positive.ne' (Nat.dvd_of_mem_primeFactors inside),?_,
    Nat.not_dvd_ordCompl bp positive.ne',by simpa [Nat.mul_comm] using exactValue,block⟩
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero,mul_zero] at exactValue
  omega

private theorem residues {cofactor prime base exponent rest : ℕ}
    (divides : prime ∣ ∑ index ∈ range (exponent+1), base^index)
    (side : rest*base^exponent+1 = 2*(cofactor*prime) ∨ rest*base^exponent = 2*(cofactor*prime)+1) :
    (rest*base^exponent+1 = 2*(cofactor*prime) ∧ prime ∣ rest+base) ∨
    (rest*base^exponent = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD prime]) := by
  have zero : (∑ index ∈ range (exponent+1), (base : ZMod prime)^index) = 0 := by
    simpa only [Nat.cast_sum,Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ prime).2 divides
  have geom := geom_sum_mul (base : ZMod prime) (exponent+1)
  rw [zero,zero_mul] at geom
  have power : (base : ZMod prime)^(exponent+1) = 1 := by linear_combination -geom
  have cancel : (rest : ZMod prime)*base^exponent*base = rest := by rw [mul_assoc,← pow_succ,power,mul_one]
  rcases side with minus | plus
  · left; refine ⟨minus,(ZMod.natCast_eq_zero_iff _ prime).mp ?_⟩
    have sign : (rest : ZMod prime)*base^exponent+1 = 0 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,ZMod.natCast_self,mul_zero] using congrArg (fun value : ℕ => (value : ZMod prime)) minus
    rw [Nat.cast_add]
    calc
      _ = (rest : ZMod prime)*base^exponent*base+base := by rw [cancel]
      _ = ((rest : ZMod prime)*base^exponent+1)*base := by ring
      _ = 0 := by rw [sign,zero_mul]
  · right; refine ⟨plus,(ZMod.natCast_eq_natCast_iff _ _ prime).mp ?_⟩
    have sign : (rest : ZMod prime)*base^exponent = 1 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,ZMod.natCast_self,mul_zero,zero_add] using congrArg (fun value : ℕ => (value : ZMod prime)) plus
    calc (rest : ZMod prime) = (rest : ZMod prime)*base^exponent*base := cancel.symm
         _ = base := by rw [sign,one_mul]

private theorem split_neighbors {number : ℕ} (positive : 1 < number) :
    (∑ d ∈ (4*number^2-1).divisors, d) = (∑ d ∈ (2*number-1).divisors, d)*(∑ d ∈ (2*number+1).divisors, d) := by
  have lower : 1 ≤ 2*number := by omega
  have upper : 1 ≤ 4*number^2 := by nlinarith [show 0 < number^2 by positivity]
  have square : 4*number^2-1 = (2*number-1)*(2*number+1) := by
    zify [lower,upper]; ring
  have twin : (2*number-1).Coprime (2*number+1) := by
    apply Nat.coprime_of_dvd
    intro divisor primality left right
    have diff := Nat.dvd_sub right left
    rw [show 2*number+1-(2*number-1)=2 by omega] at diff
    have eq := (Nat.prime_dvd_prime_iff_eq primality Nat.prime_two).mp diff
    subst divisor; omega
  rw [square,twin.sum_divisors_mul]

private theorem totient_scale {number : ℕ} (positive : 0 < number) :
    Nat.totient (2*number^2) = number*Nat.totient (2*number) := by
  have support : ((2*number)*number).primeFactors = (2*number).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) positive.ne']
    exact Finset.union_eq_left.mpr (Nat.primeFactors_mono (dvd_mul_left number 2) (by positivity))
  have congr := Nat.totient_mul_prod_primeFactors ((2*number)*number)
  have base := Nat.totient_mul_prod_primeFactors (2*number)
  rw [support] at congr
  rw [show 2*number^2 = (2*number)*number by ring]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < ∏ p ∈ (2*number).primeFactors, p from Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  rw [congr]
  conv_rhs => rw [mul_assoc,base]
  ring

private theorem simple_residues {cofactor prime base rest : ℕ} (next : prime ∣ base+1)
    (side : (rest*base+1 = 2*(cofactor*prime) ∧ prime ∣ rest+base) ∨
      (rest*base = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD prime])) :
    (rest*base+1 = 2*(cofactor*prime) ∧ rest ≡ 1 [MOD prime]) ∨
      (rest*base = 2*(cofactor*prime)+1 ∧ prime ∣ rest+1) := by
  have zbase : (base : ZMod prime)+1 = 0 := by simpa using (ZMod.natCast_eq_zero_iff _ prime).2 next
  rcases side with ⟨left,dvd_sum⟩ | ⟨right,equal⟩
  · left; refine ⟨left,(ZMod.natCast_eq_natCast_iff rest 1 prime).mp ?_⟩
    have zrest : (rest : ZMod prime)+base = 0 := by simpa using (ZMod.natCast_eq_zero_iff _ prime).2 dvd_sum
    simp only [Nat.cast_one]; linear_combination zrest-zbase
  · right; refine ⟨right,(ZMod.natCast_eq_zero_iff _ prime).mp ?_⟩
    simpa only [Nat.cast_add,Nat.cast_one,(ZMod.natCast_eq_natCast_iff _ _ prime).mpr equal] using zbase

private theorem find_block {cofactor prime : ℕ} (positive : 1 < cofactor*prime) (primality : prime.Prime)
    (covered : prime ∣
      (∑ d ∈ (2*(cofactor*prime)-1).divisors, d)*(∑ d ∈ (2*(cofactor*prime)+1).divisors, d)) :
    ∃ base exponent rest : ℕ, base.Prime ∧ 0 < exponent ∧ 0 < rest ∧ ¬ base ∣ rest ∧
      (prime ∣ ∑ index ∈ range (exponent+1), base^index) ∧
      (rest*base^exponent+1 = 2*(cofactor*prime) ∨ rest*base^exponent = 2*(cofactor*prime)+1) := by
  rcases primality.dvd_mul.mp covered with minus | plus
  · obtain ⟨base,exponent,rest,bp,ep,rp,fresh,eq,divides⟩ := select_block (by omega : 0 < 2*(cofactor*prime)-1) primality minus
    exact ⟨base,exponent,rest,bp,ep,rp,fresh,divides,Or.inl (by omega)⟩
  · obtain ⟨base,exponent,rest,bp,ep,rp,fresh,eq,divides⟩ := select_block (by omega : 0 < 2*(cofactor*prime)+1) primality plus
    exact ⟨base,exponent,rest,bp,ep,rp,fresh,divides,Or.inr eq⟩

private theorem first_multiple {value modulus : ℕ} (vp : 0 < value) (small : value < 2*modulus)
    (divides : modulus ∣ value) : value = modulus := by
  obtain ⟨quotient,rfl⟩ := divides
  have nonzero : quotient ≠ 0 := by rintro rfl; simp at vp
  by_cases once : quotient=1
  · simp [once]
  · have := Nat.mul_le_mul_left modulus (show 2 ≤ quotient by omega); omega

private theorem triple_bound {base exponent : ℕ} (size : 3 ≤ base) :
    2*(∑ index ∈ range (exponent+1), base^index) < 3*base^exponent := by
  induction exponent with
  | zero => simp
  | succ exponent ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_left (base^exponent) size]

private theorem geometric_identity {base exponent : ℕ} (positive : 1 ≤ base) :
    (∑ index ∈ range (exponent+1), base^index)*(base-1)+1 = base*base^exponent := by
  have equation := geom_sum_mul_add (base-1) (exponent+1)
  rw [Nat.sub_add_cancel positive,pow_succ,mul_comm (base^exponent) base] at equation
  exact equation

private theorem repunit_bound_int {prime base rest power total : ℤ}
    (bp : 2 ≤ base) (below : base < prime) (outside : base < rest) (sides : 2*prime ≤ rest+base)
    (size : rest*power+2*prime ≤ 2*prime*prime+1) (geom : total*(base-1)+1 = base*power) : total < 2*prime := by
  by_contra! high
  have first := mul_le_mul_of_nonneg_right high (show 0 ≤ rest*(base-1) by apply mul_nonneg <;> omega)
  have second := mul_le_mul_of_nonneg_right sides (show 0 ≤ 2*prime*(base-1) by apply mul_nonneg <;> omega)
  have third := mul_le_mul_of_nonneg_right size (show 0 ≤ base by omega)
  have identity := congrArg (rest*·) geom
  have correction : 0 ≤ 2*prime*(base-2)*(prime-base) := by apply mul_nonneg <;> first | apply mul_nonneg <;> omega | omega
  nlinarith only [first,second,third,identity,correction,outside]

theorem unbalanced_block {cofactor prime base exponent rest : ℕ}
    (apos : 0 < cofactor) (unbalanced : cofactor < prime) (primality : prime.Prime) (bp : base.Prime)
    (ep : 0 < exponent) (rp : 0 < rest) (fresh : ¬ base ∣ rest)
    (composite : ¬ (2*(cofactor*prime)-1).Prime)
    (divides : prime ∣ ∑ index ∈ range (exponent+1), base^index)
    (side : rest*base^exponent+1 = 2*(cofactor*prime) ∨ rest*base^exponent = 2*(cofactor*prime)+1) :
    3 ≤ base ∧ 2 ≤ exponent ∧ prime = ∑ index ∈ range (exponent+1), base^index ∧
    (2*cofactor+(base-1) = 2*base^exponent ∨ 2*cofactor = 2*base^exponent+(base-1)) := by
  have not_two : prime ≠ 2 := by
    rintro rfl; have one : cofactor=1 := by omega
    exact composite (by rw [one]; decide)
  have cop := Nat.coprime_two_left.mpr (primality.odd_of_ne_two not_two)
  have wordOdd : Odd (rest*base^exponent) := Nat.odd_iff.mpr (by rcases side with minus | plus <;> omega)
  have ⟨restOdd,powOdd⟩ := Nat.odd_mul.mp wordOdd
  have baseOdd := (Nat.odd_pow_iff ep.ne').mp powOdd
  have rm := Nat.odd_iff.mp restOdd
  have qm := Nat.odd_iff.mp baseOdd
  have q3 : 3 ≤ base := by have := bp.two_le; omega
  have delta := Nat.mul_le_mul_right prime (show cofactor+1 ≤ prime by omega)
  have nearby : rest*base^exponent ≤ 2*(cofactor*prime)+1 := by rcases side with minus | plus <;> omega
  have size : rest*base^exponent+2*prime ≤ 2*prime*prime+1 := by nlinarith only [nearby,delta]
  have signs := residues divides side
  have repeated : 2 ≤ exponent := by
    by_contra tiny
    have once : exponent=1 := by omega
    subst exponent
    have next : prime ∣ base+1 := by simpa [Finset.sum_range_succ,add_comm] using divides
    have big := Nat.le_of_dvd (by omega : 0 < base+1) (cop.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ base+1) next)
    rw [pow_one] at size
    have small : rest < prime := by
      by_contra high
      have first := Nat.mul_le_mul_right base (show prime ≤ rest by omega)
      have second := Nat.mul_le_mul_left prime big
      nlinarith only [first,second,size,primality.one_lt]
    rcases simple_residues next (by simpa only [pow_one] using signs) with ⟨near,same⟩ | ⟨_,hit⟩
    · have equal := same.eq_of_lt_of_lt small primality.one_lt
      rw [equal,one_mul] at near
      exact composite ((show 2*(cofactor*prime)-1 = base by omega) ▸ bp)
    · have := Nat.le_of_dvd (by omega : 0 < rest+1) (cop.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ rest+1) hit)
      omega
  refine ⟨q3,repeated,?_⟩
  have square := Nat.pow_le_pow_right bp.pos repeated
  have whole : base^2 ≤ rest*base^exponent := square.trans (Nat.le_mul_of_pos_left _ rp)
  have qsmall : base < 2*prime := by
    by_contra high
    have := Nat.mul_self_le_mul_self (show 2*prime ≤ base by omega)
    nlinarith only [this,whole,size,primality.two_le,sq_nonneg (prime : ℤ)]
  have doubledSigns : (rest*base^exponent+1 = 2*(cofactor*prime) ∧ 2*prime ∣ rest+base) ∨
      (rest*base^exponent = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD 2*prime]) := by
    rcases signs with ⟨minus,same⟩ | ⟨plus,same⟩
    · exact Or.inl ⟨minus,cop.mul_dvd_of_dvd_of_dvd (by omega) same⟩
    · exact Or.inr ⟨plus,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨show rest%2=base%2 by omega,same⟩⟩
  have minsum : 2*prime ≤ rest+base := by
    rcases doubledSigns with ⟨_,mult⟩ | ⟨_,same⟩
    · exact Nat.le_of_dvd (by omega) mult
    · by_contra low
      have equal := same.eq_of_lt_of_lt (by omega) qsmall
      exact fresh (equal.symm ▸ dvd_refl base)
  have below : base < prime := by
    by_contra high
    have pp := Nat.mul_self_le_mul_self (show prime ≤ base by omega)
    by_cases many : 2 ≤ rest
    · have bigger := Nat.mul_le_mul many square
      nlinarith only [pp,bigger,size,primality.two_le]
    · have one : rest=1 := by omega
      rw [one,one_mul] at size
      rw [one] at minsum
      have bigger := Nat.mul_self_le_mul_self minsum
      nlinarith only [bigger,size,square,qsmall,primality.two_le,Nat.mul_le_mul_left prime primality.two_le]
  have outside : base < rest := by omega
  let total := ∑ index ∈ range (exponent+1), base^index
  have geom : total*(base-1)+1 = base*base^exponent := geometric_identity (by omega)
  have totpos : 0 < total := geom_sum_pos (Nat.zero_le _) (by omega)
  have short : total < 2*prime := by
    zify [show 1 ≤ base by omega] at geom size ⊢
    exact repunit_bound_int (by exact_mod_cast bp.two_le) (by exact_mod_cast below)
      (by exact_mod_cast outside) (by exact_mod_cast minsum) size geom
  have equal_total := first_multiple totpos short divides
  refine ⟨equal_total.symm,?_⟩
  rw [equal_total] at geom
  have growth : 2*prime < 3*base^exponent := by simpa only [← equal_total,total] using triple_bound (exponent := exponent) q3
  have mult := Nat.mul_lt_mul_of_pos_left growth rp
  have restBound : rest ≤ 3*cofactor := by
    by_contra high
    have highProduct := Nat.mul_le_mul_right prime (show 3*cofactor+1 ≤ rest by omega)
    nlinarith only [mult,nearby,highProduct,primality.two_le]
  rcases doubledSigns with ⟨minus,hit⟩ | ⟨plus,same⟩
  · left
    have outer := first_multiple (by omega : 0 < rest+base) (by omega : rest+base < 2*(2*prime)) hit
    apply Nat.eq_of_mul_eq_mul_right primality.pos
    nlinarith only [congrArg (·*base^exponent) outer,minus,geom]
  · right
    have lower : 2*prime ≤ rest := by
      by_contra low
      have equal := same.eq_of_lt_of_lt (by omega) qsmall
      exact fresh (equal.symm ▸ dvd_refl base)
    change rest%(2*prime) = base%(2*prime) at same
    rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt (show rest-2*prime < 2*prime by omega),Nat.mod_eq_of_lt qsmall] at same
    have outer : rest=2*prime+base := by omega
    apply Nat.eq_of_mul_eq_mul_right primality.pos
    nlinarith only [congrArg (·*base^exponent) outer,plus,geom]

private theorem repunit_product (base length copies : ℕ) :
    (∑ index ∈ range (length*copies), base^index) =
    (∑ index ∈ range length, base^index)*(∑ index ∈ range copies,(base^length)^index) := by
  induction copies with
  | zero => simp
  | succ copies ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp_rw [pow_add]
    rw [← Finset.mul_sum,pow_mul]; ring

private theorem prime_repunit_length {base length : ℕ} (positive : 0 < base) (large : 2 ≤ length)
    (primality : Nat.Prime (∑ index ∈ range length, base^index)) : length.Prime := by
  have bigger (value width : ℕ) (vp : 0 < value) (wp : 2 ≤ width) : 1 < ∑ index ∈ range width, value^index := by
    have enough := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono wp) (f := fun index => value^index) (fun _ _ _ => Nat.zero_le _)
    simpa [sum_range_succ] using (show 1 < ∑ index ∈ range 2, value^index by simp [sum_range_succ]; omega).trans_le enough
  obtain ⟨factor,fp,divides⟩ := Nat.exists_prime_and_dvd (show length ≠ 1 by omega)
  obtain ⟨copies,shape⟩ := divides
  by_cases once : copies=1
  · rw [shape,once,mul_one]; exact fp
  · have two : 2 ≤ copies := by
      have nz : copies ≠ 0 := by rintro rfl; simp at shape; omega
      omega
    rw [shape,repunit_product] at primality
    exact False.elim (Nat.not_prime_mul (bigger base factor positive fp.two_le).ne'
      (bigger (base^factor) copies (by positivity) two).ne' primality)

theorem unbalanced_shape {cofactor prime : ℕ} (apos : 0 < cofactor) (unbalanced : cofactor < prime)
    (primality : prime.Prime) (composite : ¬ (2*(cofactor*prime)-1).Prime)
    (condition : prime ∣ ∑ d ∈ (4*(cofactor*prime)^2-1).divisors, d) :
    ∃ base exponent : ℕ, base.Prime ∧ 3 ≤ base ∧ 2 ≤ exponent ∧ (exponent+1).Prime ∧
    prime = ∑ index ∈ range (exponent+1), base^index ∧
    (2*cofactor+(base-1) = 2*base^exponent ∨ 2*cofactor = 2*base^exponent+(base-1)) := by
  have positive : 1 < cofactor*prime := by nlinarith only [Nat.mul_le_mul_right prime (show 1 ≤ cofactor by omega),primality.one_lt]
  rw [split_neighbors positive] at condition
  obtain ⟨base,exponent,rest,bp,ep,rp,fresh,divides,side⟩ := find_block positive primality condition
  have ⟨q3,e2,equal,pattern⟩ := unbalanced_block apos unbalanced primality bp ep rp fresh composite divides side
  exact ⟨base,exponent,bp,q3,e2,prime_repunit_length bp.pos (by omega) (equal ▸ primality),equal,pattern⟩

-- End of the reused lemmas. We now treat the range p ≤ m < 2p.


private theorem full_not_double_sum {prime base exponent : ℕ} (primality : prime.Prime)
    (q3 : 3 ≤ base) (odd : base % 2 = 1) (below : base < prime) :
    (∑ index ∈ range (exponent+1), base^index) ≠ 2*prime := by
  intro eq
  have one : (base : ZMod 2) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff base 1 2).mpr
      (show base ≡ 1 [MOD 2] from odd)
  have even : 2 ∣ exponent+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have zero := (ZMod.natCast_eq_zero_iff _ 2).mpr (show
        2 ∣ ∑ index ∈ range (exponent+1), base^index from eq.symm ▸ dvd_mul_right _ _)
    simpa [one] using zero
  obtain ⟨copies,shape⟩ := even
  have first : (∑ index ∈ range 2, base^index) = base+1 := by
    simp [sum_range_succ,add_comm]
  rw [shape,repunit_product,first] at eq
  obtain ⟨d,hd⟩ : 2 ∣ base+1 := by omega
  have dd : d ∣ prime := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by decide)
    rw [← eq,← hd]
    exact dvd_mul_right _ _
  rcases (Nat.dvd_prime primality).mp dd with h|h <;> omega


/-- With exponent one the residual factor cannot be one on the minus
side. Two distinct odd factors each at least 2p−1 are then too large. -/
private theorem full_first {cofactor prime base rest : ℕ}
    (p23 : 23 ≤ prime) (cop : Nat.Coprime 2 prime)
    (bp : base.Prime) (rp : 0 < rest) (rm : rest % 2 = 1) (qm : base % 2 = 1)
    (fresh : ¬ base ∣ rest) (composite : ¬ (2*(cofactor*prime)-1).Prime)
    (next : prime ∣ base+1) (size : rest*base+1 < 4*prime^2)
    (signs : (rest*base+1 = 2*(cofactor*prime) ∧ prime ∣ rest+base) ∨
      (rest*base = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD prime])) : False := by
  have big := Nat.le_of_dvd (by omega : 0 < base+1)
    (cop.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ base+1) next)
  have byRest : 2*prime ≤ rest+1 := by
    rcases simple_residues next signs with ⟨near,same⟩ | ⟨_,hit⟩
    · have hs : rest ≡ 1 [MOD 2*prime] :=
        (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨show rest%2 = 1%2 by omega,same⟩
      by_contra low
      have he := hs.eq_of_lt_of_lt (by omega) (by omega)
      rw [he,one_mul] at near
      exact composite ((show 2*(cofactor*prime)-1 = base by omega) ▸ bp)
    · exact Nat.le_of_dvd (by omega : 0 < rest+1)
        (cop.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ rest+1) hit)
  have ne : rest ≠ base := by rintro rfl; exact fresh (dvd_refl _)
  have hsub : 2*prime-1+1 = 2*prime := Nat.sub_add_cancel (by omega)
  have hh : (2*prime-1)*(2*prime+1) ≤ rest*base := by
    by_cases h : 2*prime+1 ≤ base
    · exact Nat.mul_le_mul (by omega) h
    · rw [mul_comm rest]
      exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [hh,size,congrArg (·*(2*prime+1)) hsub]

/-- At the extreme base 2p−1, a singleton residual factor would force
exponent two. Its sum is 1 modulo p. -/
private theorem full_rest {p r e y : ℕ} (p23 : 23 ≤ p) (rp : 0 < r)
    (e2 : 2 ≤ e) (odd : y%2=1) (size : y*r^e+1 < 4*p^2)
    (minsum : 2*p ≤ y+r) (divides : p ∣ ∑ i ∈ range (e+1), r^i) : 3 ≤ y := by
  by_contra small
  have one : y=1 := by omega
  rw [one,one_mul] at size
  have square := Nat.pow_le_pow_right rp e2
  have he : 2*p = r+1 := by
    by_contra h
    have hh := Nat.mul_self_le_mul_self (show 2*p ≤ r by omega)
    nlinarith only [hh,square,size]
  have two : e=2 := by
    by_contra h
    have hcube := Nat.pow_le_pow_right rp (show 3 ≤ e by omega)
    have hsq := Nat.mul_self_le_mul_self (show 2*p ≤ r+1 by omega)
    have hg := Nat.mul_le_mul_right (r^2) (show 2 ≤ r by omega)
    have hr := Nat.mul_le_mul_right r (show 3 ≤ r by omega)
    nlinarith only [hcube,hsq,hg,hr,size]
  subst e
  have hs : (∑ i ∈ range (2+1), r^i) = r*(r+1)+1 := by
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
    ring
  rw [hs] at divides
  have hd : p ∣ r*(r+1) := dvd_mul_of_dvd_right (he ▸ dvd_mul_left p 2) _
  have bad := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_iff_right hd).mpr divides)
  omega

/-- The extra factor y ≥ 3 and the lower bound y+r ≥ 2p successively
give r < p, 2r < p, 3r < p. -/
private theorem full_scales {p r y R : ℕ} (p23 : 23 ≤ p) (by3 : 3 ≤ y)
    (square : r^2 ≤ R) (size : y*R+1 < 4*p^2) (minsum : 2*p ≤ y+r) :
    3*r < p := by
  have below : r < p := by
    by_contra h
    have hsq := Nat.mul_self_le_mul_self (show p ≤ r by omega)
    have hy : y=3 := by
      by_contra h
      have hh := Nat.mul_le_mul (show 4 ≤ y by omega) square
      nlinarith only [hh,hsq,size]
    rw [hy] at size
    have hbig := Nat.mul_self_le_mul_self (show 2*p ≤ r+3 by omega)
    have h9 := Nat.mul_le_mul_right r (show 9 ≤ r by omega)
    nlinarith only [hbig,size,h9,square,show 1 ≤ r by omega]
  have low : 2*r < p := by
    by_contra h
    have hsq := Nat.mul_self_le_mul_self (show p ≤ 2*r by omega)
    have hb : p*p ≤ 4*R := by nlinarith only [hsq,square]
    have hbig := Nat.mul_le_mul (show 16 ≤ p by omega) hb
    have hcap := Nat.mul_le_mul_right R (show p ≤ y by omega)
    nlinarith only [hbig,hcap,size]
  by_contra h
  have h8 : 8*p ≤ 3*R := by
    have hprod := Nat.mul_le_mul (show 8 ≤ r by omega) (show p ≤ 3*r by omega)
    nlinarith only [hprod,square]
  have hbig := Nat.mul_le_mul (show 3*p ≤ 2*y by omega) h8
  nlinarith only [hbig,size]

/-- Every multiple of p except p itself is excluded. Four times p is
already too large, and for three times p we also use the sharper geometric
bound for r ≥ 5 and the residue of the sum modulo three for r = 3. -/
private theorem full_sum {p r y e : ℕ} (primality : p.Prime)
    (q3 : 3 ≤ r) (odd : r % 2 = 1) (low : 3*r < p)
    (size : y*r^e+1 < 4*p^2) (minsum : 2*p ≤ y+r)
    (divides : p ∣ ∑ index ∈ range (e+1), r^index) :
    (∑ index ∈ range (e+1), r^index) = p := by
  let S := ∑ index ∈ range (e+1), r^index
  have geom : S*(r-1)+1 = r*r^e := geometric_identity (by omega)
  have short : S < 4*p := by
    have triple : 2*S < 3*r^e := triple_bound q3
    by_contra big
    have h := Nat.mul_le_mul (show 5*p ≤ 3*y by omega) (show 8*p ≤ 3*r^e by omega)
    nlinarith only [h,size]
  have pos : 0 < S := geom_sum_pos (Nat.zero_le _) (by omega)
  have not_two : S ≠ 2*p := full_not_double_sum primality q3 odd (by omega)
  have not_three : S ≠ 3*p := by
    intro he
    rw [he] at geom
    by_cases three : r=3
    · rw [three] at geom
      norm_num at geom
      omega
    have hq : 5 ≤ r := by omega
    have h5 : 12*p ≤ 5*r^e := by
      by_contra hl
      have hg := Nat.mul_le_mul_left (3*p-r^e) hq
      have hr : r-1+1 = r := Nat.sub_add_cancel (by omega)
      have hd : 3*p-r^e+r^e = 3*p := Nat.sub_add_cancel (by omega)
      nlinarith only [hg,geom,congrArg (3*p*·) hr,
        congrArg (·*r) hd,hd,hl]
    have h := Nat.mul_le_mul (show 5*p ≤ 3*y by omega) h5
    nlinarith only [h,size]
  change S = p
  obtain ⟨q,hq⟩ : p ∣ S := divides
  have qlt : q < 4 := by
    by_contra h
    have hs := Nat.mul_le_mul_left p (show 4 ≤ q by omega)
    omega
  interval_cases q <;> omega

/-- For R = r^e and p = 1+r+⋯+R, we have
6R + 4 − 4p − 2r = 2(r−3)(p−R−1). The bound is exact for base 3. -/
private theorem full_margin {p r R : ℕ} (q3 : 3 ≤ r) (short : R < p)
    (geom : p*(r-1)+1 = r*R) : 4*p+2*r ≤ 6*R+4 := by
  zify [show 1 ≤ r by omega] at geom ⊢
  nlinarith only [geom,mul_nonneg (show 0 ≤ (r:ℤ)-3 by omega)
    (show 0 ≤ (p:ℤ)-R-1 by omega)]

/-- The lifts y = 2pa ± r give 2m = 2aR ± (r−1).
The lower bound on m forces a ≥ 2 and the upper bound rules out a ≥ 3. -/
private theorem full_lift {m p r R a : ℕ} (notless : p ≤ m) (small : m < 2*p)
    (q3 : 3 ≤ r) (lower : R+(r+1) ≤ p) (geom : p*(r-1)+1 = r*R)
    (pattern : 2*m+(r-1) = 2*a*R ∨ 2*m = 2*a*R+(r-1)) : a=2 := by
  have margin := full_margin q3 (show R < p by omega) geom
  by_cases h : a<2
  · have hh := Nat.mul_le_mul_right R (show 2*a ≤ 2 by omega)
    omega
  by_contra hn
  have hh := Nat.mul_le_mul_right R (show 6 ≤ 2*a by omega)
  omega

private theorem full_lower {prime base exponent : ℕ} (repeated : 2 ≤ exponent)
    (equal_total : (∑ index ∈ range (exponent+1), base^index) = prime) :
    base^exponent + (base+1) ≤ prime := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono repeated)
    (f := fun i => base^i) (fun _ _ _ => Nat.zero_le _)
  have h' : base+1 ≤ ∑ i ∈ range exponent, base^i := by
    simpa [sum_range_succ,add_comm] using h
  rw [← equal_total,sum_range_succ,add_comm]
  exact Nat.add_le_add_right h' _

/-- Classification of prime-power blocks in the previously balanced regime
p ≤ m < 2p, using only the two neighbours and local geometric divisibility. -/
theorem full_block {cofactor prime base exponent rest : ℕ}
    (p23 : 23 ≤ prime) (notless : prime ≤ cofactor) (small : cofactor < 2*prime)
    (primality : prime.Prime) (bp : base.Prime) (ep : 0 < exponent) (rp : 0 < rest)
    (fresh : ¬ base ∣ rest) (composite : ¬ (2*(cofactor*prime)-1).Prime)
    (divides : prime ∣ ∑ index ∈ range (exponent+1), base^index)
    (side : rest*base^exponent+1 = 2*(cofactor*prime) ∨
      rest*base^exponent = 2*(cofactor*prime)+1) :
    3 ≤ base ∧ 2 ≤ exponent ∧ prime = ∑ index ∈ range (exponent+1), base^index ∧
      (2*cofactor+(base-1)=4*base^exponent ∨ 2*cofactor=4*base^exponent+(base-1)) := by
  have cop := Nat.coprime_two_left.mpr (primality.odd_of_ne_two (by omega))
  have wordOdd : Odd (rest*base^exponent) := Nat.odd_iff.mpr (by omega)
  have ⟨restOdd,powOdd⟩ := Nat.odd_mul.mp wordOdd
  have baseOdd := (Nat.odd_pow_iff ep.ne').mp powOdd
  have rm := Nat.odd_iff.mp restOdd
  have qm := Nat.odd_iff.mp baseOdd
  have q3 : 3 ≤ base := by have := bp.two_le; omega
  have nearby : rest*base^exponent ≤ 2*(cofactor*prime)+1 := by omega
  have size : rest*base^exponent+1 < 4*prime^2 := by
    nlinarith only [nearby,Nat.mul_le_mul_right prime (show cofactor+1 ≤ 2*prime by omega),p23]
  have signs := residues divides side
  have repeated : 2 ≤ exponent := by
    by_contra tiny
    have once : exponent=1 := by omega
    subst exponent
    have next : prime ∣ base+1 := by simpa [sum_range_succ,add_comm] using divides
    rw [pow_one] at size
    exact full_first p23 cop bp rp rm qm fresh composite next size (by simpa only [pow_one] using signs)
  have doubledSigns : (rest*base^exponent+1 = 2*(cofactor*prime) ∧ 2*prime ∣ rest+base) ∨
      (rest*base^exponent = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD 2*prime]) := by
    rcases signs with ⟨minus,same⟩ | ⟨plus,same⟩
    · exact Or.inl ⟨minus,cop.mul_dvd_of_dvd_of_dvd (by omega) same⟩
    · exact Or.inr ⟨plus,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp
        ⟨show rest%2=base%2 by omega,same⟩⟩
  have minsum : 2*prime ≤ rest+base := by
    rcases doubledSigns with ⟨_,mult⟩ | ⟨_,same⟩
    · exact Nat.le_of_dvd (by omega) mult
    · by_contra low
      have equal := same.eq_of_lt_of_lt (by omega) (by omega)
      exact fresh (equal.symm ▸ dvd_refl base)
  have by3 := full_rest p23 bp.pos repeated rm size minsum divides
  have square := Nat.pow_le_pow_right bp.pos repeated
  have low := full_scales p23 by3 square size minsum
  have equal_total := full_sum primality q3 qm low size minsum divides
  refine ⟨q3,repeated,equal_total.symm,?_⟩
  have geom := geometric_identity (exponent := exponent) (show 1 ≤ base by omega)
  rw [equal_total] at geom
  have lower := full_lower repeated equal_total
  rcases doubledSigns with ⟨minus,a,outer⟩ | ⟨plus,same⟩
  · have h : 2*cofactor+(base-1) = 2*a*base^exponent := by
      apply Nat.eq_of_mul_eq_mul_right primality.pos
      nlinarith only [congrArg (·*base^exponent) outer,minus,geom]
    have ha := full_lift notless small q3 lower geom (Or.inl h)
    subst a
    exact Or.inl h
  · have br : base ≤ rest := by omega
    obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' br).mp same.symm
    have outer : rest = 2*prime*a+base := by omega
    have h : 2*cofactor = 2*a*base^exponent+(base-1) := by
      apply Nat.eq_of_mul_eq_mul_right primality.pos
      nlinarith only [congrArg (·*base^exponent) outer,plus,geom]
    have ht := full_lift notless small q3 lower geom (Or.inr h)
    subst a
    exact Or.inr h

/-- The lower endpoint in the balanced interval is attained exactly at the
base-three solution on the minus side. -/
theorem full_threshold {cofactor prime base exponent : ℕ} (q3 : 3 ≤ base)
    (e2 : 2 ≤ exponent) (he : prime = ∑ index ∈ range (exponent+1), base^index)
    (pattern : 2*cofactor+(base-1)=4*base^exponent ∨ 2*cofactor=4*base^exponent+(base-1)) :
    4*prime ≤ 3*cofactor+1 ∧
      (4*prime = 3*cofactor+1 ↔ base=3 ∧ 2*cofactor+(base-1)=4*base^exponent) := by
  have lower := full_lower e2 he.symm
  have geom := geometric_identity (exponent := exponent) (show 1 ≤ base by omega)
  rw [← he] at geom
  have margin := full_margin q3 (show base^exponent < prime by omega) geom
  refine ⟨by omega,fun _ => by omega,?_⟩
  rintro ⟨rfl,h⟩
  norm_num at geom h
  omega


private lemma sigma_paired {n : ℕ} (hn : 0 < n) (hb : n < 46^2) :
    (∑ d ∈ n.divisors, d) =
      Nat.rec (motive := fun _ => ℕ) 0 (fun d s => s +
        if n%d = 0 ∧ d ≤ n/d then d + (if d < n/d then n/d else 0) else 0) 46 := by
  have acc (f : ℕ → ℕ) (k : ℕ) : (∑ d ∈ range k, f d) =
      Nat.rec (motive := fun _ => ℕ) 0 (fun d s => s + f d) k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]
  have hsmall : (range 46).filter (fun d => n%d = 0 ∧ d ≤ n/d) =
      n.divisors.filter (fun d => d ≤ n/d) := by
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors, Nat.dvd_iff_mod_eq_zero]
    constructor
    · exact fun h => ⟨⟨h.2.1, hn.ne'⟩, h.2.2⟩
    · rintro ⟨⟨h,_⟩,hd⟩
      have hh := Nat.mul_le_mul_left d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr h)] at hh
      exact ⟨by nlinarith, h, hd⟩
  have hother (d : ℕ) (hd : d ∈ n.divisors) : n/d ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn.ne'⟩
  have hinv (d : ℕ) (hd : d ∈ n.divisors) : n/(n/d) = d :=
    Nat.div_eq_of_eq_mul_left (Nat.pos_of_mem_divisors (hother d hd))
      (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  rw [← acc (fun d => if n%d = 0 ∧ d ≤ n/d then d + (if d < n/d then n/d else 0) else 0),
    ← sum_filter, hsmall, sum_add_distrib, ← sum_filter,
    ← sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ n/d)]
  apply congrArg (_ + ·)
  apply sum_bij' (fun d _ => n/d) (fun d _ => n/d)
  · intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    rw [mem_filter, mem_filter, hinv d hd]
    exact ⟨⟨hother d hd, le_of_not_ge h⟩, lt_of_not_ge h⟩
  · intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    have hh := (mem_filter.mp hd).1
    rw [mem_filter, hinv d hh]
    exact ⟨hother d hh, not_le.mpr h⟩
  · exact fun d hd => hinv d (mem_filter.mp hd).1
  · exact fun d hd => hinv d (mem_filter.mp (mem_filter.mp hd).1).1
  · exact fun d hd => (hinv d (mem_filter.mp hd).1).symm

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
/-- The two exceptional pairs in the small-prime range are exactly
the two possible signs for the repunit 1+3+9. -/
theorem small_shape {m p : ℕ} (hp : p.Prime) (hlt : p < 23) (hm : p ≤ m)
    (hsize : m < 2*p) (composite : ¬ (2*(m*p)-1).Prime)
    (cond : p ∣ ∑ d ∈ (4*(m*p)^2-1).divisors, d) :
    ∃ r e : ℕ, r.Prime ∧ 3 ≤ r ∧ 2 ≤ e ∧ (e+1).Prime ∧
      p = ∑ i ∈ range (e+1), r^i ∧ (2*m+(r-1)=4*r^e ∨ 2*m=4*r^e+(r-1)) := by
  let s (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun d z => z +
    if n%d = 0 ∧ d ≤ n/d then d + (if d < n/d then n/d else 0) else 0) 46
  have ht : ∀ a : Fin 23, ∀ b : Fin 46, a.val.Prime → a.val ≤ b.val →
      b.val < 2*a.val → ¬ (2*(b.val*a.val)-1).Prime →
      a.val ∣ s (2*(b.val*a.val)-1) * s (2*(b.val*a.val)+1) →
      a.val = 13 ∧ (b.val = 17 ∨ b.val = 19) := by
    unfold s
    decide +kernel
  have hm' : m < 46 := by omega
  have hmp : 1 < m*p := by nlinarith [hp.two_le]
  have hbig : 2*(m*p)+1 < 46^2 := by nlinarith
  have hσ (n : ℕ) (hn : 0 < n) (hb : n < 46^2) : (∑ d ∈ n.divisors, d) = s n :=
    sigma_paired hn hb
  rw [split_neighbors hmp, hσ _ (show 0 < 2*(m*p)-1 by omega) (by omega),
    hσ _ (show 0 < 2*(m*p)+1 by omega) hbig] at cond
  have he : p = 13 ∧ (m = 17 ∨ m = 19) := ht ⟨p,hlt⟩ ⟨m,hm'⟩ hp hm hsize composite cond
  obtain ⟨rfl, h⟩ := he
  refine ⟨3, 2, ?_⟩
  rcases h with rfl | rfl <;> decide


/-- Classification of the previously unrestricted balanced interval. -/
theorem balanced_shape {p m : ℕ} (hp : p.Prime) (hm : p ≤ m) (small : m < 2*p)
    (bad : ¬ (2*(m*p)-1).Prime)
    (cond : p ∣ ∑ d ∈ (4*(m*p)^2-1).divisors, d) :
    ∃ r e : ℕ, r.Prime ∧ 3 ≤ r ∧ 2 ≤ e ∧ (e+1).Prime ∧
      p = ∑ i ∈ range (e+1), r^i ∧ (2*m+(r-1)=4*r^e ∨ 2*m=4*r^e+(r-1)) := by
  rcases lt_or_ge p 23 with h | h
  · exact small_shape hp h hm small bad cond
  have pos : 1 < m*p := by nlinarith [hp.one_lt]
  rw [split_neighbors pos] at cond
  obtain ⟨r,e,y,hr,he,hy,fresh,div,side⟩ := find_block pos hp cond
  obtain ⟨h3,h2,rep,shape⟩ := full_block h hm small hp hr he hy fresh bad div side
  have len := prime_repunit_length hr.pos (by omega) (rep ▸ hp)
  exact ⟨r,e,hr,h3,h2,len,rep,shape⟩



/-- The factor 4/3 in the balanced range comes from base three. -/
theorem balanced_bound {m p r e : ℕ} (hr : 3 ≤ r) (he : 2 ≤ e)
    (rep : p = ∑ i ∈ range (e+1), r^i)
    (shape : 2*m+(r-1)=4*r^e ∨ 2*m=4*r^e+(r-1)) :
    4*p ≤ 3*m+1 :=
  (full_threshold hr he rep shape).1

private theorem covers {n p : ℕ} (hn : 0 < n) (hd : p ∣ n)
    (hc : Nat.totient (2*n^2) ∣ ∑ d ∈ (4*n^2-1).divisors, d) :
    p ∣ ∑ d ∈ (4*n^2-1).divisors, d := by
  rw [totient_scale hn] at hc
  exact (dvd_mul_of_dvd_left hd _).trans hc



/-- In the prime-cofactor case the base is one modulo four. The only
exception to the ratio bound comes from the repunit 1+5+25. -/
theorem shape_ratio {cofactor prime base exponent : ℕ}
    (cq : cofactor.Prime) (bp : base.Prime) (b3 : 3 ≤ base) (e2 : 2 ≤ exponent)
    (len : (exponent+1).Prime) (rep : prime = ∑ index ∈ range (exponent+1), base^index)
    (shape : 2*cofactor+(base-1) = 2*base^exponent ∨ 2*cofactor = 2*base^exponent+(base-1)) :
    23 ≤ cofactor ∧ (10*prime ≤ 13*cofactor ∨ (prime=31 ∧ cofactor=23)) := by
  have geom : prime*(base-1)+1 = base*base^exponent := by
    have h := geom_sum_mul_add (base-1) (exponent+1)
    rw [Nat.sub_add_cancel bp.one_lt.le, pow_succ', ← rep] at h
    exact h
  have sq := Nat.pow_le_pow_right bp.pos e2
  have hlow : base+15 ≤ 2*base^exponent := by nlinarith
  have cq8 : 8 ≤ cofactor := by omega
  have bmod : base % 4 = 1 := by
    have ho := Nat.odd_iff.mp (cq.odd_of_ne_two (by omega))
    have hr := Nat.odd_iff.mp (show Odd (base^exponent) from (bp.odd_of_ne_two (by omega)).pow)
    omega
  by_cases hb : base = 5
  · subst base
    by_cases he : exponent = 2
    · subst exponent
      norm_num at geom shape
      have ne : cofactor ≠ 27 := fun eq => (by decide : ¬ Nat.Prime 27) (eq ▸ cq)
      omega
    · have hodd := Nat.odd_iff.mp (len.odd_of_ne_two (by omega))
      have hR := Nat.pow_le_pow_right bp.pos (show 4 ≤ exponent by omega)
      norm_num at hR geom shape
      omega
  have hb9 : 9 ≤ base := by omega
  have hR : 9*(base-1) ≤ base^exponent := by
    have h := Nat.sub_add_cancel bp.one_lt.le
    nlinarith
  have hq : 8*prime ≤ 9*base^exponent := by
    by_contra! h
    have hs := Nat.mul_lt_mul_of_pos_right h (show 0 < base-1 by omega)
    have h8 := Nat.mul_le_mul_right (base^exponent) (show 8 ≤ base-1 by omega)
    have he := congrArg (fun t => t * base^exponent) (Nat.sub_add_cancel bp.one_lt.le)
    nlinarith only [hs,h8,he,geom]
  omega

/-- For 713 = 23·31 the totient has a factor 23, while the divisor sum does not. -/
theorem special_713 (cond : Nat.totient (2 * 713^2) ∣ ∑ d ∈ (4*713^2-1).divisors, d) :
    (2*713-1).Prime := by
  have ht := Nat.totient_dvd_of_dvd (by decide : 23^2 ∣ 2*713^2)
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 23) (by decide : 0 < 2)] at ht
  have hd := (show 23 ∣ 23^(2-1)*(23-1) by decide).trans (ht.trans cond)
  rw [show 4*713^2-1 = 3^1 * 5^2 * 19^1 * 1427^1 by decide,
    (by decide : Nat.Coprime (3^1 * 5^2 * 19^1) (1427^1)).sum_divisors_mul,
    (by decide : Nat.Coprime (3^1 * 5^2) (19^1)).sum_divisors_mul,
    (by decide : Nat.Coprime (3^1) (5^2)).sum_divisors_mul,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 19),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1427)] at hd
  norm_num [sum_range_succ] at hd


/-- The two directions of the block argument work on opposite sides of the
square root. The remaining small exception is tested via factorisation. -/
private theorem semiprime_lt {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (lt : q < p)
    (hc : Nat.totient (2*(q*p)^2) ∣ ∑ d ∈ (4*(q*p)^2-1).divisors, d) :
    (2*(q*p)-1).Prime := by
  by_contra bad
  have hd := covers (Nat.mul_pos hq.pos hp.pos) (dvd_mul_left p q) hc
  obtain ⟨r,e,hr,h3,h2,hlen,rep,shape⟩ := unbalanced_shape hq.pos lt hp bad hd
  obtain ⟨h23,ratio | ⟨h31,hq23⟩⟩ := shape_ratio hq hr h3 h2 hlen rep shape
  · rw [mul_comm q p] at hc bad
    have hq' := covers (Nat.mul_pos hp.pos hq.pos) (dvd_mul_left q p) hc
    obtain ⟨s,j,_,hs,hj,_,sum,pat⟩ := balanced_shape hq lt.le (by omega) bad hq'
    have := balanced_bound hs hj sum pat
    omega
  · rw [h31,hq23,show (23:ℕ)*31=713 by decide] at hc bad
    exact bad (special_713 hc)

/-- Every semiprime, including every prime square. -/
theorem semiprime {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hc : Nat.totient (2*(q*p)^2) ∣ ∑ d ∈ (4*(q*p)^2-1).divisors, d) :
    (2*(q*p)-1).Prime := by
  rcases lt_trichotomy q p with h|h|h
  · exact semiprime_lt hq hp h hc
  · subst q
    by_contra bad
    have hd := covers (Nat.mul_pos hp.pos hp.pos) (dvd_mul_left p p) hc
    obtain ⟨r,e,_,h3,h2,_,rep,shape⟩ :=
      balanced_shape hp le_rfl (by have := hp.pos; omega) bad hd
    have := balanced_bound h3 h2 rep shape
    have := hp.one_lt
    omega
  · rw [mul_comm q p] at hc ⊢
    exact semiprime_lt hp hq h hc

end Blocks


/-- In either repunit family this is an exact cancellation. -/
theorem cancel_block {m p a r e : ℕ} (hm : 1 < m) (hp : p.Prime)
    (lt : m < 2*p) (ha : a = 1 ∨ a = 2)
    (hr : r.Prime) (h3 : 3 ≤ r) (h2 : 2 ≤ e)
    (rep : p = ∑ i ∈ range (e+1), r^i)
    (shape : 2*m+(r-1)=2*a*r^e ∨ 2*m=2*a*r^e+(r-1)) :
    (Nat.totient (2*(m*p)^2) ∣ ∑ d ∈ (4*(m*p)^2-1).divisors, d) ↔
    ((2*m+(r-1)=2*a*r^e ∧ m*Nat.totient (2*m)*(p-1) ∣
      (∑ d ∈ (2*a*p-r).divisors, d) * (∑ d ∈ (2*(m*p)+1).divisors, d)) ∨
     (2*m=2*a*r^e+(r-1) ∧ m*Nat.totient (2*m)*(p-1) ∣
      (∑ d ∈ (2*a*p+r).divisors, d) * (∑ d ∈ (2*(m*p)-1).divisors, d))) := by
  have pos : 1 < m*p := by nlinarith [hp.one_lt]
  have last := Finset.single_le_sum (f := fun i : ℕ => r^i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (show e < e+1 by omega))
  rw [← rep] at last
  have sq := Nat.pow_le_pow_right hr.pos h2
  have rp : r < p := by nlinarith only [sq,last,Nat.mul_le_mul_right r h3,hr.pos]
  have geom := geometric_identity (exponent := e) (show 1 ≤ r by omega)
  rw [← rep] at geom
  have blockSum : (∑ d ∈ (r^e).divisors, d) = p := by
    rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply_prime_pow hr,← rep]
  have neq : m ≠ p := by
    intro eq
    by_cases one : a = 1
    · have hlast : r^e+r ≤ p := by
        rw [rep, sum_range_succ, add_comm]
        have h := Finset.single_le_sum (f := fun i : ℕ => r^i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (show 1 < e by omega))
        rw [pow_one] at h
        omega
      subst a
      omega
    · have two : a = 2 := by omega
      subst a
      have := balanced_bound h3 h2 rep shape
      omega
  have pcop : Nat.Coprime (2*m) p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp hd with d|d
    · have := Nat.le_of_dvd (show 0 < 2 by decide) d
      omega
    · obtain ⟨k,hk⟩ := d
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all only [mul_zero,mul_one] <;> omega
      have := Nat.mul_le_mul_left p hk2
      nlinarith only [this,lt,hk]
  have phi : Nat.totient (2*(m*p)^2) = p*(m*Nat.totient (2*m)*(p-1)) := by
    rw [totient_scale (by omega),← mul_assoc 2 m p, Nat.totient_mul pcop,Nat.totient_prime hp]
    ring
  have nd : ¬ r ∣ 2*a*p := by
    have nd₂ : ¬r ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    intro h
    rcases hr.dvd_mul.mp h with d|d
    · rcases hr.dvd_mul.mp d with d|d
      · exact nd₂ d
      have := Nat.le_of_dvd (show 0 < a by omega) d
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp d
      omega
  have eval_block (y : ℕ) (cop : ¬ r ∣ y) :
      (∑ d ∈ (y*r^e).divisors, d) = p*(∑ d ∈ y.divisors, d) := by
    rw [((hr.coprime_iff_not_dvd.mpr cop).pow_left e).symm.sum_divisors_mul,blockSum,mul_comm]
  rw [phi,split_neighbors pos]
  rcases shape with minus | plus
  · have sub : 2*a*p-r+r=2*a*p := Nat.sub_add_cancel (by
      rcases ha with rfl|rfl <;> omega)
    have left : 2*(m*p)-1=(2*a*p-r)*r^e := by
      nlinarith only [congrArg (·*p) minus,congrArg (·*r^e) sub,geom,Nat.sub_add_cancel (show 1 ≤ 2*(m*p) by omega)]
    have cop : ¬r ∣ 2*a*p-r := fun h => nd (sub ▸ Nat.dvd_add h (dvd_refl r))
    have no : ¬ 2*m=2*a*r^e+(r-1) := by omega
    simp only [minus,true_and,no,false_and,or_false]
    rw [left,eval_block _ cop,mul_assoc p, Nat.mul_dvd_mul_iff_left hp.pos]
  · have right : 2*(m*p)+1=(2*a*p+r)*r^e := by
      nlinarith only [congrArg (·*p) plus,geom]
    have cop : ¬r ∣ 2*a*p+r := fun h => nd ((Nat.dvd_add_iff_left (dvd_refl r)).mpr h)
    have no : ¬ 2*m+(r-1)=2*a*r^e := by omega
    rw [or_iff_right (fun h => no h.1), and_iff_right plus]
    rw [right,eval_block _ cop,mul_comm (∑ d ∈ (2*(m*p)-1).divisors, d),
      mul_assoc p,Nat.mul_dvd_mul_iff_left hp.pos]


theorem main : H1 → H2 → H3 → OMA.R_mo_461219_R2.H2 := by
  intro small lower upper n hn hnp hnpp cond
  have npp : ¬ IsPrimePow n := by
    intro h
    obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff n).mp h
    by_cases one : k=1
    · rw [one,pow_one] at eq
      exact hnp (eq ▸ hp)
    exact hnpp ⟨p,k,hp,by omega,eq.symm⟩
  let p := n.primeFactors.max' (Nat.nonempty_primeFactors.mpr hn)
  have pin : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors pin
  let m := n / p
  have eq : m*p = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors pin)
  have hm : 1 < m := by
    by_contra! h
    rcases Nat.eq_zero_or_pos m with hz | hpos
    · rw [hz,zero_mul] at eq
      omega
    rw [show m=1 by omega,one_mul] at eq
    exact hnp (eq ▸ hp)
  have largest : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p := by
    intro q hq hdiv
    exact Finset.le_max' _ _ (hq.mem_primeFactors (eq ▸ dvd_mul_of_dvd_left hdiv p) (by omega))
  rw [← eq] at cond npp hn ⊢
  rcases le_or_gt (2*p) m with huge | lt
  · rw [totient_scale (by omega),split_neighbors hn] at cond
    exact small m p hp huge largest npp cond
  by_contra bad
  have hmp : ¬m.Prime := fun h => bad (semiprime h hp cond)
  have hd := covers (by omega) (dvd_mul_left p m) cond
  have param : ∃ a r e : ℕ, (a=1 ∨ a=2) ∧ r.Prime ∧ 3 ≤ r ∧ 2 ≤ e ∧ (e+1).Prime ∧
      p = ∑ i ∈ range (e+1), r^i ∧ (2*m+(r-1)=2*a*r^e ∨ 2*m=2*a*r^e+(r-1)) := by
    rcases lt_or_ge m p with h | h
    · obtain ⟨r,e,hr,h3,h2,hlen,rep,shape⟩ :=
        unbalanced_shape (by omega) h hp bad hd
      exact ⟨1,r,e,Or.inl rfl,hr,h3,h2,hlen,rep,by simpa only [mul_one] using shape⟩
    obtain ⟨r,e,hr,h3,h2,hlen,rep,shape⟩ := balanced_shape hp h lt bad hd
    exact ⟨2,r,e,Or.inr rfl,hr,h3,h2,hlen,rep,shape⟩
  obtain ⟨a,r,e,ha,hr,h3,h2,hlen,rep,shape⟩ := param
  rcases (cancel_block hm hp lt ha hr h3 h2 rep shape).mp cond with
    ⟨pat,div⟩ | ⟨pat,div⟩
  · exact lower m p a r e hm hmp hp lt ha hr h3 h2 hlen rep pat div
  · exact bad (upper m p a r e hm hmp hp lt ha hr h3 h2 hlen rep pat div)


private theorem from_target (target : OMA.R_mo_461219_R2.H2) {m p : ℕ}
    (hm : 1 < m) (hp : p.Prime) (hn : ¬ IsPrimePow (m*p))
    (cond : Nat.totient (2*(m*p)^2) ∣ ∑ d ∈ (4*(m*p)^2-1).divisors, d) :
    (2*(m*p)-1).Prime := by
  refine target _ (by nlinarith [hp.one_lt]) (Nat.not_prime_mul hm.ne' hp.one_lt.ne') ?_ cond
  rintro ⟨q,k,hq,hk,eq⟩
  exact hn ((isPrimePow_nat_iff _).mpr ⟨q,k,hq,by omega,eq.symm⟩)

private theorem two_factors {m p : ℕ} (hm : 1 < m) (hmp : ¬m.Prime)
    (hp : p.Prime) (lt : m < 2*p) : ¬ IsPrimePow (m*p) := by
  intro pp
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd hm.ne'
  have eq := (isPrimePow_iff_unique_prime_dvd.mp pp).unique
    (show q.Prime ∧ q ∣ m*p from ⟨hq,dvd_mul_of_dvd_left d _⟩)
    (show p.Prime ∧ p ∣ m*p from ⟨hp,dvd_mul_left _ _⟩)
  subst q
  obtain ⟨u,hu⟩ := d
  have two : 2 ≤ u := by
    by_contra! h
    interval_cases u
    · simp at hu; omega
    · rw [mul_one] at hu; exact hmp (hu.symm ▸ hp)
  nlinarith only [Nat.mul_le_mul_left p two,hu,lt]

/-- No additional assumption on solutions was introduced by stripping
the prime-power block in the exceptional interval. -/
theorem split_iff : OMA.R_mo_461219_R2.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun target => ⟨?_,?_,?_⟩,fun h => main h.1 h.2.1 h.2.2⟩
  · intro m p hp large _ hn cond
    have hm : 1 < m := by have := hp.one_lt; omega
    have pos : 1 < m*p := by nlinarith [hp.one_lt]
    apply from_target target hm hp hn
    rwa [totient_scale (by omega),split_neighbors pos]
  · intro m p a r e hm hmp hp lt ha hr h3 h2 _ rep minus div
    have cond := (cancel_block hm hp lt ha hr h3 h2 rep (Or.inl minus)).mpr
      (Or.inl ⟨minus,div⟩)
    have h := from_target target hm hp (two_factors hm hmp hp lt) cond
    have last := Finset.single_le_sum (f := fun i : ℕ => r^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show e < e+1 by omega))
    rw [← rep] at last
    have sq := Nat.pow_le_pow_right hr.pos h2
    have rp : r < p := by nlinarith only [sq,last,Nat.mul_le_mul_right r h3,hr.pos]
    have geom := geometric_identity (exponent := e) (show 1 ≤ r by omega)
    rw [← rep] at geom
    have sub : 2*a*p-r+r=2*a*p := Nat.sub_add_cancel (by
      rcases ha with rfl|rfl <;> omega)
    have pos : 1 < m*p := by nlinarith [hp.one_lt]
    have left : 2*(m*p)-1=(2*a*p-r)*r^e := by
      nlinarith only [congrArg (·*p) minus,congrArg (·*r^e) sub,geom,Nat.sub_add_cancel (show 1 ≤ 2*(m*p) by omega)]
    rw [left] at h
    apply Nat.not_prime_mul _ _ h
    · rcases ha with rfl|rfl <;> omega
    · nlinarith [sq]
  · intro m p a r e hm hmp hp lt ha hr h3 h2 _ rep plus div
    apply from_target target hm hp (two_factors hm hmp hp lt)
    exact (cancel_block hm hp lt ha hr h3 h2 rep (Or.inr plus)).mpr (Or.inr ⟨plus,div⟩)

end OMA.R_mo_461219_R2_H2_R1
