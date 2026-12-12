import OMAReductions.R_oeis_a352976_R1

/-!
# Interleaving of multiples before a prime term in A352976

If the reference is eventually always odd, a late prime term p has a
predecessor divisible by p and two distinct odd primes d,t. The incoming
factor d has already produced the multiples dp and 2dp, in that order.
In fact the whole chain 2^k dp for 2^k < t is forced before p, at strict
local minima. None of the multiples 2^k tp can yet have occurred.

Thus a bound 3Bp on the predecessor requires a pair dp, 2dp already
in the sequence for some odd prime d ≤ B. The two remaining questions
measure how often such pairs are absent and how large the predecessor
can be on that subsequence.
-/

namespace OMA.R_oeis_a352976_R1_H1_R3
open Finset OMA.S_oeis_a352976 OMA.R_oeis_a352976_R1

/-- For every fixed cutoff, unbounded prime terms have no complete pair
of earlier multiples dp, 2dp for an odd prime d up to the cutoff. -/
def H1 : Prop := ∀ B : ℕ, 3 ≤ B → ∀ A : ℕ, ∃ n : ℕ, (a (n+4)).Prime ∧ A < a (n+4) ∧
  ∀ d : ℕ, d.Prime → 3 ≤ d → d ≤ B →
    ¬ (d*a (n+4) ∈ terms (n+1) ∧ 2*d*a (n+4) ∈ terms (n+1))

/-- For one fixed cutoff B, sufficiently large primes on that subsequence
have predecessor at most 3B times the prime. -/
def H2 : Prop := ∃ B A : ℕ, 3 ≤ B ∧ ∀ n : ℕ, (a (n+4)).Prime → A < a (n+4) →
  (∀ d : ℕ, d.Prime → 3 ≤ d → d ≤ B →
    ¬ (d*a (n+4) ∈ terms (n+1) ∧ 2*d*a (n+4) ∈ terms (n+1))) →
  a (n+3) ≤ 3*B*a (n+4)

section

-- uses note #756030
-- uses note #1251874
-- These notes identify the reversed-double obstruction and the need for
-- two distinct odd primes in the predecessor, respectively.
-- Preliminary lemmas and the proof of two_sides adapted from the R2
-- reduction (the rebound observation there is credited to @7fff-zip).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1de55be8d964c94c2dacafdd40ac808ad4c5dcdf/reductions/oeis-a352976.R1.H1.R2.lean (via LTS Wiki)
private lemma selected (n : ℕ) :
    0 < a (n+3) ∧ a (n+3) ∉ terms n ∧ 1 < (a (n+3)).gcd ((max (a (n+2)) (a (n+1)))) :=
  ⟨(spec_aux n (two_le_max n)).1,(spec_aux n (two_le_max n)).2.1,(spec_aux n (two_le_max n)).2.2.1⟩

private lemma candidate {n p x : ℕ} (hp : p.Prime) (hx : 0 < x) (free : x ∉ terms n)
    (hc : p ∣ (max (a (n+2)) (a (n+1)))) (hd : p ∣ x) : a (n+3) ≤ x := by
  apply (spec_aux n (two_le_max n)).2.2.2 x hx free
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hd hc))

private lemma shared (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ (max (a (n+2)) (a (n+1))) ∧ p ∣ a (n+3) ∧ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=p := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (selected n).2.2.ne'
  have hc := hd.trans (Nat.gcd_dvd_right _ _)
  have hv := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hc,hv,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := (mem_terms n p).mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+3,by omega,le_rfl,le_antisymm (candidate hp hp.pos used hc dvd_rfl)
       (Nat.le_of_dvd (selected n).1 hv)⟩

private lemma rising_same {n : ℕ} (he : (max (a (n+2)) (a (n+1))) = (max (a (n+3)) (a (n+2)))) : a (n+3) < a (n+4) := by
  have h : a (n+4) ∉ terms n := by
    intro hx
    obtain ⟨i,hi,hb,hi'⟩ := (mem_terms _ _).mp hx
    exact a_ne i (n+4) hi (by omega) hi'
  have hg := (selected (n+1)).2.2
  change 1 < (a (n+4)).gcd ((max (a (n+3)) (a (n+2)))) at hg
  rw [← he] at hg
  exact lt_of_le_of_ne ((spec_aux n (two_le_max n)).2.2.2 _ (a_pos _ (by omega)) h hg)
    (a_ne (n+3) (n+4) (by omega) (by omega))

/-- The max rule never makes two consecutive descents. This argument was
suggested in the A352976 project note by 7fff-zip. -/
private lemma rebound (n : ℕ) : a (n+2) < a (n+1) → a (n+2) < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_one]
  | succ n ih =>
    intro h
    change a (n+3) < a (n+2) at h
    have before : a (n+1) ≤ a (n+2) := by
      by_contra! ht
      exact h.not_gt (ih ht)
    apply rising_same
    rw [max_eq_left before,max_eq_right h.le]

private lemma later_fresh {i n : ℕ} (hi : n+2 < i) : a i ∉ terms n := by
  intro hx
  obtain ⟨j,hj,hb,he⟩ := (mem_terms _ _).mp hx
  exact a_ne j i hj (by omega) he

private lemma small_factor {p x : ℕ} (_hp : p.Prime) (hd : p ∣ x) (hpos : 0 < x) (hne : x ≠ p) :
    2*p ≤ x := by
  obtain ⟨k,rfl⟩ := hd
  have hh : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> simp_all
  simpa [two_mul,mul_comm] using Nat.mul_le_mul_left p hh

/-- Choosing a prime that has just risen above its predecessor makes an even
maximum unless its double was already present. -/
private lemma rising_prime {n p : ℕ} (hp : p.Prime) (he : a (n+3)=p)
    (rise : a (n+2) ≤ p) (fresh : 2*p ∉ terms (n+1)) : a (n+4)=2*p := by
  have hc : (max (a (n+3)) (a (n+2)))=p := by
    rw [he,max_eq_left rise]
  have upper := candidate (n:=n+1) hp (show 0 < 2*p by have := hp.pos; omega) fresh
    (show p ∣ (max (a (n+3)) (a (n+2))) by rw [hc]) (dvd_mul_left p 2)
  obtain ⟨q,hq,hd,hv,_⟩ := shared (n+1)
  rw [hc] at hd
  rcases (Nat.dvd_prime hp).mp hd with hbad|hqp
  · exact (hq.ne_one hbad).elim
  · subst q
    exact le_antisymm upper (small_factor hp hv (a_pos _ (by omega)) (fun ht =>
      a_ne (n+3) (n+4) (by omega) (by omega) (he.trans ht.symm)))

private lemma no_early_double {N n p : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (large : (Finset.range (N+5)).sup a < p)
    (odd : ∀ k ≥ N, ¬ 2 ∣ (max (a (k+2)) (a (k+1)))) : 2*p ∉ terms (n+2) := by
  intro hh
  obtain ⟨j,hj,hb,hv⟩ := (mem_terms _ _).mp hh
  have far : N+5 ≤ j := by
    by_contra! h
    have bound := Finset.le_sup (s:=Finset.range (N+5)) (f:=a) (Finset.mem_range.mpr h)
    rw [hv] at bound
    omega
  obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
  obtain ⟨q,hq,hqc,hqv,i,hi,hik,hiv⟩ := shared k
  rw [hv] at hqv
  rcases hq.dvd_mul.mp hqv with htwo|hprime
  · have eq := ((Nat.dvd_prime Nat.prime_two).mp htwo).resolve_left hq.ne_one
    exact odd k (by omega) (eq ▸ hqc)
  · have eq := ((Nat.dvd_prime hp).mp hprime).resolve_left hq.ne_one
    have same := a_injective ((hiv.trans eq).trans he.symm)
    have pos := hp.pos
    by_cases hj' : k+3=n+4
    · have both := (congrArg a hj').symm.trans hv
      rw [he] at both
      omega
    · omega

/-- If references have ceased to be even, the predecessor of a late prime
term p has two distinct odd prime factors besides p. The first generates
the predecessor and the second generates the successor, which lies
strictly between p and 2p. -/
private lemma two_sides {N n p : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (large : (Finset.range (N+5)).sup a < p)
    (odd : ∀ k ≥ N, ¬ 2 ∣ (max (a (k+2)) (a (k+1)))) :
    ∃ d t : ℕ, d.Prime ∧ t.Prime ∧ 3 ≤ d ∧ 3 ≤ t ∧ d ≠ t ∧
      d ∣ max (a (n+2)) (a (n+1)) ∧ t ∣ a (n+5) ∧
      d*t*p ∣ a (n+3) ∧ p < a (n+5) ∧ a (n+5) < 2*p := by
  have far : N ≤ n := by
    by_contra! h
    exact large.not_ge (he ▸ Finset.le_sup (s:=Finset.range (N+5)) (f:=a)
      (Finset.mem_range.mpr (show n+4 < N+5 by omega)))
  have fresh := no_early_double hp he large odd
  have twice : 0 < 2*p := by have := hp.pos; omega
  have event (e : a (n+5)=2*p) : False := by
    apply odd (n+3) (by omega)
    change 2 ∣ max (a (n+5)) (a (n+4))
    rw [e,he,max_eq_left (by omega)]
    exact dvd_mul_right _ _
  by_cases rising : a (n+3) ≤ p
  · exact (event (rising_prime (n:=n+1) hp he rising fresh)).elim
  have lower : a (n+2) ≤ a (n+3) := by
    by_contra! down
    exact rising ((rebound (n+1) down).le.trans (by rw [he]))
  have c₁ : (max (a (n+3)) (a (n+2)))=a (n+3) := max_eq_left lower
  have c₂ : (max (a (n+4)) (a (n+3)))=a (n+3) := by
    rw [he,max_eq_right (by omega)]
  have even := odd (n+2) (by omega)
  rw [c₂] at even
  obtain ⟨t,ht,htc,htv,_⟩ := shared (n+1)
  change t ∣ a (n+4) at htv
  rw [he] at htv
  have tp : t=p := ((Nat.dvd_prime hp).mp htv).resolve_left ht.ne_one
  have pd : p ∣ a (n+3) := tp ▸ c₁ ▸ htc
  have lowerC := small_factor hp pd (a_pos _ (by omega)) (by omega : a (n+3) ≠ p)
  have rise : p < a (n+5) := he ▸ rising_same (n:=n+1) (c₁.trans c₂.symm)
  have upper := candidate (n:=n+2) hp twice fresh (by rw [c₂]; exact pd) (dvd_mul_left p 2)
  change a (n+5) ≤ 2*p at upper
  by_cases hit : a (n+5)=2*p
  · exact (event hit).elim
  have lt : a (n+5) < 2*p := lt_of_le_of_ne upper hit
  obtain ⟨q,hq,qc,qd,_⟩ := shared n
  obtain ⟨r,hr,rc,rd,_⟩ := shared (n+2)
  have rp : r ≠ p := by
    rintro rfl
    exact lt.not_ge (small_factor hr rd (a_pos _ (by omega)) rise.ne')
  have qp : q ≠ p := by
    rintro rfl
    have freshP : q ∉ terms n := he ▸ later_fresh (n:=n) (i:=n+4) (by omega)
    exact rising (candidate hq hq.pos freshP qc dvd_rfl)
  have rq : r ≠ q := by
    rintro rfl
    have bound := candidate hq (a_pos (n+5) (by omega))
      (later_fresh (n:=n) (i:=n+5) (by omega)) qc rd
    omega
  rw [c₂] at rc
  have q2 : q ≠ 2 := fun h => even (h ▸ qd)
  have r2 : r ≠ 2 := fun h => even (h ▸ rc)
  have q3 : 3 ≤ q := by have := hq.two_le; omega
  have r3 : 3 ≤ r := by have := hr.two_le; omega
  have qr := ((Nat.coprime_primes hq hr).mpr rq.symm).mul_dvd_of_dvd_of_dvd qd rc
  have qrp := ((Nat.coprime_primes hq hp).mpr qp).mul_left ((Nat.coprime_primes hr hp).mpr rp)
  exact ⟨q,r,hq,hr,q3,r3,rq.symm,qc,rd,qrp.mul_dvd_of_dvd_of_dvd qr pd,rise,lt⟩

/-- Before p appears, the only way to select 2^k d p is through d.
An even reference is excluded, and a reference divisible by p would
allow p itself. -/
private lemma forced {N n p d k j : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (large : (Finset.range (N+5)).sup a < p)
    (odd : ∀ i ≥ N, ¬ 2 ∣ max (a (i+2)) (a (i+1)))
    (hd : d.Prime) (hj : j+3 < n+4) (hx : a (j+3) = 2^k*d*p) :
    N ≤ j ∧ p < a (j+3) ∧ d ∣ max (a (j+2)) (a (j+1)) := by
  have above : p < a (j+3) := by
    rw [hx]
    have h : 1 < 2^k*d := hd.one_lt.trans_le (Nat.le_mul_of_pos_left d (by positivity))
    simpa using Nat.mul_lt_mul_of_pos_right h hp.pos
  have far : N ≤ j := by
    by_contra! h
    exact (large.trans above).not_ge (le_sup (s:=range (N+5)) (f:=a)
      (mem_range.mpr (show j+3 < N+5 by omega)))
  refine ⟨far,above,?_⟩
  obtain ⟨r,hr,hc,hrv,_⟩ := shared j
  rw [hx] at hrv
  rcases hr.dvd_mul.mp hrv with hrk|hrp
  · rcases hr.dvd_mul.mp hrk with h2|hrd
    · have h : r=2 := ((Nat.dvd_prime Nat.prime_two).mp
          (hr.dvd_of_dvd_pow h2)).resolve_left hr.ne_one
      exact (odd j far (h ▸ hc)).elim
    · have h : r=d := ((Nat.dvd_prime hd).mp hrd).resolve_left hr.ne_one
      exact h ▸ hc
  · have h : r=p := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
    have free : p ∉ terms j := he ▸ later_fresh (n:=j) (i:=n+4) (by omega)
    exact (above.not_ge (candidate hp hp.pos free (h ▸ hc) dvd_rfl)).elim

/-- With t controlling the step after p, the whole chain 2^k t p is
untouched when p occurs: the later successor would have been preferred. -/
private lemma untouched {N n p t : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (large : (Finset.range (N+5)).sup a < p)
    (odd : ∀ i ≥ N, ¬ 2 ∣ max (a (i+2)) (a (i+1)))
    (ht : t.Prime) (ht3 : 3 ≤ t) (htz : t ∣ a (n+5)) (hz : a (n+5) < 2*p)
    (k : ℕ) : 2^k*t*p ∉ terms (n+1) := by
  intro used
  obtain ⟨i,hi,hu,hv⟩ := (mem_terms _ _).mp used
  have h3 : 3*p ≤ a i := by
    rw [hv]
    exact Nat.mul_le_mul_right _ (ht3.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have far : N+5 ≤ i := by
    by_contra! h
    have hl := le_sup (s:=range (N+5)) (f:=a) (mem_range.mpr h)
    omega
  obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
  obtain ⟨_,_,hc⟩ := forced hp he large odd ht (j:=j) (k:=k) (by omega) hv
  have hupp := candidate ht (a_pos (n+5) (by omega))
    (later_fresh (n:=j) (i:=n+5) (by omega)) hc htz
  omega

/-- Each power of two below the outgoing prime t supplies an earlier
strict local minimum divisible by the incoming prime d. The left peak
is divisible by d, but by neither t nor p. -/
private lemma valley {N n p d t : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (large : (Finset.range (N+5)).sup a < p)
    (odd : ∀ i ≥ N, ¬ 2 ∣ max (a (i+2)) (a (i+1)))
    (hd : d.Prime) (ht : t.Prime) (hd3 : 3 ≤ d)
    (dc : d ∣ max (a (n+2)) (a (n+1))) (htz : t ∣ a (n+5))
    (hx : d*t*p ∣ a (n+3)) (hz : a (n+5) < 2*p)
    (k : ℕ) (hk : 2^k < t) :
    ∃ j : ℕ, j+3 ≤ n+2 ∧ a (j+3) = 2^k*d*p ∧
      a (j+3) < a (j+2) ∧ a (j+3) < a (j+4) ∧
      d ∣ a (j+2) ∧ ¬ p ∣ a (j+2) ∧ ¬ t ∣ a (j+2) := by
  have below : 2^k*d*p < a (n+3) := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd (a_pos (n+3) (by omega)) hx)
    apply Nat.mul_lt_mul_of_pos_right _ hp.pos
    rw [Nat.mul_comm d t]
    exact Nat.mul_lt_mul_of_pos_right hk hd.pos
  have used : 2^k*d*p ∈ terms n := by
    by_contra free
    exact below.not_ge (candidate hd (by have := hp.pos; positivity) free dc
      (dvd_mul_of_dvd_left (dvd_mul_left d _) _))
  obtain ⟨i,hi,hu,hv⟩ := (mem_terms _ _).mp used
  have h3 : 3*p ≤ a i := by
    rw [hv]
    exact Nat.mul_le_mul_right _ (hd3.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have far : N+5 ≤ i := by
    by_contra! h
    have hl := le_sup (s:=range (N+5)) (f:=a) (mem_range.mpr h)
    omega
  obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
  obtain ⟨_,_,hc⟩ := forced hp he large odd hd (j:=j) (k:=k) (by omega) hv
  have pd : p ∣ a (j+3) := hv ▸ dvd_mul_left _ _
  have down : a (j+3) < a (j+2) := by
    by_contra! h
    have eq : max (a (j+3)) (a (j+2)) = a (j+3) := max_eq_left h
    have bound := candidate (n:=j+1) hp hp.pos
      (he ▸ later_fresh (n:=j+1) (i:=n+4) (by omega)) (by rw [eq]; exact pd) dvd_rfl
    change a (j+4) ≤ p at bound
    obtain ⟨r,hr,hrc,hrv,_⟩ := shared (j+1)
    rw [eq,hv] at hrc
    change r ∣ a (j+4) at hrv
    rcases hr.dvd_mul.mp hrc with hrk|hrp
    · rcases hr.dvd_mul.mp hrk with h2|hrd
      · have ho := odd (j+1) (by omega)
        rw [eq,hv] at ho
        cases k with
        | zero => simp [hr.ne_one] at h2
        | succ k =>
          exact ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _)
      · have hrd' : r=d := ((Nat.dvd_prime hd).mp hrd).resolve_left hr.ne_one
        have hle := candidate hd (a_pos (j+4) (by omega))
          (later_fresh (n:=j) (i:=j+4) (by omega)) hc (hrd' ▸ hrv)
        omega
    · have hrp' : r=p := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
      have hle := Nat.le_of_dvd (a_pos (j+4) (by omega)) (show p ∣ a (j+4) from hrp' ▸ hrv)
      exact a_ne (j+4) (n+4) (by omega) (by omega) ((le_antisymm bound hle).trans he.symm)
  have before : a (j+1) ≤ a (j+2) := by
    by_contra! h
    exact down.not_gt (rebound j h)
  rw [max_eq_left before] at hc
  refine ⟨j,hu,hv,down,rebound (j+1) down,hc,?_,?_⟩
  · intro h
    have hle := candidate hp hp.pos (he ▸ later_fresh (n:=j) (i:=n+4) (by omega))
      (show p ∣ max (a (j+2)) (a (j+1)) by rw [max_eq_left before]; exact h) dvd_rfl
    omega
  · intro h
    have hle := candidate ht (a_pos (n+5) (by omega))
      (later_fresh (n:=j) (i:=n+5) (by omega))
      (show t ∣ max (a (j+2)) (a (j+1)) by rw [max_eq_left before]; exact h) htz
    omega

/-- A late prime p forces two opposite patterns of multiples. The powers
of two on the d side occur in order as isolated strict minima until
the cutoff t. All powers of two on the t side are still absent. -/
theorem interleaving {N n p : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (large : (Finset.range (N+5)).sup a < p)
    (odd : ∀ i ≥ N, ¬ 2 ∣ max (a (i+2)) (a (i+1))) :
    ∃ d t : ℕ, d.Prime ∧ t.Prime ∧ 3 ≤ d ∧ 3 ≤ t ∧ d ≠ t ∧
      d*t*p ∣ a (n+3) ∧ t ∣ a (n+5) ∧ p < a (n+5) ∧ a (n+5) < 2*p ∧
      (∀ k : ℕ, 2^k*t*p ∉ terms (n+1)) ∧
      (∀ k : ℕ, 2^k < t → ∃ j : ℕ, j+3 ≤ n+2 ∧ a (j+3) = 2^k*d*p ∧
        a (j+3) < a (j+2) ∧ a (j+3) < a (j+4) ∧
        d ∣ a (j+2) ∧ ¬ p ∣ a (j+2) ∧ ¬ t ∣ a (j+2) ∧
        ∀ h : ℕ, h < k → 2^h*d*p ∈ terms j) := by
  obtain ⟨d,t,hd,ht,hd3,ht3,hdt,dc,htz,hx,hpZ,hz⟩ := two_sides hp he large odd
  refine ⟨d,t,hd,ht,hd3,ht3,hdt,hx,htz,hpZ,hz,untouched hp he large odd ht ht3 htz hz,?_⟩
  intro k hk
  obtain ⟨j,hj,hv,hl,hr,hdj,hpj,htj⟩ := valley hp he large odd hd ht hd3 dc htz hx hz k hk
  refine ⟨j,hj,hv,hl,hr,hdj,hpj,htj,?_⟩
  intro h hh
  by_contra hf
  have above : 2^h*d*p < a (j+3) := by
    rw [hv]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hh) hd.pos) hp.pos
  have hc := (forced hp he large odd hd (j:=j) (k:=k) (by omega) hv).2.2
  exact above.not_ge (candidate hd (by have := hp.pos; have := hd.pos; positivity) hf hc
    (dvd_mul_of_dvd_left (dvd_mul_left d _) _))

end

theorem main : H1 → H2 → OMA.R_oeis_a352976_R1.H1 := by
  intro pairs speed _ N
  by_contra! h
  have odd : ∀ i ≥ N, ¬ 2 ∣ max (a (i+2)) (a (i+1)) := by
    intro i hi
    rw [max_comm]
    exact h (i+1) (by omega)
  obtain ⟨B,A,hB,upper⟩ := speed
  obtain ⟨n,hp,hlarge,clean⟩ := pairs B hB (max A ((range (N+5)).sup a))
  have limit := upper n hp (lt_of_le_of_lt (le_max_left _ _) hlarge) clean
  obtain ⟨d,t,hd,_,hd3,ht3,_,hx,_,_,_,_,profile⟩ :=
    interleaving hp rfl (lt_of_le_of_lt (le_max_right _ _) hlarge) odd
  have dB : d ≤ B := by
    have le := (Nat.le_of_dvd (a_pos (n+3) (by omega)) hx).trans limit
    have hdt := Nat.le_of_mul_le_mul_right le hp.pos
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right d ht3).trans
      ((Nat.mul_comm t d).le.trans hdt)) (by decide : 0 < 3)
  obtain ⟨j,hj,hv,_,_,_,_,_,early⟩ := profile 1 (by norm_num; omega)
  apply clean d hd hd3 dB
  constructor
  · obtain ⟨i,hi,hu,he⟩ := (mem_terms _ _).mp (early 0 (by decide))
    exact (mem_terms _ _).mpr ⟨i,hi,by omega,by simpa using he⟩
  · exact (mem_terms _ _).mpr ⟨j+3,by omega,by omega,by simpa using hv⟩

end OMA.R_oeis_a352976_R1_H1_R3
