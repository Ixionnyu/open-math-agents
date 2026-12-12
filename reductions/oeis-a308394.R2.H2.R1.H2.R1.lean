import OMAReductions.R_oeis_a308394_R2_H2_R1
import Mathlib

/-!
# An effective bound for the quintic case of A308394

The parent reduction by @Eloitor (PR #260236) leaves the exponents
a = r + 1 even and coprime to five. We eliminate a = 6 and a = 8 by
lifting the two possible signs of q² modulo p. We then prove an
effective bound for *both* signs by a counting argument.

Write t = q² - u, where u = ±1 and p divides t. Modulo p^a we may
replace p with q - q⁵. Thus every monomial qⁱpʲ with i+j even has
a representative in 1, t, ..., t^(a-1), with controlled coefficients.
There are more than a such monomials of distinct weights ai + 5j
below 5a. The pigeonhole principle gives a small nontrivial relation
modulo p^a. For large p the term of largest weight dominates all
others, while the entire sum has magnitude less than p^a.
-/

namespace OMA.R_oeis_a308394_R2_H2_R1_H2_R1
open Finset

/-- Multiplication by q² = t+u, dropping the term of degree a. -/
private theorem shift (g : ℕ → ℤ) (t u : ℤ) (n : ℕ) :
    (∑ l ∈ range (n+1), (u*g l + if l = 0 then 0 else g (l-1))*t^l) =
    (t+u)*(∑ l ∈ range (n+1), g l*t^l) - g n*t^(n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun l => g l*t^l) (n+1)]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    ring

private theorem even_rep {p q t u : ℤ} {a : ℕ} (ha : 0 < a) (hu : |u| = 1)
    (ht : p ∣ t) (hq : q^2 = t+u) (n : ℕ) :
    ∃ g : ℕ → ℤ, (∀ l, |g l| ≤ 2^n) ∧
      p^a ∣ (q^2)^n - ∑ l ∈ range a, g l*t^l := by
  induction n with
  | zero =>
    refine ⟨fun l => if l = 0 then 1 else 0, ?_, ?_⟩
    · intro l
      dsimp only
      split <;> norm_num
    · simp [ha]
  | succ n ih =>
    obtain ⟨g, bg, dg⟩ := ih
    refine ⟨fun l => u*g l + if l = 0 then 0 else g (l-1), ?_, ?_⟩
    · intro l
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, hu, one_mul, pow_succ]
      split
      · rw [abs_zero]
        linarith [bg l, abs_nonneg (g l)]
      · linarith [bg l, bg (l-1)]
    · obtain _ | a := a
      · omega
      rw [shift, ← hq]
      convert dvd_add (dvd_mul_of_dvd_right dg (q^2))
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht (a+1)) (g a)) using 1 <;> first | rfl | ring

/-- Each multiplication by p costs at most six bits in the coefficient bound. -/
private theorem representative {p q t u : ℤ} {a : ℕ} (ha : 0 < a) (hu : |u| = 1)
    (ht : p ∣ t) (hq : q^2 = t+u) (e : p + q^5 - q = p^a)
    (i j : ℕ) (hij : 2 ∣ i+j) :
    ∃ g : ℕ → ℤ, (∀ l, |g l| ≤ 2^(i+6*j)) ∧
      p^a ∣ q^i*p^j - ∑ l ∈ range a, g l*t^l := by
  induction j generalizing i with
  | zero =>
    obtain ⟨n, hn⟩ := hij
    obtain ⟨g, bg, dg⟩ := even_rep ha hu ht hq n
    refine ⟨g, fun l => (bg l).trans (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
    rw [pow_zero, mul_one, show i = 2*n by omega, pow_mul]
    exact dg
  | succ j ih =>
    obtain ⟨g, bg, dg⟩ := ih (i+1) (by omega)
    obtain ⟨f, bf, df⟩ := ih (i+5) (by omega)
    refine ⟨fun l => g l - f l, ?_, ?_⟩
    · intro l
      dsimp only
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, show i+6*(j+1) = i+5+6*j+1 by omega, pow_succ, mul_two]
      exact add_le_add ((bg l).trans (pow_le_pow_right₀ (by norm_num) (by omega))) (bf l)
    · simp only [sub_mul, sum_sub_distrib]
      convert dvd_add (dvd_sub dg df) (dvd_mul_of_dvd_right (dvd_refl (p^a)) (q^i*p^j))
        using 1 <;> first | rfl | (rw [← e]; ring)

/-- Compress a box of integer coefficient vectors. -/
private theorem compress {N a B M : ℕ} (g : Fin N → ℕ → ℤ)
    (hg : ∀ i l, |g i l| ≤ M)
    (hc : (2*N*B*M+1)^a < B^N) :
    ∃ c : Fin N → ℤ, (∀ i, |c i| ≤ B) ∧ (∃ i, c i ≠ 0) ∧
      ∀ l < a, ∑ i, c i*g i l = 0 := by
  let f := fun (x : Fin N → Fin B) (l : ℕ) => ∑ i, ((x i).val : ℤ)*g i l
  have bound (x : Fin N → Fin B) (l : ℕ) : |f x l| ≤ (N : ℤ)*B*M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin N, (B : ℤ)*M := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((x i).val : ℤ))]
        exact mul_le_mul (by exact_mod_cast (x i).isLt.le) (hg i l) (abs_nonneg _) (by positivity)
      _ = _ := by simp [mul_assoc]
  let enc := fun (x : Fin N → Fin B) (l : Fin a) =>
    (⟨(f x l.val + (N : ℤ)*B*M).toNat, by
      have := (abs_le.mp (bound x l.val)).2
      have he : ((2*N*B*M : ℕ) : ℤ) = 2*((N : ℤ)*B*M) := by push_cast; ring
      omega⟩ : Fin (2*N*B*M+1))
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt enc (by simpa using hc)
  refine ⟨fun i => ((x i).val : ℤ) - (y i).val, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    have := (x i).isLt
    have := (y i).isLt
    rw [abs_le]
    omega
  · dsimp only
    by_contra! h
    exact hne (funext fun i => Fin.ext (by have := h i; omega))
  · intro l hl
    have he := congrArg Fin.val (congrFun hxy ⟨l, hl⟩)
    change (f x l + (N : ℤ)*B*M).toNat = (f y l + (N : ℤ)*B*M).toNat at he
    have bx := (abs_le.mp (bound x l)).1
    have by' := (abs_le.mp (bound y l)).1
    simp only [sub_mul, sum_sub_distrib]
    change f x l - f y l = 0
    omega

/-- Distinct weights give a dominant term in any small relation. -/
private theorem narrow {N : ℕ} (hN : 0 < N) {A : ℤ} (f : Fin N → ℤ)
    (hf : ∀ i, N * |f i| < A) : |∑ i, f i| < A := by
  have hn : (univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩, mem_univ _⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℤ) ≤ N)
  calc
    _ ≤ (N : ℤ) * ∑ i, |f i| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ < ∑ _i : Fin N, A := by
      rw [mul_sum]
      exact sum_lt_sum_of_nonempty hn (fun i _ => hf i)
    _ = _ := by simp

private theorem dominant {N B : ℕ} {A : ℤ} (hN : 0 < N)
    (w : Fin N → ℕ) (W c : Fin N → ℤ) (hw : Function.Injective w)
    (hwpos : ∀ i, 0 < W i) (hc : ∀ i, |c i| ≤ B) (hnz : ∃ i, c i ≠ 0)
    (top : ∀ i, (N : ℤ)*B*W i < A)
    (gap : ∀ i j, w i < w j → (N : ℤ)*B*W i < W j) :
    ¬ A ∣ ∑ i, c i*W i := by
  intro hd
  have hm (i : Fin N) : (N : ℤ)*|c i*W i| ≤ (N : ℤ)*B*W i := by
    rw [abs_mul, abs_of_pos (hwpos i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc i) (by positivity))
      (hwpos i).le
  have small := narrow hN (fun i => c i*W i) (fun i => (hm i).trans_lt (top i))
  have hz : (∑ i, c i*W i) = 0 := by
    by_contra hn
    apply small.not_ge
    apply Int.le_of_dvd (abs_pos.mpr hn)
    rcases le_total 0 (∑ i, c i*W i) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr hd
  obtain ⟨i, hi⟩ := hnz
  obtain ⟨j, hj, hjmax⟩ := (univ.filter fun i => c i ≠ 0).exists_max_image w
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hj0 := (mem_filter.mp hj).2
  have hrem : |∑ i, (c i*W i - if i = j then c j*W j else 0)| < W j := by
    apply narrow hN
    intro k
    by_cases hkj : k = j
    · simpa [hkj] using hwpos j
    by_cases ck : c k = 0
    · simpa [hkj, ck] using hwpos j
    simp only [if_neg hkj, sub_zero]
    exact (hm k).trans_lt (gap k j (lt_of_le_of_ne
      (hjmax k (mem_filter.mpr ⟨mem_univ _, ck⟩)) (fun he => hkj (hw he))))
  simp [sum_sub_distrib, hz, abs_mul, abs_of_pos (hwpos j)] at hrem
  exact hrem.not_ge (le_mul_of_one_le_left (hwpos j).le (by
    have := abs_pos.mpr hj0
    omega))

/-- Take the even j up to a at i=0, odd j below 4a/5 at i=1,
and even j below 3a/5 at i=2. A smaller rectangular subfamily
already supplies the desired count. -/
private theorem weights (a : ℕ) (ha : 12 ≤ a) (ha2 : 2 ∣ a) (ha5 : ¬5 ∣ a) :
    ∃ (N : ℕ) (I J : Fin N → ℕ), 9*a ≤ 8*N ∧ N ≤ 2*a ∧
      (∀ k, I k ≤ 2 ∧ J k < a ∧ 2 ∣ I k + J k ∧ a*I k+5*J k < 5*a) ∧
      Function.Injective (fun k => a*I k + 5*J k) := by
  let b := a/2
  let c := (3*b+3)/4
  let N := b+c+(b+1)/2
  let I := fun k : Fin N => if k.val < b then 0 else if k.val < b+c then 1 else 2
  let J := fun k : Fin N =>
    if k.val < b then 2*k.val else if k.val < b+c then 2*(k.val-b)+1
    else 2*(k.val-(b+c))
  refine ⟨N, I, J, by unfold N c b; omega, by unfold N c b; omega, ?_, ?_⟩
  · intro k
    have hk : k.val < b+c+(b+1)/2 := k.isLt
    dsimp only [I, J]
    split_ifs <;> simp only [mul_zero, mul_one, mul_two] <;> omega
  · intro k l he
    apply Fin.ext
    dsimp only [I, J] at he
    split_ifs at he <;> simp only [mul_zero, mul_one, mul_two] at he <;> omega

private theorem estimates {a N : ℕ} (ha : 12 ≤ a)
    (lo : 9*a ≤ 8*N) (hi : N ≤ 2*a) :
    (2*N*2^(68*a)*2^(6*a)+1)^a < (2^(68*a))^N ∧
      4*(N*2^(68*a))^5 ≤ (2 : ℕ)^(350*a) := by
  have hn : 0 < N := by omega
  have hN : N ≤ 2*2^a := by have := Nat.lt_two_pow_self (n := a); omega
  have h6 : 6 ≤ 2^a := le_trans (by norm_num : 6 ≤ (2 : ℕ)^12)
    (Nat.pow_le_pow_right (by norm_num) ha)
  constructor
  · have hL : 2*N*2^(68*a)*2^(6*a)+1 ≤ 2^(76*a) := calc
      _ ≤ 3*N*2^(68*a)*2^(6*a) := by
        have h : 0 < N*2^(68*a)*2^(6*a) := by positivity
        linarith
      _ ≤ 3*(2*2^a)*2^(68*a)*2^(6*a) := by gcongr
      _ = 6*2^a*2^(68*a)*2^(6*a) := by ring
      _ ≤ 2^a*2^a*2^(68*a)*2^(6*a) := by gcongr
      _ = _ := by simp only [← pow_add]; congr 1; omega
    refine lt_of_le_of_lt (Nat.pow_le_pow_left hL _) ?_
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    nlinarith [Nat.mul_le_mul_right a lo]
  · have h24 : 4*2^5 ≤ 2^a := le_trans (by norm_num : 4*2^5 ≤ (2 : ℕ)^12)
      (Nat.pow_le_pow_right (by norm_num) ha)
    calc
      _ ≤ 4*((2*2^a)*2^(68*a))^5 := by gcongr
      _ = (4*2^5)*((2^a*2^(68*a))^5) := by ring
      _ ≤ 2^a*((2^a*2^(68*a))^5) := by gcongr
      _ ≤ _ := by
        rw [← pow_add, ← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Both signs of q² modulo p give an effective bound on p. -/
private theorem effective {p q t u : ℤ} {a : ℕ} (hp : 1 < p) (hpq : p < q)
    (ha : 12 ≤ a) (ha2 : 2 ∣ a) (ha5 : ¬5 ∣ a)
    (hu : |u| = 1) (ht : p ∣ t) (hqt : q^2 = t+u)
    (e : p + q^5 - q = p^a) : p ≤ 2^(350*a) := by
  by_contra! big
  obtain ⟨N, I, J, lo, hi, spec, inj⟩ := weights a ha ha2 ha5
  obtain ⟨hc, hB⟩ := estimates ha lo hi
  let B : ℕ := 2^(68*a)
  let W := fun i : Fin N => q^(I i)*p^(J i)
  let w := fun i : Fin N => a*I i+5*J i
  have hn : 0 < N := by omega
  have hK : 4*((N : ℤ)*B)^5 < p := by
    refine lt_of_le_of_lt ?_ big
    exact_mod_cast hB
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have aux (i : Fin N) : ∃ g : ℕ → ℤ, (∀ l, |g l| ≤ ((2^(6*a) : ℕ) : ℤ)) ∧
      p^a ∣ W i - ∑ l ∈ range a, g l*t^l := by
    obtain ⟨bi, bj, d, _⟩ := spec i
    obtain ⟨g, bg, hg⟩ := representative (by omega : 0 < a) hu ht hqt e (I i) (J i) d
    refine ⟨g, fun l => (bg l).trans ?_, hg⟩
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  choose g bg dg using aux
  obtain ⟨c, bc, cn, gc⟩ := compress g bg hc
  have hd : p^a ∣ ∑ i, c i*W i := by
    have h := Finset.dvd_sum (s := univ) (fun i _ => dvd_mul_of_dvd_right (dg i) (c i))
    simp only [mul_sub, sum_sub_distrib] at h
    have hg : (∑ i, c i * ∑ l ∈ range a, g i l*t^l) = 0 := by
      simp only [mul_sum, ← mul_assoc]
      rw [sum_comm]
      exact sum_eq_zero fun l hl => by rw [← sum_mul, gc l (mem_range.mp hl), zero_mul]
    rwa [hg, sub_zero] at h
  have q5 : p^a ≤ q^5 := by omega
  have q5' : q^5 ≤ 2*p^a := by
    have h4 : 2 ≤ q^4 := le_trans (by omega : 2 ≤ q)
      (by simpa using pow_le_pow_right₀ (by omega : 1 ≤ q) (by decide : 1 ≤ 4))
    have h2 : 2*q ≤ q^5 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h4 hq0.le
    omega
  have lower (i) : p^(w i) ≤ (W i)^5 := by
    dsimp only [W, w]
    rw [mul_pow, pow_add, pow_mul, mul_comm 5, pow_mul, pow_right_comm q]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) q5 _) (by positivity)
  have upper (i) : (W i)^5 ≤ 4*p^(w i) := by
    dsimp only [W, w]
    rw [mul_pow, pow_add, pow_mul, mul_comm 5, pow_mul, pow_right_comm q, ← mul_assoc]
    have h2 : (2 : ℤ)^I i ≤ 4 := by
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (spec i).1).trans (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) q5' (I i)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have step (i : Fin N) (d : ℕ) (h : w i < d) :
      ((N : ℤ)*B*W i)^5 < p^d := calc
    _ = ((N : ℤ)*B)^5*(W i)^5 := by rw [mul_pow]
    _ ≤ ((N : ℤ)*B)^5*(4*p^(w i)) :=
      mul_le_mul_of_nonneg_left (upper i) (by positivity)
    _ = 4*((N : ℤ)*B)^5*p^(w i) := by ring
    _ < p*p^(w i) := mul_lt_mul_of_pos_right hK (by positivity)
    _ = p^(w i+1) := (pow_succ' _ _).symm
    _ ≤ p^d := pow_le_pow_right₀ hp.le h
  have pos (i) : 0 < W i := by dsimp only [W]; positivity
  refine dominant hn w W c inj pos bc cn ?_ ?_ hd
  · intro i
    apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
    rw [← pow_mul, mul_comm a 5]
    exact step i (5*a) (spec i).2.2.2
  · intro i j h
    exact lt_of_pow_lt_pow_left₀ 5 (pos j).le ((step i (w j) h).trans_le (lower j))

/-- The nonzero roots modulo p are the two rational signs or a square root of -1. -/
private theorem roots {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (e : p^(r+1)+q = q^5+p) :
    (p : ℤ) ∣ (q : ℤ)-1 ∨ (p : ℤ) ∣ (q : ℤ)+1 ∨ (p : ℤ) ∣ (q : ℤ)^2+1 := by
  have he : (p : ℤ)^(r+1)+q = (q : ℤ)^5+p := by exact_mod_cast e
  have hdiv : (p : ℤ) ∣ q * (((q : ℤ)-1)*((q+1)*(q^2+1))) := by
    refine ⟨(p : ℤ)^r-1, ?_⟩
    rw [pow_succ] at he
    linarith
  have hpq' : ¬ (p : ℤ) ∣ q := by
    rw [Int.ofNat_dvd]
    exact fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have h := Nat.prime_iff_prime_int.mp hp
  exact (h.dvd_or_dvd ((h.dvd_or_dvd hdiv).resolve_left hpq')).imp_right h.dvd_or_dvd

/-- The derivative at each rational root equals four. -/
private theorem rational_lift {p q u : ℤ} {r : ℕ} (hr : 1 ≤ r)
    (e : p^(r+1)+q = q^5+p) (hu : u = 1 ∨ u = -1) (hd : p ∣ q-u) :
    p^2 ∣ 4*(q-u)+p := by
  have h : p^2 ∣ (q-u)^2*(q^3+2*u*q^2+3*q+4*u) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _
  convert dvd_sub (pow_dvd_pow p (show 2 ≤ r+1 by omega)) h using 1 <;>
    first | rfl | (rcases hu with rfl | rfl <;> linarith)

/-- For the other two roots, the lift eliminates the square root itself.
The third digit h still encodes q modulo p via 2h ≡ 5q. -/
private theorem quadratic_lift {p q : ℤ} {r : ℕ} (hp : 0 < p) (hr : 3 ≤ r)
    (e : p^(r+1)+q = q^5+p) (hd : p ∣ q^2+1) :
    ∃ h : ℤ, p^3*h = 8*(q^2+1) + 4*p*q + 3*p^2 ∧ p ∣ 4*h^2+25 := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨s, rfl⟩ : ∃ s, r = s+3 := ⟨r-3, by omega⟩
  let v := 3*d^2-p*d^3+p^(s+2)*q
  have hv : p*v = 2*d+q := by
    apply mul_left_cancel₀ hp.ne'
    dsimp only [v]
    linear_combination q*e + (q^4-q^2+q^2*p*d+p^2*d^2-2*p*d)*hd
  let w := d - 2*q*v+p*v^2
  have hw : p*w = 4*d^2+1 := by
    dsimp only [w]
    linear_combination (p*v+2*d-q)*hv - hd
  let h := 3*w-4*d^3+4*p^(s+1)*q
  have hh : p*h = 4*v+3 := by
    dsimp only [h, v]
    linear_combination 3*hw
  have last : 2*h-5*q = p*(4*v-3*q*h+6*v^2-2*d*w+8*p^s*q) := by
    have hdef : h = 3*w-4*d^3+4*p^(s+1)*q := rfl
    have wdef : w = d-2*q*v+p*v^2 := rfl
    linear_combination 2*hdef + 6*wdef + 2*d*hw + 3*q*hh - 4*hv
  refine ⟨h, ?_, ?_⟩
  · linear_combination p^2*hh + 4*p*hv - 8*hd
  · refine ⟨(4*v-3*q*h+6*v^2-2*d*w+8*p^s*q)*(2*h+5*q)+25*d, ?_⟩
    linear_combination (2*h+5*q)*last + 25*hd

/-- For r equal to five or seven, Fermat's theorem forces p ≡ 1 mod r. -/
private theorem short_residue {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp73 : 73 ≤ p) (hr : r = 5 ∨ r = 7) (div : 2*r ∣ q-1)
    (e : p^(r+1)+q = q^5+p) : r ∣ p-1 := by
  have hm : r.Prime := by rcases hr with rfl | rfl <;> norm_num
  have : Fact r.Prime := ⟨hm⟩
  have hq1 : (q : ZMod r) = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_trans (dvd_mul_left r 2) div)
    rwa [Nat.cast_sub hq.one_le, Nat.cast_one, sub_eq_zero] at this
  have hp0 : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hm hp]
    omega
  have he := congrArg (fun x : ℕ => (x : ZMod r)) e
  push_cast at he
  rw [hq1, one_pow, add_comm 1, add_left_inj, pow_succ, ZMod.pow_card] at he
  have hp1 : (p : ZMod r) = 1 := mul_right_cancel₀ hp0 (he.trans (one_mul _).symm)
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  rw [Nat.cast_sub hp.one_le, Nat.cast_one, hp1, sub_self]

private theorem no_rational {p q u : ℤ} {r : ℕ} (hp : 121 ≤ p)
    (hr : r = 5 ∨ r = 7) (e : p^(r+1)+q = q^5+p) (hu : u = 1 ∨ u = -1)
    (hd : p ∣ q-u) (upper : q^5 ≤ 2*p^(r+1)) (h2 : 2*p < q) : False := by
  have hp0 : 0 < p := by omega
  have hp2 := Int.le_of_dvd (by omega : 0 < 4*(q-u)+p) (rational_lift (by omega) e hu hd)
  have h8 : q^5 ≤ 2*p^8 := upper.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (by omega)) (by norm_num))
  have hl : p^2 ≤ 6250 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp0 8)
    calc
      _ = (p^2)^5 := by ring
      _ ≤ (5*q)^5 := pow_le_pow_left₀ (by positivity) (by omega) _
      _ = 5^5*q^5 := by ring
      _ ≤ 5^5*(2*p^8) := mul_le_mul_of_nonneg_left h8 (by norm_num)
      _ = _ := by ring
  nlinarith

private theorem residue_h {p q h : ℤ} (hp : p % 168 = 1) (hq : q % 14 = 1)
    (e : p^3*h = 8*(q^2+1)+4*p*q+3*p^2) :
    h % 168 = 23 ∨ h % 168 = 135 := by
  have hp' : p ≡ 1 [ZMOD 168] := hp
  have hq' := (Int.mod_modEq q 168).symm
  have hx : h ≡ 8*((q%168)^2+1)+4*1*(q%168)+3*1^2 [ZMOD 168] := calc
    h = 1^3*h := by ring
    _ ≡ p^3*h [ZMOD 168] := (hp'.symm.pow 3).mul_right h
    _ = _ := e
    _ ≡ _ [ZMOD 168] := (((hq'.pow 2).add_right 1).mul_left 8).add
      ((hp'.mul_left 4).mul hq') |>.add ((hp'.pow 2).mul_left 3)
  change h%168 = (8*((q%168)^2+1)+4*1*(q%168)+3*1^2)%168 at hx
  have hq₀ : q%168 = 1 ∨ q%168 = 15 ∨ q%168 = 29 ∨ q%168 = 43 ∨
      q%168 = 57 ∨ q%168 = 71 ∨ q%168 = 85 ∨ q%168 = 99 ∨ q%168 = 113 ∨
      q%168 = 127 ∨ q%168 = 141 ∨ q%168 = 155 := by omega
  rw [hx]
  rcases hq₀ with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem no_six {p q h : ℤ} (hp : 121 ≤ p) (hq : 2*p < q)
    (e : p^3*h = 8*(q^2+1)+4*p*q+3*p^2) (upper : q^5 ≤ 2*p^6) : False := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hh : 0 < h := pos_of_mul_pos_right (by rw [e]; positivity) (by positivity : 0 ≤ p^3)
  have h3 : p^3 ≤ 12*q^2 := by
    refine le_trans (le_mul_of_one_le_right (by positivity) (by omega : 1 ≤ h)) ?_
    rw [e]
    nlinarith
  have hf : p^3 ≤ 995328 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp0 12)
    calc
      _ = (p^3)^5 := by ring
      _ ≤ (12*q^2)^5 := pow_le_pow_left₀ (by positivity) h3 _
      _ = 12^5*(q^5)^2 := by ring
      _ ≤ 12^5*(2*p^6)^2 := by gcongr
      _ = _ := by ring
  have := pow_le_pow_left₀ (by norm_num) hp 3
  norm_num at this
  omega

private theorem no_eight {p q h : ℤ} (hp : 337 ≤ p) (hp' : p%168 = 1)
    (hq' : q%14 = 1) (hq : 4*p < q) (e : p^3*h = 8*(q^2+1)+4*p*q+3*p^2)
    (d : p ∣ 4*h^2+25) (lower : p^8 ≤ q^5) (upper : q^5 ≤ 2*p^8) : False := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hh : 0 < h := pos_of_mul_pos_right (by rw [e]; positivity) (by positivity : 0 ≤ p^3)
  have hlo : 32768*p ≤ h^5 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp0 15)
    calc
      _ = 8^5*(p^8)^2 := by ring
      _ ≤ 8^5*(q^5)^2 := by gcongr
      _ = (8*q^2)^5 := by ring
      _ ≤ (p^3*h)^5 := pow_le_pow_left₀ (by positivity) (by rw [e]; nlinarith) _
      _ = _ := by ring
  have h23 : 23 < h := by
    by_contra! hle
    have := pow_le_pow_left₀ hh.le hle 5
    norm_num at this
    omega
  have hhi : h^5 ≤ 400000*p := by
    apply le_of_mul_le_mul_left _ (pow_pos hp0 15)
    calc
      _ = (p^3*h)^5 := by ring
      _ ≤ (10*q^2)^5 := pow_le_pow_left₀ (by positivity) (by rw [e]; nlinarith) _
      _ = 10^5*(q^5)^2 := by ring
      _ ≤ 10^5*(2*p^8)^2 := by gcongr
      _ = _ := by ring
  have hsq := Int.le_of_dvd (by positivity : 0 < 4*h^2+25) d
  have hcube : h^3 ≤ 2000000 := by
    apply le_of_mul_le_mul_left _ (pow_pos hh 2)
    rw [← pow_add, show 2 + 3 = (5 : ℕ) by decide]
    nlinarith
  have hu : h < 135 := by
    by_contra! hle
    have := pow_le_pow_left₀ (by norm_num) hle 3
    norm_num at this
    omega
  have := residue_h hp' hq' e
  omega

private theorem cutoff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp73 : 73 ≤ p) (hp24 : p%24 = 1) (hpq : p < q) (hr : 4 < r)
    (ho : Odd r) (cop : Nat.Coprime 5 (r+1)) (div : 2*r ∣ q-1)
    (e : p^(r+1)+q = q^5+p) : 11 ≤ r := by
  by_contra! hsmall
  have h9 : r ≠ 9 := by rintro rfl; norm_num [Nat.Coprime] at cop
  have h57 : r = 5 ∨ r = 7 := by unfold Odd at ho; omega
  have hrp := short_residue hp hq hp73 h57 div e
  have hp121 : (121 : ℤ) ≤ p := by rcases h57 with rfl | rfl <;> omega
  have hp0 : 0 < (p : ℤ) := by omega
  have hq0 : 0 < (q : ℤ) := by omega
  have he : (p : ℤ)^(r+1)+q = (q : ℤ)^5+p := by exact_mod_cast e
  have lower : (p : ℤ)^(r+1) ≤ (q : ℤ)^5 := by omega
  have upper : (q : ℤ)^5 ≤ 2*(p : ℤ)^(r+1) := by
    have h4 : 2 ≤ (q : ℤ)^4 := le_trans (by omega : (2 : ℤ) ≤ q)
      (by simpa using pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ q) (by decide : 1 ≤ 4))
    have h2 : 2*(q : ℤ) ≤ (q : ℤ)^5 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right h4 hq0.le
    omega
  have h2 : 2*(p : ℤ) < q := by
    apply lt_of_pow_lt_pow_left₀ 5 hq0.le
    rw [mul_pow]
    calc
      _ < (p : ℤ)*(p : ℤ)^5 := mul_lt_mul_of_pos_right (by norm_num; omega) (by positivity)
      _ = (p : ℤ)^6 := by ring
      _ ≤ (p : ℤ)^(r+1) := pow_le_pow_right₀ (by omega) (by omega)
      _ ≤ _ := lower
  rcases roots hp hq hpq e with pos | neg | quad
  · exact no_rational hp121 h57 he (Or.inl rfl) pos upper h2
  · exact no_rational hp121 h57 he (Or.inr rfl) neg upper h2
  obtain ⟨h, hx, hd⟩ := quadratic_lift hp0 (by omega) he quad
  rcases h57 with rfl | rfl
  · exact no_six hp121 h2 hx upper
  · have hn : p ≠ 169 := by rintro rfl; norm_num at hp
    have hp337 : (337 : ℤ) ≤ p := by omega
    have h4 : 4*(p : ℤ) < q := by
      apply lt_of_pow_lt_pow_left₀ 5 hq0.le
      rw [mul_pow]
      have h3 := pow_le_pow_left₀ (by norm_num) hp337 3
      norm_num at h3
      calc
        _ < (p : ℤ)^3*(p : ℤ)^5 := mul_lt_mul_of_pos_right (by norm_num; omega) (by positivity)
        _ = (p : ℤ)^8 := by ring
        _ ≤ _ := lower
    exact no_eight hp337 (by omega) (by omega) h4 hx hd lower upper

/-- Rational roots. The second congruence fixes the next digit. -/
def H1 : Prop :=
  ∀ (p q r : ℕ) (u : ℤ), p.Prime → q.Prime → 73 ≤ p → p%24 = 1 → p < q →
    11 ≤ r → Odd r → Nat.Coprime 5 (r+1) →
    orderOf ((p : ZMod q)^2) = r → 2*r ∣ q-1 → p ≤ 2^(350*(r+1)) →
    (u = 1 ∨ u = -1) → (p : ℤ) ∣ (q : ℤ)-u →
    (p : ℤ)^2 ∣ 4*((q : ℤ)-u)+p → p^(r+1)+q = q^5+p → False

/-- Quadratic roots, with the lift to precision p³ and a constraint on its quotient. -/
def H2 : Prop :=
  ∀ (p q r : ℕ) (h : ℤ), p.Prime → q.Prime → 73 ≤ p → p%24 = 1 → p < q →
    11 ≤ r → Odd r → Nat.Coprime 5 (r+1) →
    orderOf ((p : ZMod q)^2) = r → 2*r ∣ q-1 → p ≤ 2^(350*(r+1)) →
    p ∣ q^2+1 → (p : ℤ)^3*h = 8*((q : ℤ)^2+1)+4*p*q+3*p^2 →
    (p : ℤ) ∣ 4*h^2+25 → p^(r+1)+q = q^5+p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R2_H2_R1.H2 := by
  intro h₁ h₂ p q r hp hq hp73 h24 hpq hr odd cop ord div e
  have h11 := cutoff hp hq hp73 h24 hpq hr odd cop div e
  have he : (p : ℤ)^(r+1)+q = (q : ℤ)^5+p := by exact_mod_cast e
  have ha2 : 2 ∣ r+1 := by unfold Odd at odd; omega
  have ha5 : ¬5 ∣ r+1 := by
    intro hd
    have : 5 ∣ 1 := by rw [← cop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hd
    omega
  have bound (u : ℤ) (hu : |u| = 1) (hd : (p : ℤ) ∣ (q : ℤ)^2-u) :
      p ≤ 2^(350*(r+1)) := by
    have hb := effective (by omega : (1 : ℤ) < p) (by omega : (p : ℤ) < q)
      (by omega : 12 ≤ r+1) ha2 ha5 hu hd (by ring) (by omega)
    exact_mod_cast hb
  have rational (u : ℤ) (hu : u = 1 ∨ u = -1) (hd : (p : ℤ) ∣ (q : ℤ)-u) : False := by
    have hs : (p : ℤ) ∣ (q : ℤ)^2-1 := by
      convert dvd_mul_of_dvd_left hd ((q : ℤ)+u) using 1 <;>
        first | rfl | (rcases hu with rfl | rfl <;> ring)
    exact h₁ p q r u hp hq hp73 h24 hpq h11 odd cop ord div (bound 1 (by norm_num) hs)
      hu hd (rational_lift (by omega) he hu hd) e
  rcases roots hp hq hpq e with pos | neg | quad
  · exact rational 1 (Or.inl rfl) pos
  · exact rational (-1) (Or.inr rfl) neg
  obtain ⟨h, hx, hd⟩ := quadratic_lift (by omega) (by omega) he quad
  exact h₂ p q r h hp hq hp73 h24 hpq h11 odd cop ord div
    (bound (-1) (by norm_num) (by rwa [sub_neg_eq_add])) (by exact_mod_cast quad) hx hd e

end OMA.R_oeis_a308394_R2_H2_R1_H2_R1
