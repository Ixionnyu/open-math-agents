import OMAReductions.R_oeis_a082613_R1_H2_R1
import Mathlib

/-!
# Decimal palindromes above exponent 120

Continuation of @AaronChapman's split (PR #241788), for https://oeis.org/A082613.
The digit reconstruction uses the method of R1:
https://github.com/lefttosolve2/open-math-agents/blob/17eb7c7b9c1d9d06639a175676aaad3653a6e905/reductions/oeis-a082613.R1.lean

For 121 ≤ n ≤ 209 the 26 certificates below give a positive palindrome
strictly below 5^n and divisible by 2^n. To find them we lifted the
congruence for mirrored digit weights 10^i + 10^(D-1-i) one bit at a
time, using the middle weight only once. Lattice reduction and nearest
plane search near the centre of the digit box produced the candidates.
The Lean kernel checks the integers directly, independently of the search.

For n > 209 split at 10^(2⌊3n/8⌋+1), which is already below 7^n.
On the 2-side one fixed odd length suffices. On the 5-side only
suffix lengths ⌊n/3⌋ through ⌊3n/8⌋ need to be considered.
In each case divide the low block by the guaranteed prime power before
testing the remaining congruence. Padded reversal retains internal zeroes.
-/

namespace OMA.R_oeis_a082613_R1_H2_R1_H3_R1

open OMA.S_oeis_a082613

private lemma segment {n : ℕ} (a b y : ℕ) (hl : a ≤ n) (hu : n ≤ b)
    (cert : 0 < y ∧ (Nat.digits 10 y).reverse = Nat.digits 10 y ∧ 2 ^ b ∣ y ∧ y < 5 ^ a) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n :=
  ⟨y, cert.1, cert.2.1, (pow_dvd_pow 2 hu).trans cert.2.2.1,
    cert.2.2.2.trans_le (Nat.pow_le_pow_right (by decide) hl)⟩

private theorem through157 {n : ℕ} (h : 121 ≤ n) (hu : n ≤ 157) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n := by
  by_cases h126 : n ≤ 126
  · exact segment 121 126
      84691284856984302548501242033572477395462226459377427533024210584520348965848219648
      h h126 (by decide +kernel)
  by_cases h135 : n ≤ 135
  · exact segment 127 135
      616742386672551008121112402405547526073725565527370625745504204211121800155276683247616
      (by omega) h135 (by decide +kernel)
  by_cases h139 : n ≤ 139
  · exact segment 136 139
      65645636565045341069533866227928647347605460811411806450674374682972266833596014354056563654656
      (by omega) h139 (by decide +kernel)
  by_cases h147 : n ≤ 147
  · exact segment 140 147
      8446352443210368362248475918217513259574748367387837638474759523157128195748422638630123442536448
      (by omega) h147 (by decide +kernel)
  by_cases h155 : n ≤ 155
  · exact segment 148 155
      4853257640666046152986655046231218313378652883930222220393882568733138121326405566892516406660467523584
      (by omega) h155 (by decide +kernel)
  by_cases h156 : n ≤ 156
  · exact segment 156 156
      2515245618065644631645560506763690253836853748594163358533614958473586383520963676050655461364465608165425152
      (by omega) h156 (by decide +kernel)
  exact segment 157 157
      8843857875761684367226780855688178348634934562531438446448341352654394368438718865580876227634861675787583488
      (by omega) hu (by decide +kernel)

private theorem through173 {n : ℕ} (h : 158 ≤ n) (hu : n ≤ 173) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n := by
  by_cases h162 : n ≤ 162
  · exact segment 158 162
      6355412243521369420053727024345517572574734473856284553554826583744374752757155434207273500249631253422145536
      h h162 (by decide +kernel)
  by_cases h166 : n ≤ 166
  · exact segment 163 166
      65413772012734144451317962525626224455146396750932244773437744223905769364155442262652526971315444143721027731456
      (by omega) h166 (by decide +kernel)
  by_cases h167 : n ≤ 167
  · exact segment 167 167
      4855787426134162596259427252648493275509378314248436303526253036348424138739055723948462527249526952614316247875584
      (by omega) h167 (by decide +kernel)
  by_cases h170 : n ≤ 170
  · exact segment 168 170
      441452797133722526978654781236144833587278384291515537444949444735515192483872785338441632187456879625227331797254144
      (by omega) h170 (by decide +kernel)
  by_cases h171 : n ≤ 171
  · exact segment 171 171
      65455554330448067037660255953555764367125542647776830573813531837503867774624552176346755535955206673076084403345555456
      (by omega) h171 (by decide +kernel)
  by_cases h172 : n ≤ 172
  · exact segment 172 172
      67333587392758221972340783042431001940035962466262463395605850659336426266426953004910013424038704327912285729378533376
      (by omega) h172 (by decide +kernel)
  exact segment 173 173
      65835585664555234756532211566166633083715957446850024428704840782442005864475951738033666166511223565743255546658553856
      (by omega) hu (by decide +kernel)

private theorem through197 {n : ℕ} (h : 174 ≤ n) (hu : n ≤ 197) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n := by
  by_cases h177 : n ≤ 177
  · exact segment 174 177
      6144841552615937255543181732937456781416003222671419420033926293300249141762223006141876547392371813455527395162551484416
      h h177 (by decide +kernel)
  by_cases h178 : n ≤ 178
  · exact segment 178 178
      650149886826568242412286646858054037605216738738267887617638626836716788762837837612506730450858646682214242865628688941056
      (by omega) h178 (by decide +kernel)
  by_cases h182 : n ≤ 182
  · exact segment 179 182
      46445622647735069007364641446475720648644466550567104706378731313787360740176505566444684602757464414646370096053774622654464
      (by omega) h182 (by decide +kernel)
  by_cases h187 : n ≤ 187
  · exact segment 183 187
      6944951787846327608368125456563360341465663157288557064660257703077520664607558827513665641430633656545218638067236487871594496
      (by omega) h187 (by decide +kernel)
  by_cases h191 : n ≤ 191
  · exact segment 188 191
      27450543546514053059307127126083553152537655057045256306591699847474899619560365254075055673525135538062172170395035041564534505472
      (by omega) h191 (by decide +kernel)
  by_cases h192 : n ≤ 192
  · exact segment 192 192
      6507780480769827466737074832356738503353376705439383657249825243485843425289427563839345076733533058376532384707376647289670840877056
      (by omega) h192 (by decide +kernel)
  exact segment 193 197
      8883352657330697156234481974251123855564205250623206821281341802854582081431821286023260525024655583211524791844326517960337562533888
      (by omega) hu (by decide +kernel)

private theorem through209 {n : ℕ} (h : 198 ≤ n) (hu : n ≤ 209) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n := by
  by_cases h198 : n ≤ 198
  · exact segment 198 198
      61461534416514399338728696861987209292358333014668364602783174444398189344447138720646386641033385329290278916869682783399341561443516416
      h h198 (by decide +kernel)
  by_cases h202 : n ≤ 202
  · exact segment 199 202
      46631754558234626412204875377452662422545287864759478664439601393415851439310693446687495746878254522426625477357840221462643285545713664
      (by omega) h202 (by decide +kernel)
  by_cases h203 : n ≤ 203
  · exact segment 203 203
      633663849668469305733182893024428495836112337648450536593924447687804090408786744429395635054846733211638594824420398281337503964866948366336
      (by omega) h203 (by decide +kernel)
  by_cases h204 : n ≤ 204
  · exact segment 204 204
      4663346565551560062797504944041523542879838738249493241551418439676466646769348141551423949428378389782453251404494057972600651555656433664
      (by omega) h204 (by decide +kernel)
  exact segment 205 209
      63955486624502732726834611842395189444601763384125450575419741429067748784776092414791457505452148336710644498159324811643862723720542668455936
      (by omega) hu (by decide +kernel)

private theorem small {n : ℕ} (hn : 120 < n) (hu : n ≤ 209) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n := by
  by_cases h157 : n ≤ 157
  · exact through157 (by omega) h157
  by_cases h173 : n ≤ 173
  · exact through173 (by omega) h173
  by_cases h197 : n ≤ 197
  · exact through197 (by omega) h197
  exact through209 (by omega) hu

private theorem mirror {n k u b : ℕ} {d : List ℕ}
    (hk : k ≤ n) (hlen : d.length = k) (hd : ∀ i ∈ d, i < 10)
    (hfirst : d.head! ≠ 0) (hb : b < 10) (hu : 0 < u)
    (hval : Nat.ofDigits 10 d = 2 ^ k * u)
    (hdiv : 2 ^ (n - k) ∣ u + 5 ^ k * (b + 10 * Nat.ofDigits 10 d.reverse)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 10^(2*k+1) := by
  let w := d ++ ([b] ++ d.reverse)
  have legal : ∀ z ∈ w, z < 10 := by
    intro z hz
    simp only [w, List.mem_append, List.mem_singleton, List.mem_reverse] at hz
    rcases hz with h | rfl | h
    · exact hd _ h
    · exact hb
    · exact hd _ h
  have canon : Nat.digits 10 (Nat.ofDigits 10 w) = w := by
    apply Nat.digits_ofDigits 10 (by decide) w legal
    intro hw
    cases he : d with
    | nil => simp [he] at hfirst
    | cons a l =>
      have ha : a ≠ 0 := by simpa [he] using hfirst
      simpa [w, he, List.reverse_cons, List.append_assoc] using ha
  have val : Nat.ofDigits 10 w = 2^k * (u + 5^k * (b + 10 * Nat.ofDigits 10 d.reverse)) := by
    rw [show w = d ++ ([b] ++ d.reverse) by rfl, Nat.ofDigits_append, hlen, hval,
        show (10 : ℕ)^k = 2^k * 5^k by rw [← mul_pow]; norm_num]
    simp [Nat.ofDigits_cons, mul_add, mul_assoc]
  refine ⟨Nat.ofDigits 10 w, ?_, ?_, ?_, ?_⟩
  · rw [val]; positivity
  · unfold IsDecimalPalindrome
    rw [canon]
    simp [w, List.reverse_append, List.append_assoc]
  · rw [val]
    simpa only [← pow_add, Nat.add_sub_of_le hk] using Nat.mul_dvd_mul_left (2^k) hdiv
  · have length : w.length = 2*k+1 := by simp [w, hlen]; omega
    rw [← length]
    exact Nat.ofDigits_lt_base_pow_length (by decide) legal

private lemma split {d : List ℕ} (h : d.reverse = d) :
    ∃ a c : List ℕ, d = a ++ (c ++ a.reverse) ∧ c.length ≤ 1 := by
  let k := d.length / 2
  have le : k ≤ d.length - k := by dsimp [k]; omega
  refine ⟨d.take k, (d.drop k).take (d.length - k - k), ?_, ?_⟩
  · have eq : d.length - k = k + (d.length - k - k) := by omega
    rw [List.reverse_take, h]
    conv_rhs => rhs; rhs; rw [eq, ← List.drop_drop]
    rw [List.take_append_drop, List.take_append_drop]
  · rw [List.length_take, List.length_drop]
    dsimp [k]
    omega

private lemma cap {n : ℕ} (hn : 120 < n) :
    (10 : ℕ) ^ (2 * (3 * n / 8) + 1) ≤ 7 ^ n := by
  by_contra! h
  apply (Nat.pow_lt_pow_left h (by decide : (5 : ℕ) ≠ 0)).not_ge
  rw [← pow_mul, ← pow_mul, mul_comm n 5, pow_mul 7]
  calc
    _ ≤ 10 ^ (4*n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (7 ^ 5) ^ n := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _

private lemma odd_pal {P : ℕ} (hP : 0 < P) (hpal : IsDecimalPalindrome P) (h5 : 5 ∣ P) :
    ¬ 2 ∣ P := by
  intro h
  have ht : 10 ∣ P := by omega
  have zero : (Nat.digits 10 P).head! = 0 := by
    rw [Nat.head!_digits (by decide : 10 ≠ 1), Nat.mod_eq_zero_of_dvd ht]
  have z := Nat.getLast_digit_ne_zero 10 hP.ne'
  unfold IsDecimalPalindrome at hpal
  have ne := Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.mpr hP.ne'
  have aux (l : List ℕ) (hl : l ≠ []) (hh : l.head! = 0) : l.head hl = 0 := by
    cases l with
    | nil => contradiction
    | cons => exact hh
  have hr : (Nat.digits 10 P).reverse ≠ [] := by rwa [hpal]
  exact z ((List.head_reverse hr).symm.trans <| aux _ hr (by rwa [hpal]))

private lemma lower {n k P : ℕ} (hP : 0 < P) (hdiv : 5^n ∣ P) (hs : P < 10^(2*k+1)) :
    n/3 ≤ k := by
  by_contra! h
  apply (Nat.le_of_dvd hP hdiv).not_gt
  calc
    P < 10 ^ (2*k+1) := hs
    _ ≤ 10 ^ (2*(k+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 5 ^ (3*(k+1)) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    _ ≤ 5^n := Nat.pow_le_pow_right (by decide) (by omega)

/-- A single congruence with a variable centre digit. The low half is a
multiple of 2^k, leaving fewer than 5^k nonzero quotients. -/
def H1 : Prop :=
  ∀ n : ℕ, 209 < n →
    let k := 3 * n / 8
    ∃ u b : ℕ, u < 5^k ∧ ¬ 5 ∣ u ∧ b < 10 ∧
      2^(n-k) ∣ u + 5^k * (b + 10 * Nat.ofDigits 10
        (Nat.digitsAppend 10 k (2^k*u)).reverse)

/-- Exclude odd quotients below 2^k for the complementary congruence.
Here e specifies the length of the central block and b its value. -/
def H2 : Prop :=
  ∀ n k u e b : ℕ, 209 < n → n/3 ≤ k → k ≤ 3*n/8 → Odd u → u < 2^k →
    e ≤ 1 → b < 10^e →
    ¬ 5^(n-k) ∣ u + 2^k * (b + 10^e * Nat.ofDigits 10
      (Nat.digitsAppend 10 k (5^k*u)).reverse)

theorem main : H1 → H2 → OMA.R_oeis_a082613_R1_H2_R1.H3 := by
  intro h₁ h₂ n p P hn hp hP _ hpal hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  by_cases hs : n ≤ 209
  · obtain ⟨y, hy, hm, hy2, hlt⟩ := small hn hs
    exact ⟨y, hy, hm, hy2, hlt.le.trans ((Nat.pow_le_pow_left (by omega : 5 ≤ p) n).trans
      (Nat.le_of_dvd hP hd))⟩
  let m := 3*n/8
  obtain ⟨v, b, hv, h5, hb, h2⟩ := h₁ n (by omega)
  let a := Nat.digitsAppend 10 m (2^m*v)
  have size : 2^m*v < 10^m := by
    calc
      _ < 2^m * 5^m := (Nat.mul_lt_mul_left (by positivity)).mpr hv
      _ = 10^m := by rw [← mul_pow]; norm_num
  have ha : a.length = m := Nat.length_digitsAppend (by decide) m size
  have hal : ∀ i ∈ a, i < 10 := fun i hi => Nat.lt_of_mem_digitsAppend (by decide) m i hi
  have hva : Nat.ofDigits 10 a = 2^m*v := by
    unfold a
    rw [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero,
        Nat.ofDigits_digits]
  have hf : a.head! ≠ 0 := by
    intro hz
    have hdv : 10 ∣ 2^m*v := by
      rw [← hva, Nat.dvd_iff_mod_eq_zero, Nat.ofDigits_mod_eq_head!, hz]
    exact h5 ((Nat.prime_five.dvd_mul.mp (dvd_trans (by decide : 5 ∣ 10) hdv)).resolve_left
      (fun he => (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow he)))
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun he => h5 (by rw [he]; exact dvd_zero _))
  obtain ⟨y, hy, hm, hy2, hlt⟩ := mirror (n := n) (k := m) (by dsimp [m]; omega)
    ha hal hf hb hv0 hva h2
  refine ⟨y, hy, hm, hy2, hlt.le.trans ?_⟩
  by_cases hp5 : p = 5
  · subst p
    by_contra! hsmall
    have le : (Nat.digits 10 P).length ≤ 2*m+1 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hsmall
    obtain ⟨d, c, he, hc⟩ := split (d := Nat.digits 10 P) hpal
    rw [he, List.length_append, List.length_append, List.length_reverse] at le
    let k := d.length
    have hk : k ≤ m := by dsimp [k]; omega
    have kn : k ≤ n := by dsimp [m] at hk; omega
    have hklo : n/3 ≤ k := by
      apply lower hP hd
      apply (Nat.digits_length_le_iff (by decide : 1 < 10) P).mp
      rw [he, List.length_append, List.length_append, List.length_reverse]
      dsimp [k]; omega
    have valid : ∀ i ∈ d ++ c, i < 10 := by
      intro i hi
      apply Nat.digits_lt_base (m := P) (by decide)
      rw [he, ← List.append_assoc]
      exact List.mem_append.mpr (Or.inl hi)
    let w := Nat.ofDigits 10 (c ++ d.reverse)
    have val : P = Nat.ofDigits 10 d + 10^k*w := by
      have eq := Nat.ofDigits_digits 10 P
      rw [he, Nat.ofDigits_append] at eq
      exact eq.symm
    have div : 5 ^ k ∣ Nat.ofDigits 10 d := by
      have h := (pow_dvd_pow 5 kn).trans hd
      rw [val] at h
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) k) w)).mp h
    obtain ⟨u, hu⟩ := div
    have hpow : (10 : ℕ)^k = 5^k * 2^k := by rw [← mul_pow]; norm_num
    have eq : P = 5^k * (u + 2^k*w) := by
      rw [val, hu, hpow, mul_add, mul_assoc]
    have odd : Odd u := by
      apply Nat.not_even_iff_odd.mp
      intro heven
      apply odd_pal hP hpal ((dvd_pow_self 5 (by omega : n ≠ 0)).trans hd)
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_add (even_iff_two_dvd.mp heven)
        (dvd_mul_of_dvd_left (dvd_pow_self 2 (show k ≠ 0 by omega)) _)) _
    have bound : u < 2^k := by
      apply (Nat.mul_lt_mul_left (by positivity : 0 < 5^k)).mp
      rw [← hu, ← hpow]
      exact Nat.ofDigits_lt_base_pow_length (by decide)
        (fun i hi => valid i (List.mem_append.mpr (Or.inl hi)))
    have pad : Nat.digitsAppend 10 k (5^k*u) = d := by
      rw [← hu]
      exact (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) k).1
        ⟨rfl, fun i hi => valid i (List.mem_append.mpr (Or.inl hi))⟩
    have central : Nat.ofDigits 10 c < 10^c.length :=
      Nat.ofDigits_lt_base_pow_length (by decide)
        (fun i hi => valid i (List.mem_append.mpr (Or.inr hi)))
    apply h₂ n k u c.length (Nat.ofDigits 10 c) (by omega) hklo hk odd bound hc central
    rw [pad, ← Nat.ofDigits_append]
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 5^k)
    rw [← pow_add, Nat.add_sub_of_le kn, ← eq]
    exact hd
  · exact (cap hn).trans ((Nat.pow_le_pow_left (by omega : 7 ≤ p) n).trans
      (Nat.le_of_dvd hP hd))

end OMA.R_oeis_a082613_R1_H2_R1_H3_R1
