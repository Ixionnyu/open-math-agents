import OMAReductions.R_oeis_a336344_R1_H2_R2
import Mathlib

/-!
Continued fractions of a ratio and its square, A336344.

Credit: @Ixionnyu. We use the Euclidean-chain lemmas of @chuyeow
and the prime test of the parent reduction. A certificate consists of
two lists of affine partial quotients. The checker below evaluates the
continuants over the nonnegative integers, storing three coefficients
and rejecting any step that would produce a cubic term. Thus a single
calculation certifies every member of an infinite progression.

We cover 100 residue classes with mixtures of the primes 2, 3, 5 and 7.
Each pair (b,a) denotes the partial quotient b+a*t. For example, n = 36*t+38
has witness 12*t+13. Any exceptional initial terms before a chain begins
are handled by explicit finite witnesses. The families differ from the
n = 14,22 mod 32 test discussed in the notes on the parent problem.
The two residual branches distinguish divisibility by three, which forces
the denominator to be a unit modulo three in the first branch.
-/

namespace OMA.R_oeis_a336344_R1_H2_R2_H1_R2
open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

set_option maxHeartbeats 1200000 in
private theorem certify (a b c d : ℕ) (u v : List (ℕ × ℕ)) :
    let step := fun (q : ℕ × ℕ) (z : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × Bool) =>
      let x := z.1
      let y := z.2.1
      ((q.1*x.1 + y.1, q.2*x.1 + q.1*x.2.1 + y.2.1, q.2*x.2.1 + q.1*x.2.2 + y.2.2),
       x, z.2.2 && decide (q.2*x.2.2 = 0) && decide (0 < q.1) &&
          decide (y.1 = 0 → 2 ≤ q.1))
    let start := (((1,0,0),(0,0,0),true) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × Bool)
    u.foldr step start = ((b,a,0),(d,c,0),true) →
    v.foldr step start = ((b^2,2*a*b,a^2),(d^2,2*c*d,c^2),true) →
    0 < d → v.length = 2*u.length →
    ∀ t : ℕ, 1 ≤ c*t+d ∧ c*t+d ≤ a*t+b ∧ Nat.gcd (a*t+b) (c*t+d) = 1 ∧
      cfLen ((a*t+b)^2) ((c*t+d)^2) = 2 * cfLen (a*t+b) (c*t+d) := by
  intro step start hu hv hd hl t
  let val (x : ℕ × ℕ × ℕ) := x.1 + x.2.1*t + x.2.2*t^2
  have sound (l : List (ℕ × ℕ)) (x y : ℕ × ℕ × ℕ)
      (h : l.foldr step start = (x,y,true)) :
      (x = (1,0,0) ∧ y = (0,0,0) ∧ l = []) ∨
      (0 < val y ∧ val y < val x ∧ Nat.gcd (val x) (val y) = 1 ∧ cfLen (val x) (val y) = l.length) := by
    induction l generalizing x y with
    | nil =>
      left
      simp only [List.foldr_nil,start,Prod.mk.injEq] at h
      exact ⟨h.1.symm,h.2.1.symm,rfl⟩
    | cons q l ih =>
      rw [List.foldr_cons] at h
      obtain ⟨X,Y,w,eq⟩ : ∃ X Y w, l.foldr step start = (X,Y,w) :=
        ⟨_,_,_,rfl⟩
      rw [eq] at h
      simp only [step,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨rfl,rfl,⟨⟨⟨rfl,h3⟩,hq⟩,ht⟩⟩ := h
      let Q := q.1 + q.2*t
      have ev : val (q.1*X.1 + Y.1, q.2*X.1 + q.1*X.2.1 + Y.2.1,
          q.2*X.2.1 + q.1*X.2.2 + Y.2.2) = Q * val X + val Y := by
        unfold val Q
        dsimp
        rw [show (q.1 + q.2*t) * (X.1 + X.2.1*t + X.2.2*t^2) =
          q.1*X.1 + (q.2*X.1 + q.1*X.2.1)*t + (q.2*X.2.1 + q.1*X.2.2)*t^2 +
            q.2*X.2.2*t^3 by ring, h3]
        ring
      right
      rw [ev,List.length_cons]
      rcases ih X Y eq with ⟨rfl,rfl,len⟩ | tail
      · have hq2 := ht rfl
        simp only [len,List.length_nil,val,zero_mul,add_zero,mul_one]
        exact terminal Q (by unfold Q; omega)
      · exact prepend Q (by unfold Q; omega) tail
  have h := sound u _ _ hu
  have g := sound v _ _ hv
  rcases h with bad|h
  · have := congrArg Prod.fst bad.2.1
    dsimp at this
    omega
  rcases g with bad|g
  · have := congrArg Prod.fst bad.2.1
    dsimp at this
    nlinarith
  rw [show val (b,a,0) = a*t+b by unfold val; dsimp; ring,
    show val (d,c,0) = c*t+d by unfold val; dsimp; ring] at h
  rw [show val (b^2,2*a*b,a^2) = (a*t+b)^2 by unfold val; dsimp; ring,
    show val (d^2,2*c*d,c^2) = (c*t+d)^2 by unfold val; dsimp; ring] at g
  exact ⟨h.1,h.2.1.le,h.2.2.1,by rw [g.2.2.2,h.2.2.2,hl]⟩

private theorem from_chain {n a b c d : ℕ} (t : ℕ) (e : n = a*t+b)
    (h : ∀ i : ℕ, 1 ≤ c*i+d ∧ c*i+d ≤ a*i+b ∧ Nat.gcd (a*i+b) (c*i+d) = 1 ∧
      cfLen ((a*i+b)^2) ((c*i+d)^2) = 2 * cfLen (a*i+b) (c*i+d)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  rw [e]
  exact ⟨c*t+d,h t⟩

set_option maxHeartbeats 5000000 in
private theorem class_36 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 36 ∈ ([2] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · refine from_chain (n/36 - 2) ?_ (certify 36 74 12 25
      [(2,0),(1,0),(24,12)]
      [(8,0),(1,0),(3,2),(5,0),(7,0),(4,2)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_108 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 108 ∈ ([6,18,26,30,66,90,102] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h
  · refine from_chain (n/108 - 1) ?_ (certify 108 114 36 37
      [(3,0),(12,12),(3,0)]
      [(9,0),(2,2),(35,0),(1,0),(1,2),(9,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 126
    · subst n
      exact ⟨47,by decide +kernel⟩
    refine from_chain (n/108 - 2) ?_ (certify 108 234 72 155
      [(1,0),(1,0),(1,0),(25,12),(3,0)]
      [(2,0),(3,0),(1,0),(1,1),(2,0),(1,0),(1,0),(9,0),(19,9),(3,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/108 - 1) ?_ (certify 108 134 108 131
      [(1,0),(43,36),(1,0),(2,0)]
      [(1,0),(21,18),(1,0),(1,0),(2,0),(2,0),(2,2),(27,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 138
    · subst n
      exact ⟨29,by decide +kernel⟩
    refine from_chain (n/108 - 2) ?_ (certify 108 246 72 163
      [(1,0),(1,0),(1,0),(26,12),(1,0),(2,0)]
      [(2,0),(3,0),(1,0),(1,1),(1,0),(1,0),(35,0),(2,0),(1,1),(1,0),(3,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/108 - 1) ?_ (certify 108 174 36 59
      [(2,0),(1,0),(18,12),(1,0),(2,0)]
      [(8,0),(1,0),(2,2),(3,0),(3,0),(1,0),(2,0),(2,2),(1,0),(8,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/108) ?_ (certify 108 90 36 29
      [(3,0),(9,12),(1,0),(2,0)]
      [(9,0),(1,2),(1,0),(1,0),(2,0),(2,0),(14,18),(3,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 102
    · subst n
      exact ⟨29,by decide +kernel⟩
    refine from_chain (n/108 - 1) ?_ (certify 108 210 72 139
      [(1,0),(1,0),(1,0),(22,12),(1,0),(2,0)]
      [(2,0),(3,0),(1,0),(1,1),(5,0),(1,0),(3,0),(6,0),(1,1),(1,0),(3,0),(2,0)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_288 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 288 ∈ ([10,50] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · refine from_chain (n/288 - 1) ?_ (certify 288 298 48 49
      [(6,0),(12,12),(4,0)]
      [(36,0),(1,1),(71,0),(1,0),(3,4),(8,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 338
    · subst n
      exact ⟨9,by decide +kernel⟩
    refine from_chain (n/288 - 2) ?_ (certify 288 626 48 105
      [(5,0),(1,0),(25,12),(4,0)]
      [(35,0),(1,0),(1,1),(5,0),(7,0),(34,16),(1,0),(3,0)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_300 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 300 ∈ ([218] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · by_cases eq : n = 218
    · subst n
      exact ⟨7,by decide +kernel⟩
    refine from_chain (n/300 - 1) ?_ (certify 300 518 180 311
      [(1,0),(1,0),(1,0),(1,0),(103,60)]
      [(2,0),(1,0),(3,0),(2,0),(3,2),(81,0),(1,0),(4,0),(2,0),(3,2)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_392 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 392 ∈ ([194,362] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · by_cases eq : n = 194
    · subst n
      exact ⟨13,by decide +kernel⟩
    by_cases eq : n = 586
    · subst n
      exact ⟨5,by decide +kernel⟩
    refine from_chain (n/392 - 2) ?_ (certify 392 978 224 559
      [(1,0),(1,0),(2,0),(1,0),(139,56)]
      [(3,0),(16,0),(2,1),(2,0),(3,0),(3,0),(1,0),(51,0),(2,0),(2,1)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 362
    · subst n
      exact ⟨17,by decide +kernel⟩
    by_cases eq : n = 754
    · subst n
      exact ⟨5,by decide +kernel⟩
    refine from_chain (n/392 - 2) ?_ (certify 392 1146 224 655
      [(1,0),(1,0),(2,0),(1,0),(163,56)]
      [(3,0),(16,0),(2,1),(1,0),(6,0),(4,0),(8,0),(12,0),(1,0),(2,1)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_500 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 500 ∈ ([10,30,78,98,110,130,170,210,218,290,330,370,378,418,438,458] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · refine from_chain (n/500 - 1) ?_ (certify 500 510 100 101
      [(5,0),(20,20),(5,0)]
      [(25,0),(2,2),(99,0),(1,0),(1,2),(25,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 530
    · subst n
      exact ⟨31,by decide +kernel⟩
    refine from_chain (n/500 - 2) ?_ (certify 500 1030 200 411
      [(2,0),(1,0),(1,0),(40,20),(1,0),(1,0),(2,0)]
      [(6,0),(3,0),(1,0),(1,1),(3,0),(3,0),(3,0),(1,0),(2,0),(3,0),(1,1),(1,0),(3,0),(6,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 78
    · subst n
      exact ⟨37,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 578 500 573
      [(1,0),(114,100),(1,0),(1,0),(2,0)]
      [(1,0),(57,50),(19,0),(1,0),(1,2),(2,0),(1,0),(5,0),(3,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 98
    · subst n
      exact ⟨9,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 598 500 593
      [(1,0),(118,100),(1,0),(1,0),(2,0)]
      [(1,0),(59,50),(19,0),(1,0),(1,2),(2,0),(3,0),(5,0),(1,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 110
    · subst n
      exact ⟨13,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 610 100 123
      [(4,0),(1,0),(23,20),(1,0),(1,0),(2,0)]
      [(24,0),(1,0),(1,2),(2,0),(7,0),(1,0),(5,0),(2,2),(3,0),(1,0),(1,0),(3,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 130
    · subst n
      exact ⟨3,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 630 100 127
      [(4,0),(1,0),(24,20),(2,0),(2,0)]
      [(24,0),(1,0),(1,2),(1,0),(1,0),(4,0),(2,0),(62,50),(1,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 170
    · subst n
      exact ⟨9,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 670 200 269
      [(2,0),(2,0),(26,20),(2,0),(2,0)]
      [(6,0),(4,0),(1,1),(10,0),(3,0),(1,0),(9,0),(1,1),(4,0),(6,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 210
    · subst n
      exact ⟨13,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 710 100 143
      [(4,0),(1,0),(27,20),(1,0),(1,0),(2,0)]
      [(24,0),(1,0),(1,2),(1,0),(6,0),(1,0),(2,0),(3,0),(1,0),(2,2),(12,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 218
    · subst n
      exact ⟨7,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 718 500 713
      [(1,0),(142,100),(1,0),(1,0),(2,0)]
      [(1,0),(71,50),(19,0),(1,0),(1,2),(1,0),(10,0),(2,0),(1,0),(3,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 290
    · subst n
      exact ⟨39,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 790 100 159
      [(4,0),(1,0),(30,20),(1,0),(4,0)]
      [(24,0),(1,0),(2,2),(5,0),(3,0),(1,0),(4,0),(2,2),(1,0),(24,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 330
    · subst n
      exact ⟨23,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 830 100 167
      [(4,0),(1,0),(32,20),(2,0),(2,0)]
      [(24,0),(1,0),(2,2),(2,0),(1,0),(5,0),(1,0),(82,50),(2,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 370
    · subst n
      exact ⟨17,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 870 200 349
      [(2,0),(2,0),(34,20),(2,0),(2,0)]
      [(6,0),(4,0),(1,1),(2,0),(99,0),(1,0),(1,0),(1,1),(4,0),(6,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 378
    · subst n
      exact ⟨43,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 878 500 873
      [(1,0),(174,100),(1,0),(1,0),(2,0)]
      [(1,0),(87,50),(19,0),(1,0),(2,2),(1,0),(1,0),(4,0),(3,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 418
    · subst n
      exact ⟨3,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 918 500 913
      [(1,0),(182,100),(1,0),(1,0),(2,0)]
      [(1,0),(91,50),(19,0),(1,0),(2,2),(1,0),(2,0),(2,0),(8,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 438
    · subst n
      exact ⟨17,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 938 500 933
      [(1,0),(186,100),(1,0),(1,0),(2,0)]
      [(1,0),(93,50),(19,0),(1,0),(2,2),(1,0),(3,0),(1,0),(4,0),(5,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 458
    · subst n
      exact ⟨9,by decide +kernel⟩
    refine from_chain (n/500 - 1) ?_ (certify 500 958 500 953
      [(1,0),(190,100),(1,0),(1,0),(2,0)]
      [(1,0),(95,50),(19,0),(1,0),(2,2),(1,0),(6,0),(1,0),(4,0),(3,0)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_800 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 800 ∈ ([74,146,234,394,506] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h
  · by_cases eq : n = 74
    · subst n
      exact ⟨21,by decide +kernel⟩
    refine from_chain (n/800 - 1) ?_ (certify 800 874 80 87
      [(10,0),(21,20),(1,0),(3,0)]
      [(100,0),(1,1),(11,0),(1,0),(3,0),(4,0),(4,4),(8,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 146
    · subst n
      exact ⟨23,by decide +kernel⟩
    by_cases eq : n = 946
    · subst n
      exact ⟨25,by decide +kernel⟩
    refine from_chain (n/800 - 2) ?_ (certify 800 1746 80 175
      [(9,0),(1,0),(42,20),(1,0),(3,0)]
      [(99,0),(1,0),(1,1),(5,0),(3,0),(1,0),(4,0),(34,16),(1,0),(3,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 234
    · subst n
      exact ⟨19,by decide +kernel⟩
    refine from_chain (n/800 - 1) ?_ (certify 800 1034 80 103
      [(10,0),(25,20),(1,0),(3,0)]
      [(100,0),(1,1),(3,0),(1,0),(1,0),(28,0),(5,4),(8,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 394
    · subst n
      exact ⟨13,by decide +kernel⟩
    refine from_chain (n/800 - 1) ?_ (certify 800 1194 80 119
      [(10,0),(29,20),(1,0),(3,0)]
      [(100,0),(1,1),(2,0),(16,0),(5,0),(1,0),(5,4),(8,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 506
    · subst n
      exact ⟨45,by decide +kernel⟩
    by_cases eq : n = 1306
    · subst n
      exact ⟨43,by decide +kernel⟩
    refine from_chain (n/800 - 2) ?_ (certify 800 2106 80 211
      [(9,0),(1,0),(51,20),(1,0),(3,0)]
      [(99,0),(1,0),(1,1),(1,0),(1,0),(1,0),(3,0),(1,0),(1,0),(674,256)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_864 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 864 ∈ ([34,42,82,158,162,226,370,410,478,530,594,730] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h
  · refine from_chain (n/864 - 1) ?_ (certify 864 898 432 443
      [(2,0),(36,36),(1,0),(11,0)]
      [(4,0),(9,9),(5,0),(1,0),(65,64),(4,0),(6,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/864 - 1) ?_ (certify 864 906 144 149
      [(6,0),(12,12),(2,0),(2,0),(2,0)]
      [(36,0),(1,1),(35,0),(1,0),(15,16),(1,0),(2,0),(3,0),(1,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 82
    · subst n
      exact ⟨53,by decide +kernel⟩
    refine from_chain (n/864 - 1) ?_ (certify 864 946 432 467
      [(2,0),(38,36),(1,0),(11,0)]
      [(4,0),(9,9),(1,0),(2,0),(278,256),(5,0),(2,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 158
    · subst n
      exact ⟨17,by decide +kernel⟩
    refine from_chain (n/864 - 1) ?_ (certify 864 1022 432 517
      [(1,0),(1,0),(42,36),(12,0)]
      [(3,0),(1,0),(9,9),(1,0),(5,0),(75,64),(1,0),(53,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 162
    · subst n
      exact ⟨13,by decide +kernel⟩
    refine from_chain (n/864 - 1) ?_ (certify 864 1026 144 169
      [(6,0),(14,12),(12,0)]
      [(36,0),(1,1),(5,0),(1,0),(679,576),(6,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/864) ?_ (certify 864 226 432 107
      [(2,0),(8,36),(1,0),(11,0)]
      [(4,0),(2,9),(5,0),(1,0),(15,64),(2,0),(6,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/864) ?_ (certify 864 370 432 179
      [(2,0),(14,36),(1,0),(11,0)]
      [(4,0),(3,9),(1,0),(2,0),(107,256),(1,0),(1,0),(13,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/864) ?_ (certify 864 410 432 211
      [(1,0),(1,0),(16,36),(1,0),(1,0),(2,0),(2,0)]
      [(3,0),(1,0),(3,9),(2,0),(5,0),(1,0),(1,0),(1,4),(2,0),(1,0),(1,0),(1,0),(1,0),(16,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/864) ?_ (certify 864 478 432 233
      [(2,0),(19,36),(2,0),(2,0),(2,0)]
      [(4,0),(4,9),(1,0),(3,0),(1,0),(4,0),(1,4),(1,0),(42,0),(5,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/864) ?_ (certify 864 530 432 271
      [(1,0),(1,0),(21,36),(1,0),(1,0),(2,0),(2,0)]
      [(3,0),(1,0),(4,9),(1,0),(2,0),(2,0),(3,0),(2,4),(5,0),(3,0),(1,0),(2,0),(1,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 594
    · subst n
      exact ⟨7,by decide +kernel⟩
    by_cases eq : n = 1458
    · subst n
      exact ⟨17,by decide +kernel⟩
    refine from_chain (n/864 - 2) ?_ (certify 864 2322 144 389
      [(5,0),(1,0),(31,12),(2,0),(2,0),(2,0)]
      [(35,0),(1,0),(1,1),(1,0),(2,0),(2,0),(3,0),(96,36),(1,0),(2,0),(2,0),(3,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/864) ?_ (certify 864 730 432 371
      [(1,0),(1,0),(29,36),(1,0),(11,0)]
      [(3,0),(1,0),(6,9),(1,0),(3,0),(1,0),(4,0),(3,4),(5,0),(43,0)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_900 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 900 ∈ ([14,134,334,374,394,574,766] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h
  · refine from_chain (n/900 - 1) ?_ (certify 900 914 60 61
      [(14,0),(1,0),(60,60)]
      [(224,0),(1,0),(1,2),(29,0),(31,0),(2,2)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 134
    · subst n
      exact ⟨9,by decide +kernel⟩
    refine from_chain (n/900 - 1) ?_ (certify 900 1034 540 621
      [(1,0),(1,0),(1,0),(1,0),(68,60),(3,0)]
      [(2,0),(1,0),(3,0),(2,0),(1,2),(1,0),(5,0),(1,0),(42,0),(20,18),(1,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 334
    · subst n
      exact ⟨53,by decide +kernel⟩
    refine from_chain (n/900 - 1) ?_ (certify 900 1234 540 741
      [(1,0),(1,0),(1,0),(1,0),(81,60),(1,0),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(2,2),(3,0),(3,0),(8,0),(1,0),(2,0),(3,0),(2,2),(2,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 374
    · subst n
      exact ⟨15,by decide +kernel⟩
    refine from_chain (n/900 - 1) ?_ (certify 900 1274 540 765
      [(1,0),(1,0),(1,0),(1,0),(84,60),(3,0)]
      [(2,0),(1,0),(3,0),(2,0),(2,2),(2,0),(1,0),(1,0),(3,0),(2,0),(2,0),(229,162)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 394
    · subst n
      exact ⟨13,by decide +kernel⟩
    refine from_chain (n/900 - 1) ?_ (certify 900 1294 540 777
      [(1,0),(1,0),(1,0),(1,0),(85,60),(1,0),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(2,2),(2,0),(3,0),(3,0),(5,0),(3,0),(2,0),(2,2),(2,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 574
    · subst n
      exact ⟨27,by decide +kernel⟩
    refine from_chain (n/900 - 1) ?_ (certify 900 1474 540 885
      [(1,0),(1,0),(1,0),(1,0),(97,60),(1,0),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(2,2),(1,0),(5,0),(24,0),(1,0),(4,0),(1,0),(2,2),(2,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/900) ?_ (certify 900 766 540 459
      [(1,0),(1,0),(2,0),(50,60),(1,0),(2,0)]
      [(2,0),(1,0),(3,0),(1,0),(1,0),(1,2),(6,0),(1,0),(41,0),(1,0),(14,18),(3,0)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_1000 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 1000 ∈ ([410,910] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · by_cases eq : n = 410
    · subst n
      exact ⟨7,by decide +kernel⟩
    by_cases eq : n = 1410
    · subst n
      exact ⟨131,by decide +kernel⟩
    refine from_chain (n/1000 - 2) ?_ (certify 1000 2410 800 1927
      [(1,0),(3,0),(1,0),(95,40),(1,0),(1,0),(2,0)]
      [(1,0),(1,0),(1,0),(3,0),(2,0),(1,1),(1,0),(33,0),(23,0),(2,0),(1,1),(1,0),(11,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 910
    · subst n
      exact ⟨31,by decide +kernel⟩
    by_cases eq : n = 1910
    · subst n
      exact ⟨33,by decide +kernel⟩
    refine from_chain (n/1000 - 2) ?_ (certify 1000 2910 800 2327
      [(1,0),(3,0),(1,0),(115,40),(1,0),(1,0),(2,0)]
      [(1,0),(1,0),(1,0),(3,0),(2,0),(2,1),(2,0),(8,0),(93,0),(1,0),(1,1),(1,0),(11,0),(2,0)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_1372 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 1372 ∈ ([10,14,194,234,250,322,390,406,434,486,494,502,530,546,558,574,630,634,670,698,710,714,742,766,770,798,810,814,826,882,938,966,970,1022,1034,1046,1050,1062,1174,1190,1218,1258] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · refine from_chain (n/1372 - 1) ?_ (certify 1372 1382 1372 1375
      [(1,0),(196,196),(2,0),(3,0)]
      [(1,0),(97,98),(1,0),(27,0),(1,2),(1,0),(37,0),(9,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372 - 1) ?_ (certify 1372 1386 196 197
      [(7,0),(28,28),(7,0)]
      [(49,0),(2,2),(195,0),(1,0),(1,2),(49,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 194
    · subst n
      exact ⟨13,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1566 1372 1559
      [(1,0),(222,196),(1,0),(2,0),(2,0)]
      [(1,0),(111,98),(9,0),(3,0),(1,2),(1,0),(21,0),(1,0),(6,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 234
    · subst n
      exact ⟨19,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1606 1372 1599
      [(1,0),(228,196),(2,0),(3,0)]
      [(1,0),(113,98),(1,0),(27,0),(2,2),(3,0),(3,0),(34,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 250
    · subst n
      exact ⟨19,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1622 1372 1615
      [(1,0),(230,196),(1,0),(2,0),(2,0)]
      [(1,0),(115,98),(9,0),(3,0),(2,2),(26,0),(2,0),(1,0),(1,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 322
    · subst n
      exact ⟨17,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1694 196 243
      [(6,0),(1,0),(33,28),(1,0),(2,0),(2,0)]
      [(48,0),(1,0),(1,2),(2,0),(15,0),(1,0),(5,0),(2,2),(3,0),(3,0),(1,0),(3,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 390
    · subst n
      exact ⟨23,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1762 1372 1755
      [(1,0),(250,196),(1,0),(2,0),(2,0)]
      [(1,0),(125,98),(9,0),(3,0),(2,2),(4,0),(7,0),(1,0),(1,0),(5,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 406
    · subst n
      exact ⟨17,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1778 392 509
      [(3,0),(2,0),(35,28),(1,0),(6,0)]
      [(12,0),(4,0),(1,1),(20,0),(9,0),(1,0),(3,0),(1,1),(24,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 434
    · subst n
      exact ⟨11,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1806 392 517
      [(3,0),(2,0),(36,28),(2,0),(3,0)]
      [(12,0),(4,0),(1,1),(14,0),(3,0),(1,0),(13,0),(1,1),(4,0),(12,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 486
    · subst n
      exact ⟨5,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1858 1372 1851
      [(1,0),(264,196),(2,0),(3,0)]
      [(1,0),(131,98),(1,0),(27,0),(2,2),(1,0),(2,0),(114,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 494
    · subst n
      exact ⟨9,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1866 1372 1859
      [(1,0),(265,196),(1,0),(1,0),(3,0)]
      [(1,0),(132,98),(1,0),(1,0),(6,0),(2,0),(2,2),(3,0),(1,0),(85,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 502
    · subst n
      exact ⟨53,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1874 1372 1867
      [(1,0),(266,196),(1,0),(2,0),(2,0)]
      [(1,0),(133,98),(9,0),(3,0),(2,2),(2,0),(2,0),(7,0),(4,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 530
    · subst n
      exact ⟨31,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1902 1372 1895
      [(1,0),(270,196),(1,0),(2,0),(2,0)]
      [(1,0),(135,98),(9,0),(3,0),(2,2),(2,0),(4,0),(7,0),(2,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 546
    · subst n
      exact ⟨53,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1918 392 549
      [(3,0),(2,0),(38,28),(1,0),(2,0),(2,0)]
      [(12,0),(4,0),(1,1),(6,0),(1,0),(1,0),(2,0),(2,0),(1,0),(67,49),(1,0),(6,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 558
    · subst n
      exact ⟨23,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1930 1372 1923
      [(1,0),(274,196),(1,0),(2,0),(2,0)]
      [(1,0),(137,98),(9,0),(3,0),(2,2),(2,0),(18,0),(1,0),(1,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 574
    · subst n
      exact ⟨27,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 1946 196 277
      [(7,0),(39,28),(1,0),(1,0),(3,0)]
      [(49,0),(2,2),(1,0),(4,0),(1,0),(1,0),(1,0),(1,0),(138,98),(7,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 630
    · subst n
      exact ⟨19,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2002 196 285
      [(7,0),(40,28),(1,0),(2,0),(2,0)]
      [(49,0),(2,2),(1,0),(9,0),(3,0),(6,0),(2,2),(1,0),(3,0),(12,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 634
    · subst n
      exact ⟨3,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2006 1372 1999
      [(1,0),(285,196),(1,0),(1,0),(3,0)]
      [(1,0),(142,98),(1,0),(1,0),(6,0),(2,0),(2,2),(2,0),(5,0),(31,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 670
    · subst n
      exact ⟨3,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2042 1372 2035
      [(1,0),(290,196),(1,0),(2,0),(2,0)]
      [(1,0),(145,98),(9,0),(3,0),(2,2),(1,0),(1,0),(1,0),(6,0),(17,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 698
    · subst n
      exact ⟨11,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2070 1372 2063
      [(1,0),(294,196),(1,0),(2,0),(2,0)]
      [(1,0),(147,98),(9,0),(3,0),(2,2),(1,0),(2,0),(4,0),(4,0),(6,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 710
    · subst n
      exact ⟨39,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2082 1372 2075
      [(1,0),(296,196),(2,0),(3,0)]
      [(1,0),(147,98),(1,0),(27,0),(2,2),(1,0),(170,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 714
    · subst n
      exact ⟨13,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2086 196 297
      [(7,0),(42,28),(2,0),(3,0)]
      [(49,0),(3,2),(39,0),(5,0),(2,2),(1,0),(5,0),(8,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 742
    · subst n
      exact ⟨3,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2114 196 303
      [(6,0),(1,0),(42,28),(3,0),(2,0)]
      [(48,0),(1,0),(2,2),(10,0),(3,0),(5,0),(1,0),(2,2),(4,0),(12,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 766 1372 759
      [(1,0),(108,196),(2,0),(3,0)]
      [(1,0),(53,98),(1,0),(27,0),(1,2),(13,0),(5,0),(5,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 770
    · subst n
      exact ⟨13,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2142 196 307
      [(6,0),(1,0),(42,28),(1,0),(6,0)]
      [(48,0),(1,0),(2,2),(7,0),(3,0),(1,0),(6,0),(2,2),(1,0),(48,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 798
    · subst n
      exact ⟨65,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2170 196 311
      [(6,0),(1,0),(43,28),(2,0),(3,0)]
      [(48,0),(1,0),(2,2),(5,0),(1,0),(1,0),(2,0),(154,98),(1,0),(6,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 810
    · subst n
      exact ⟨31,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2182 1372 2175
      [(1,0),(310,196),(1,0),(2,0),(2,0)]
      [(1,0),(155,98),(9,0),(3,0),(2,2),(1,0),(5,0),(1,0),(6,0),(7,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 814 1372 807
      [(1,0),(115,196),(3,0),(2,0)]
      [(1,0),(57,98),(2,0),(1,0),(1,0),(5,0),(1,2),(343,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 826
    · subst n
      exact ⟨27,by decide +kernel⟩
    by_cases eq : n = 2198
    · subst n
      exact ⟨59,by decide +kernel⟩
    refine from_chain (n/1372 - 2) ?_ (certify 1372 3570 392 1019
      [(3,0),(1,0),(1,0),(72,28),(3,0),(2,0)]
      [(12,0),(3,0),(1,0),(1,1),(1,0),(5,0),(1,0),(1,0),(2,0),(3,0),(127,49),(7,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 882
    · subst n
      exact ⟨73,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2254 392 645
      [(3,0),(2,0),(45,28),(1,0),(1,0),(3,0)]
      [(12,0),(4,0),(1,1),(2,0),(1,0),(1,0),(11,0),(2,0),(6,0),(1,1),(2,0),(24,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 938
    · subst n
      exact ⟨15,by decide +kernel⟩
    by_cases eq : n = 2310
    · subst n
      exact ⟨67,by decide +kernel⟩
    refine from_chain (n/1372 - 2) ?_ (certify 1372 3682 392 1051
      [(3,0),(1,0),(1,0),(74,28),(1,0),(1,0),(3,0)]
      [(12,0),(3,0),(1,0),(1,1),(1,0),(13,0),(3,0),(1,0),(12,0),(1,0),(1,1),(1,0),(3,0),(12,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 966 196 137
      [(7,0),(19,28),(1,0),(1,0),(3,0)]
      [(49,0),(1,2),(2,0),(1,0),(1,0),(5,0),(68,98),(1,0),(1,0),(3,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 970
    · subst n
      exact ⟨23,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2342 1372 2335
      [(1,0),(333,196),(1,0),(1,0),(3,0)]
      [(1,0),(166,98),(1,0),(1,0),(6,0),(2,0),(2,2),(1,0),(17,0),(19,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 1022 196 145
      [(7,0),(20,28),(1,0),(2,0),(2,0)]
      [(49,0),(1,2),(2,0),(9,0),(3,0),(3,0),(1,2),(5,0),(2,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 1034 1372 1027
      [(1,0),(146,196),(1,0),(2,0),(2,0)]
      [(1,0),(73,98),(9,0),(3,0),(1,2),(5,0),(1,0),(1,0),(7,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 1046 1372 1039
      [(1,0),(148,196),(2,0),(3,0)]
      [(1,0),(73,98),(1,0),(27,0),(1,2),(2,0),(15,0),(11,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 1050
    · subst n
      exact ⟨47,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2422 392 691
      [(3,0),(1,0),(1,0),(48,28),(1,0),(6,0)]
      [(12,0),(3,0),(1,0),(1,1),(87,0),(9,0),(1,1),(1,0),(1,0),(1,0),(7,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 1062 1372 1055
      [(1,0),(150,196),(1,0),(2,0),(2,0)]
      [(1,0),(75,98),(9,0),(3,0),(1,2),(4,0),(1,0),(1,0),(18,0),(2,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 1174 1372 1167
      [(1,0),(166,196),(1,0),(2,0),(2,0)]
      [(1,0),(83,98),(9,0),(3,0),(1,2),(2,0),(1,0),(1,0),(2,0),(26,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 1190
    · subst n
      exact ⟨9,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2562 392 731
      [(3,0),(1,0),(1,0),(51,28),(1,0),(2,0),(2,0)]
      [(12,0),(3,0),(1,0),(1,1),(8,0),(1,0),(4,0),(4,0),(3,0),(1,0),(1,1),(9,0),(1,0),(4,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 1218
    · subst n
      exact ⟨71,by decide +kernel⟩
    refine from_chain (n/1372 - 1) ?_ (certify 1372 2590 392 739
      [(3,0),(1,0),(1,0),(52,28),(3,0),(2,0)]
      [(12,0),(3,0),(1,0),(1,1),(7,0),(2,0),(6,0),(1,0),(91,49),(1,0),(1,0),(3,0)] rfl rfl (by decide) rfl)
    omega
  · refine from_chain (n/1372) ?_ (certify 1372 1258 1372 1251
      [(1,0),(178,196),(1,0),(2,0),(2,0)]
      [(1,0),(89,98),(9,0),(3,0),(1,2),(1,0),(1,0),(33,0),(1,0),(4,0)] rfl rfl (by decide) rfl)
    omega

set_option maxHeartbeats 5000000 in
private theorem class_1764 (n : ℕ) (hn : 71 ≤ n)
    (h : n % 1764 ∈ ([662,734,1418] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · by_cases eq : n = 662
    · subst n
      exact ⟨9,by decide +kernel⟩
    refine from_chain (n/1764 - 1) ?_ (certify 1764 2426 1512 2079
      [(1,0),(5,0),(1,0),(114,84),(1,0),(2,0)]
      [(1,0),(2,0),(1,0),(3,0),(3,0),(1,1),(14,0),(2,0),(3,0),(23,0),(12,9),(3,0)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 734
    · subst n
      exact ⟨21,by decide +kernel⟩
    refine from_chain (n/1764 - 1) ?_ (certify 1764 2498 756 1071
      [(2,0),(3,0),(118,84),(1,0),(2,0)]
      [(5,0),(2,0),(3,0),(1,0),(2,2),(17,0),(1,0),(4,0),(2,0),(229,162)] rfl rfl (by decide) rfl)
    omega
  · by_cases eq : n = 1418
    · subst n
      exact ⟨11,by decide +kernel⟩
    refine from_chain (n/1764 - 1) ?_ (certify 1764 3182 1512 2727
      [(1,0),(5,0),(1,0),(150,84),(1,0),(2,0)]
      [(1,0),(2,0),(1,0),(3,0),(3,0),(1,1),(2,0),(117,0),(9,0),(1,0),(15,9),(3,0)] rfl rfl (by decide) rfl)
    omega

/-- Multiples of three that escape the certified progressions and the parent tests. -/
def H1 : Prop := ∀ n : ℕ, 71 ≤ n → n % 4 = 2 → 3 ∣ n →
    (∀ w ∈ ([(256,34),(256,114),(256,130),(256,146),(256,210),(256,226),(2048,10),(2048,26),
      (2048,274),(2048,322),(2048,354),(2048,610),(2048,650),(2048,674),(2048,762),(2048,770),
      (2048,890),(2048,962),(2048,1090),(2048,1122),(2048,1186),(2048,1194),(2048,1218),(2048,1322),
      (2048,1514),(2048,1538),(2048,1730),(2048,1802),(2048,38),(2048,166),(2048,358),(2048,390),
      (2048,486),(2048,614),(2048,1542),(2048,1830),(2048,1958),(256,30),(256,62),(256,190),
      (2048,158),(2048,478),(2048,510),(2048,1022),(2048,1374),(2048,1438),(2048,1534),(2048,1694),
      (2048,1918)] : List (ℕ × ℕ)), n % w.1 ≠ w.2) →
    (∀ p : ℕ, p.Prime → p ≤ 4093 → p ≤ n → Nat.gcd (n%p) p ≠ 1 ∨
      cfLen (p^2) ((n^2)%(p^2)) + 1 ≠ 2 * (cfLen p (n%p) + 1)) →
    n % 36 ∉ ([2] : List ℕ) →
    n % 108 ∉ ([6,18,26,30,66,90,102] : List ℕ) →
    n % 288 ∉ ([10,50] : List ℕ) →
    n % 300 ∉ ([218] : List ℕ) →
    n % 392 ∉ ([194,362] : List ℕ) →
    n % 500 ∉ ([10,30,78,98,110,130,170,210,218,290,330,370,378,418,438,458] : List ℕ) →
    n % 800 ∉ ([74,146,234,394,506] : List ℕ) →
    n % 864 ∉ ([34,42,82,158,162,226,370,410,478,530,594,730] : List ℕ) →
    n % 900 ∉ ([14,134,334,374,394,574,766] : List ℕ) →
    n % 1000 ∉ ([410,910] : List ℕ) →
    n % 1372 ∉ ([10,14,194,234,250,322,390,406,434,486,494,502,530,546,558,574,630,634,670,698,710,714,742,766,770,798,810,814,826,882,938,966,970,1022,1034,1046,1050,1062,1174,1190,1218,1258] : List ℕ) →
    n % 1764 ∉ ([662,734,1418] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- The remaining numerators prime to three. -/
def H2 : Prop := ∀ n : ℕ, 71 ≤ n → n % 4 = 2 → (¬ 3 ∣ n) →
    (∀ w ∈ ([(256,34),(256,114),(256,130),(256,146),(256,210),(256,226),(2048,10),(2048,26),
      (2048,274),(2048,322),(2048,354),(2048,610),(2048,650),(2048,674),(2048,762),(2048,770),
      (2048,890),(2048,962),(2048,1090),(2048,1122),(2048,1186),(2048,1194),(2048,1218),(2048,1322),
      (2048,1514),(2048,1538),(2048,1730),(2048,1802),(2048,38),(2048,166),(2048,358),(2048,390),
      (2048,486),(2048,614),(2048,1542),(2048,1830),(2048,1958),(256,30),(256,62),(256,190),
      (2048,158),(2048,478),(2048,510),(2048,1022),(2048,1374),(2048,1438),(2048,1534),(2048,1694),
      (2048,1918)] : List (ℕ × ℕ)), n % w.1 ≠ w.2) →
    (∀ p : ℕ, p.Prime → p ≤ 4093 → p ≤ n → Nat.gcd (n%p) p ≠ 1 ∨
      cfLen (p^2) ((n^2)%(p^2)) + 1 ≠ 2 * (cfLen p (n%p) + 1)) →
    n % 36 ∉ ([2] : List ℕ) →
    n % 108 ∉ ([6,18,26,30,66,90,102] : List ℕ) →
    n % 288 ∉ ([10,50] : List ℕ) →
    n % 300 ∉ ([218] : List ℕ) →
    n % 392 ∉ ([194,362] : List ℕ) →
    n % 500 ∉ ([10,30,78,98,110,130,170,210,218,290,330,370,378,418,438,458] : List ℕ) →
    n % 800 ∉ ([74,146,234,394,506] : List ℕ) →
    n % 864 ∉ ([34,42,82,158,162,226,370,410,478,530,594,730] : List ℕ) →
    n % 900 ∉ ([14,134,334,374,394,574,766] : List ℕ) →
    n % 1000 ∉ ([410,910] : List ℕ) →
    n % 1372 ∉ ([10,14,194,234,250,322,390,406,434,486,494,502,530,546,558,574,630,634,670,698,710,714,742,766,770,798,810,814,826,882,938,966,970,1022,1034,1046,1050,1062,1174,1190,1218,1258] : List ℕ) →
    n % 1764 ∉ ([662,734,1418] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

theorem main : H1 → H2 → OMA.R_oeis_a336344_R1_H2_R2.H1 := by
  intro divisible coprime n hn parity old primes
  by_cases h36 : n % 36 ∈ ([2] : List ℕ)
  · exact class_36 n hn h36
  by_cases h108 : n % 108 ∈ ([6,18,26,30,66,90,102] : List ℕ)
  · exact class_108 n hn h108
  by_cases h288 : n % 288 ∈ ([10,50] : List ℕ)
  · exact class_288 n hn h288
  by_cases h300 : n % 300 ∈ ([218] : List ℕ)
  · exact class_300 n hn h300
  by_cases h392 : n % 392 ∈ ([194,362] : List ℕ)
  · exact class_392 n hn h392
  by_cases h500 : n % 500 ∈ ([10,30,78,98,110,130,170,210,218,290,330,370,378,418,438,458] : List ℕ)
  · exact class_500 n hn h500
  by_cases h800 : n % 800 ∈ ([74,146,234,394,506] : List ℕ)
  · exact class_800 n hn h800
  by_cases h864 : n % 864 ∈ ([34,42,82,158,162,226,370,410,478,530,594,730] : List ℕ)
  · exact class_864 n hn h864
  by_cases h900 : n % 900 ∈ ([14,134,334,374,394,574,766] : List ℕ)
  · exact class_900 n hn h900
  by_cases h1000 : n % 1000 ∈ ([410,910] : List ℕ)
  · exact class_1000 n hn h1000
  by_cases h1372 : n % 1372 ∈ ([10,14,194,234,250,322,390,406,434,486,494,502,530,546,558,574,630,634,670,698,710,714,742,766,770,798,810,814,826,882,938,966,970,1022,1034,1046,1050,1062,1174,1190,1218,1258] : List ℕ)
  · exact class_1372 n hn h1372
  by_cases h1764 : n % 1764 ∈ ([662,734,1418] : List ℕ)
  · exact class_1764 n hn h1764
  by_cases hd : 3 ∣ n
  · exact divisible n hn parity hd old primes
      h36 h108 h288 h300 h392 h500 h800 h864 h900 h1000 h1372 h1764
  · exact coprime n hn parity hd old primes
      h36 h108 h288 h300 h392 h500 h800 h864 h900 h1000 h1372 h1764

end OMA.R_oeis_a336344_R1_H2_R2_H1_R2
