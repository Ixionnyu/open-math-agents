import OMAStatements.S_oeis_a326410

-- Credit: @Ixionnyu
-- Use a fixed height rather than an arbitrary neighborhood. The positivity
-- restriction on injectivity addresses the zero-index issue noted by
-- @saphitv and @dzako on the earlier reduction.
namespace OMA.R_oeis_a326410_R2

open OMA.S_oeis_a326410

/-- At step k exactly the first q legs have ended. -/
theorem ray_direction (k q : ℕ) (lo : (q + 1)^2 < 4*k) (hi : 4*k ≤ (q + 2)^2) :
    dir k = q % 4 := by
  have hq : q < k := by
    have h : 4*q ≤ (q + 1)^2 := by cases q <;> nlinarith
    omega
  have hset : (Finset.range k).filter (fun j => 1 ≤ j ∧ (j + 1)^2 / 4 < k) =
      Finset.Icc 1 q := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hj, hjk⟩
      refine ⟨hj, ?_⟩
      by_contra! h
      have := Nat.pow_le_pow_left (show q + 2 ≤ j + 1 by omega) 2
      omega
    · rintro ⟨hj, hjq⟩
      have := Nat.pow_le_pow_left (Nat.add_le_add_right hjq 1) 2
      omega
  simp [dir, hset]

/-- Sum the constant displacement along any part of one leg. -/
theorem ray_segment (b l q : ℕ) (u v : ℤ)
    (lo : (q + 1)^2 < 4*b) (hi : 4*(b + l) ≤ (q + 2)^2 + 4)
    (hv : ∀ i, dir i = q % 4 → dirvec i = (u, v)) :
    pos (b + l) = ((pos b).1 + l*u, (pos b).2 + l*v) := by
  have hb : 1 ≤ b := by omega
  have hbl : b ≤ b + l := by omega
  have hvec (i) (hi' : i ∈ Finset.Ico b (b+l)) : dirvec i = (u, v) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hi'
    exact hv i (ray_direction i q (by omega) (by omega))
  have hs (f : ℤ × ℤ → ℤ) :
      ∑ i ∈ Finset.Ico 1 (b+l), f (dirvec i) =
      (∑ i ∈ Finset.Ico 1 b, f (dirvec i)) + l * f (u, v) := by
    rw [← Finset.sum_Ico_consecutive _ hb hbl]
    congr 1
    rw [Finset.sum_congr rfl (fun i hi => congrArg f (hvec i hi))]
    simp
  exact Prod.ext (hs Prod.fst) (hs Prod.snd)

/-- The first point on each upward leg. -/
theorem ray_corner (r : ℕ) :
    pos ((2*r+1)^2 + 1) = ((r:ℤ)+1, -(r:ℤ)) := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    let a := (2*r+1)^2 + 1
    let b := a + (2*r+1)
    let c := b + (2*r+2)
    let d := c + (2*r+2)
    have h₁ := ray_segment a (2*r+1) (4*r+1) 0 1
      (by dsimp [a]; nlinarith) (by dsimp [a]; nlinarith)
      (by intro i hi; unfold dirvec; rw [hi, show (4*r+1)%4 = 1 by omega]; rfl)
    have h₂ := ray_segment b (2*r+2) (4*r+2) (-1) 0
      (by dsimp [b,a]; nlinarith) (by dsimp [b,a]; nlinarith)
      (by intro i hi; unfold dirvec; rw [hi, show (4*r+2)%4 = 2 by omega]; rfl)
    have h₃ := ray_segment c (2*r+2) (4*r+3) 0 (-1)
      (by dsimp [c,b,a]; nlinarith) (by dsimp [c,b,a]; nlinarith)
      (by intro i hi; unfold dirvec; rw [hi, show (4*r+3)%4 = 3 by omega]; rfl)
    have h₄ := ray_segment d (2*r+3) (4*r+4) 1 0
      (by dsimp [d,c,b,a]; nlinarith) (by dsimp [d,c,b,a]; nlinarith)
      (by intro i hi; unfold dirvec; rw [hi, show (4*r+4)%4 = 0 by omega]; rfl)
    rw [show (2*r.succ+1)^2+1 = d + (2*r+3) by dsimp [d,c,b,a]; ring, h₄]
    unfold d
    rw [h₃]
    unfold c
    rw [h₂]
    unfold b
    rw [h₁]
    unfold a
    rw [ih]
    simp only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_succ,
      Prod.mk.injEq]
    constructor <;> ring

/-- The nonnegative part of the upward leg at horizontal coordinate r. -/
theorem right_edge (r h : ℕ) (hr : 1 ≤ r) (hh : h < r) :
    pos ((2*r-1)^2 + (r+h)) = ((r:ℤ), (h:ℤ)) := by
  obtain _ | r := r
  · omega
  rw [show 2*r.succ-1 = 2*r+1 by omega,
      show (2*r+1)^2 + (r.succ+h) = (2*r+1)^2 + 1 + (r+h) by omega]
  rw [ray_segment _ (r+h) (4*r+1) 0 1 (by nlinarith) (by nlinarith)
    (by intro i hi; unfold dirvec; rw [hi, show (4*r+1)%4 = 1 by omega]; rfl), ray_corner]
  simp


/-- The four required polynomials have no fixed prime divisor: it is
enough to evaluate the product at the arguments zero and two. -/
theorem admissible (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, ¬p ∣ (16*t^2+122*t+237)*(16*t^2+122*t+239)*
      (16*t^2+106*t+181)*(16*t^2+138*t+303) := by
  by_contra! h
  have hd := Nat.dvd_gcd (h 0) (h 2)
  exact hp.not_dvd_one ((show Nat.Coprime
    ((16*0^2+122*0+237)*(16*0^2+122*0+239)*(16*0^2+106*0+181)*(16*0^2+138*0+303))
    ((16*2^2+122*2+237)*(16*2^2+122*2+239)*(16*2^2+106*2+181)*(16*2^2+138*2+303))
    by decide +kernel).gcd_eq_one ▸ hd)

/-- A prime exceeding two cannot occupy an even label. -/
private theorem not_prime_even (n : ℕ) (h : 2 < n) (he : n % 2 = 0) : ¬ n.Prime := by
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero he)
  omega

/-- On the line y = 5, a center at x = 2t + 8 is even. These are precisely
the candidates for primes on its two horizontal and two vertical neighbors. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ t : ℕ, N < t ∧
    (16*t^2+122*t+237).Prime ∧ (16*t^2+122*t+239).Prime ∧
    (16*t^2+106*t+181).Prime ∧ (16*t^2+138*t+303).Prime

/-- The restriction to positive indices matters, since pos 0 = pos 1. -/
def H2 : Prop :=
  ∀ i j, 1 ≤ i → 1 ≤ j → pos i = pos j → i = j

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326410.main := by
  intro primes inj N
  obtain ⟨t, ht, h₁, h₂, h₃, h₄⟩ := primes N
  let L : ℕ := 16*t^2 + 106*t + 180
  let C : ℕ := 16*t^2 + 122*t + 237
  let R : ℕ := 16*t^2 + 138*t + 302
  let x := (2*t:ℤ)+8
  have left (h : ℕ) (hh : h ≤ 2) : pos (L+h) = (x-1,4+(h:ℤ)) := by
    have e : L+h = (2*(2*t+7)-1)^2 + (2*t+7+(4+h)) := by
      rw [show 2*(2*t+7)-1 = 4*t+13 by omega]
      unfold L
      ring
    rw [e, right_edge _ _ (by omega) (by omega)]
    unfold x
    push_cast
    congr 1
    ring
  have center (h : ℕ) (hh : h ≤ 2) : pos (C+h) = (x,4+(h:ℤ)) := by
    have e : C+h = (2*(2*t+8)-1)^2 + (2*t+8+(4+h)) := by
      rw [show 2*(2*t+8)-1 = 4*t+15 by omega]
      unfold C
      ring
    rw [e, right_edge _ _ (by omega) (by omega)]
    unfold x
    push_cast
    rfl
  have right (h : ℕ) (hh : h ≤ 2) : pos (R+h) = (x+1,4+(h:ℤ)) := by
    have e : R+h = (2*(2*t+9)-1)^2 + (2*t+9+(4+h)) := by
      rw [show 2*(2*t+9)-1 = 4*t+17 by omega]
      unfold R
      ring
    rw [e, right_edge _ _ (by omega) (by omega)]
    unfold x
    push_cast
    congr 1
  have pc : pos (C+1) = (x,5) := by simpa using center 1 (by decide)
  have hc : ¬(C+1).Prime := not_prime_even _ (by unfold C; omega) (by unfold C; omega)
  have lc : L+2 < C := by unfold L C; omega
  have cr : C+2 < R := by unfold C R; omega
  have lpos : 2 < L := by unfold L; omega
  have upper : R+1 < 4*(C+1)+10 := by unfold C R; omega
  have l₀ : ¬L.Prime := not_prime_even _ lpos (by unfold L; omega)
  have l₂ : ¬(L+2).Prime := not_prime_even _ (by omega) (by unfold L; omega)
  have r₀ : ¬R.Prime := not_prime_even _ (by omega) (by unfold R; omega)
  have r₂ : ¬(R+2).Prime := not_prime_even _ (by omega) (by unfold R; omega)

  refine ⟨C+1, by unfold C; omega, ?_⟩
  let T : Finset ℕ := {L+1,C,C+2,R+1}
  have eq : ((Finset.range (4*(C+1)+10)).filter
      (fun m => 1 ≤ m ∧ m.Prime ∧ adj m (C+1))) = T := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, T, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_,hm,hp,_,hx,hy⟩
      rw [pc] at hx hy
      simp only [abs_le] at hx hy
      obtain ⟨h,hh,ey⟩ : ∃ h : ℕ, h ≤ 2 ∧ (pos m).2 = 4+(h:ℤ) :=
        ⟨((pos m).2-4).toNat, by omega⟩
      rcases (show (pos m).1 = x-1 ∨ (pos m).1 = x ∨ (pos m).1 = x+1 by omega)
        with ex | ex | ex
      · have em : m = L+h := inj _ _ hm (by omega) (by rw [left h hh]; exact Prod.ext ex ey)
        rw [em] at hp
        interval_cases h
        · exact (l₀ hp).elim
        · exact Or.inl em
        · exact (l₂ hp).elim
      · have em : m = C+h := inj _ _ hm (by omega) (by rw [center h hh]; exact Prod.ext ex ey)
        rw [em] at hp
        interval_cases h
        · exact Or.inr (Or.inl em)
        · exact (hc hp).elim
        · exact Or.inr (Or.inr (Or.inl em))
      · have em : m = R+h := inj _ _ hm (by omega) (by rw [right h hh]; exact Prod.ext ex ey)
        rw [em] at hp
        interval_cases h
        · exact (r₀ hp).elim
        · exact Or.inr (Or.inr (Or.inr em))
        · exact (r₂ hp).elim
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨by omega,by omega,h₃,by omega,?_⟩
        rw [pc, left 1 (by decide)]
        simp
      · refine ⟨by omega,by omega,h₁,by omega,?_⟩
        rw [pc, show pos C = (x,4) by simpa using center 0 (by decide)]
        simp
      · refine ⟨by omega,by omega,h₂,by omega,?_⟩
        rw [pc, center 2 (by decide)]
        simp
      · refine ⟨by omega,by omega,h₄,by omega,?_⟩
        rw [pc, right 1 (by decide)]
        simp
  have tcard : T.card = 4 := by
    have a₁ : L+1 ∉ ({C,C+2,R+1} : Finset ℕ) := by simp; omega
    have a₂ : C ∉ ({C+2,R+1} : Finset ℕ) := by simp; omega
    have a₃ : C+2 ∉ ({R+1} : Finset ℕ) := by simp; omega
    rw [show T = {L+1,C,C+2,R+1} by rfl, Finset.card_insert_of_notMem a₁,
      Finset.card_insert_of_notMem a₂, Finset.card_insert_of_notMem a₃, Finset.card_singleton]
  rw [a, if_neg hc, eq, tcard]
  norm_num

end OMA.R_oeis_a326410_R2
