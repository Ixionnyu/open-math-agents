import OMAStatements.S_mse_5011183

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/658c0fed6c010f7e84eab6773480cc8cfcc2c506/proofs/mse-5011183.lean

open OMA.S_mse_5011183

-- Use the 5-primary subgroup directly. Any root of unity of order prime
-- to 5 would be trivial, even when the ambient ring is noncommutative.
set_option maxHeartbeats 500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5011183.main) := by
  intro H
  obtain ⟨R,_,⟨e⟩⟩ := H 5 (by decide)
  have short {x : R} {n : ℕ} (hx : x^n = 1) (hn : n.Coprime 5) : x = 1 := by
    have nz : n ≠ 0 := by rintro rfl; norm_num at hn
    obtain ⟨u,rfl⟩ := (isUnit_pow_iff nz).mp (hx.symm ▸ isUnit_one)
    have hp : pruferGroup 5 ≤ CommGroup.primaryComponent ℂˣ 5 :=
      (Subgroup.closure_le _).mpr fun _ h => h
    obtain ⟨k,hk⟩ := CommGroup.mem_primaryComponent.mp (hp (e u).property)
    have hu : u^(5^k) = 1 := by
      apply e.injective
      rw [map_pow,map_one]
      exact Subtype.ext hk
    have hm : (u:R)^(5^k) = 1 := by rw [← Units.val_pow_eq_pow_val,hu,Units.val_one]
    have hpow := pow_gcd_eq_one.mpr ⟨hx,hm⟩
    rwa [show n.gcd (5^k) = 1 from hn.pow_right k, pow_one] at hpow
  have neg : (-1:R) = 1 := short neg_one_sq (by decide)
  have two : (2:R) = 0 := by rw [← one_add_one_eq_two, ← add_neg_cancel (1:R), neg]
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ 5 :=
    ⟨_, (Complex.isPrimitiveRoot_exp 5 (by decide)).isUnit_unit (by decide)⟩
  let w : pruferGroup 5 := ⟨ζ, Subgroup.subset_closure ⟨1, by simpa using hζ.pow_eq_one⟩⟩
  obtain ⟨u,hu⟩ := e.surjective w
  have u5 : u^5 = 1 := by
    apply e.injective
    rw [map_pow,hu,map_one]
    exact Subtype.ext hζ.pow_eq_one
  have h5 : (u:R)^5 = 1 := by rw [← Units.val_pow_eq_pow_val,u5,Units.val_one]
  -- The cube collapses in characteristic two.
  have cube (y : R) :
      (1+y+y^4)^3 = 1 + (y^5-1)*(3*y+y^2+3*y^3+3*y^4+y^7) +
        2*(3*y^5+3*y+2*y^2+2*y^3+3*y^4) := by noncomm_ring
  have h3 := cube (u:R)
  rw [h5,two,sub_self,zero_mul,zero_mul,add_zero,add_zero] at h3
  have h := short h3 (by decide)
  rw [add_assoc,add_eq_left] at h
  have h2 : (u:R)^2 = 1 := by
    have z := congrArg (fun x : R => x * (u:R)) h
    rw [add_mul,← sq,← pow_succ,h5,zero_mul] at z
    exact (eq_neg_of_add_eq_zero_left z).trans neg
  have hu1 : u = 1 := Units.ext (short h2 (by decide))
  rw [hu1,map_one] at hu
  exact hζ.ne_one (by decide) (congrArg Subtype.val hu.symm)
