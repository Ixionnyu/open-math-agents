import OMAStatements.S_mse_1054560

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/mse-1054560.lean

open OMA.S_mse_1054560 Polynomial Filter Finset

private theorem affine {a b : ℤ} (ha : 0 < a) :
    Tendsto (fun x : ℤ => a*x+b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop' ha)

private theorem separate {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hz : positivePrime z) (hne : z ≠ p) : ¬ (p:ℤ) ∣ z := by
  obtain ⟨q,hq,rfl⟩ := hz
  exact fun h => hne (by exact_mod_cast
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp h)).symm)

private theorem transfer {a b m : ℤ} (h : a ≡ b [ZMOD m]) (f : ℤ[X]) :
    m ∣ f.eval a ↔ m ∣ f.eval b :=
  (Int.modEq_iff_dvd.mpr (h.dvd.trans (sub_dvd_eval_sub b a f))).dvd_iff

-- Induct directly on admissible residue classes of the input.
-- Only the empty case changes variables in the family of polynomials.
private theorem strengthen (family : Finset ℤ[X] → Prop) (form : ℤ[X] → Prop)
    (closed : ∀ F, family F → ∀ (m : ℕ) (b : ℤ), 0 < m → 0 ≤ b →
      family (F.image fun f => f.comp (C (m:ℤ) * X + C b)))
    (grow : ∀ g, form g → growing g) :
    ordinary family ↔ withComposites family form := by
  refine ⟨?_, fun h F hf ha => h F ∅ hf ha (by simp) (by simp)⟩
  intro h F G hf ha dis hg
  suffices ∀ (m : ℕ) (b : ℤ), 0 < m → 0 ≤ b →
      (∀ q : ℕ, q.Prime → q ∣ m → ∀ f ∈ F, ¬ (q:ℤ) ∣ f.eval b) →
      ∃ᶠ n : ℤ in atTop, realizes F G n ∧ n ≡ b [ZMOD (m:ℤ)] from
    (this 1 0 (by decide) le_rfl (fun q hq hd => (hq.not_dvd_one hd).elim)).mono
      fun _ h => h.1
  induction G using Finset.induction_on with
  | empty =>
    intro m b hm hb valid
    apply (affine (b := b) (show (0:ℤ) < m by positivity)).frequently
    have H := h _ (closed F hf m b hm hb)
    simp only [admissible, realizes, forall_mem_image, eval_comp, eval_add, eval_mul,
      eval_C, eval_X] at H
    refine (H ?_).mono fun n hn => ⟨⟨fun _ h' => hn.1 h', by simp⟩, Int.modEq_iff_dvd.mpr ⟨-n, by ring⟩⟩
    intro q hq
    by_cases hd : q ∣ m
    · exact ⟨0, by simpa using valid q hq hd⟩
    obtain ⟨t,ht⟩ := ha q hq
    obtain ⟨u,hu⟩ := Int.mod_coprime (hq.coprime_iff_not_dvd.mpr hd).symm
    have he : (m:ℤ)*(u*(t-b))+b ≡ t [ZMOD (q:ℤ)] := by
      convert (hu.mul_right (t-b)).add_right b using 1 <;> ring
    exact ⟨u*(t-b), fun f h' hv => ht f h' ((transfer he f).mp hv)⟩
  | @insert g G _ ih =>
    intro m b hm hb valid
    rw [forall_mem_insert] at hg
    specialize ih (dis.mono_right (subset_insert _ _)) hg.2
    have diff : ∀ᶠ n : ℤ in atTop, ∀ f ∈ F, f.eval n ≠ g.eval n := by
      apply (eventually_all_finset F).mpr
      intro f h'
      have ne : f ≠ g := fun e => disjoint_left.mp dis h' (e ▸ mem_insert_self _ _)
      simpa [Set.mem_compl_iff, IsRoot, sub_eq_zero] using
        atTop_le_cofinite (finite_setOfPred_isRoot (sub_ne_zero.mpr ne)).compl_mem_cofinite
    have large := grow g hg.1
    by_contra no
    obtain ⟨t,⟨⟨ht,htm⟩,hne,ht0,hgt,fail⟩⟩ :=
      ((ih m b hm hb valid).and_eventually (diff.and ((eventually_ge_atTop 0).and
        ((large.eventually (eventually_gt_atTop 1)).and (not_frequently.mp no))))).exists
    have prime : positivePrime (g.eval t) := by
      by_contra h'
      exact fail ⟨⟨ht.1, (forall_mem_insert _ _ _).mpr ⟨⟨hgt,h'⟩,ht.2⟩⟩,htm⟩
    obtain ⟨p,hp,he⟩ := prime
    -- Freeze the prime value g(t) as a proper divisor throughout a tail.
    have more := ih (m*p) t (Nat.mul_pos hm hp.pos) ht0 (by
      intro q hq hd f h'
      rcases hq.dvd_mul.mp hd with hqm | hqp
      · exact fun h => valid q hq hqm f h' ((transfer
          (htm.of_dvd (Int.natCast_dvd_natCast.mpr hqm)) f).mp h)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        exact separate hq (ht.1 f h') (he ▸ hne f h'))
    apply no
    apply (more.and_eventually (large.eventually (eventually_gt_atTop (p:ℤ)))).mono
    rintro n ⟨⟨hn,hnm⟩,hbig⟩
    rw [Nat.cast_mul] at hnm
    refine ⟨⟨hn.1, (forall_mem_insert _ _ _).mpr ⟨⟨hgt.trans (by rwa [he]), ?_⟩,hn.2⟩⟩,
      (hnm.of_dvd (dvd_mul_right _ _)).trans htm⟩
    exact fun h => separate hp h hbig.ne' ((transfer
      (hnm.of_dvd (dvd_mul_left _ _)) g).mpr (by rw [he]))

theorem OMA.solution : type_of% @OMA.S_mse_1054560.main := by
  refine ⟨strengthen _ _ ?_ ?_, strengthen _ _ ?_ (fun _ h => h)⟩
  · intro F hf m b hm hb q hq
    obtain ⟨f,hf',rfl⟩ := mem_image.mp hq
    obtain ⟨s,t,hs,rfl⟩ := hf f hf'
    refine ⟨s*m, s*b.toNat+t, Nat.mul_pos hs hm, ?_⟩
    simp [add_comp, mul_comp, Int.toNat_of_nonneg hb, mul_add, ← mul_assoc, add_assoc]
  · rintro _ ⟨a,b,ha,rfl⟩
    simpa [growing] using affine (b := b) (show (0:ℤ) < a by positivity)
  · rintro _ ⟨f,rfl,hg,hi⟩ m b hm _
    let L : ℤ[X] := C (m:ℤ)*X+C b
    refine ⟨f.comp L, by simp [L], ?_, ?_⟩
    · simpa [growing, L, eval_comp, Function.comp_def] using
        hg.comp (affine (b := b) (show (0:ℤ) < m by positivity))
    · let _ : Invertible (m:ℚ) := invertibleOfNonzero (by positivity)
      let e := algEquivCMulXAddC (m:ℚ) (b:ℚ)
      simpa [e, L, map_comp, algEquivCMulXAddC_apply, ← comp_eq_aeval] using
        (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mpr hi
