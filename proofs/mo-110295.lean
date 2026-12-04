import OMAStatements.S_mo_110295

open PrimeSpectrum OMA.S_mo_110295

private def pointFilter {X : Type*} [TopologicalSpace X] (p : X) : FixedPrimeFilter X where
  sets := {Z | IsClosed Z ∧ p ∈ Z}
  closed _ h := h.1
  univ_mem := ⟨isClosed_univ, Set.mem_univ _⟩
  empty_not_mem := fun h => h.2
  upward h hc hs := ⟨hc, hs h.2⟩
  inter_mem h h' := ⟨h.1.inter h'.1, h.2, h'.2⟩
  prime h h' hu := hu.2.elim (fun hp => Or.inl ⟨h, hp⟩) (fun hp => Or.inr ⟨h', hp⟩)
  fixed := ⟨closure {p}, ⟨isClosed_closure, subset_closure (by simp)⟩,
    fun W h => closure_minimal (Set.singleton_subset_iff.mpr h.2) h.1⟩

private theorem fixedFilter_ext {X : Type*} [TopologicalSpace X] {F G : FixedPrimeFilter X}
    (h : F.sets = G.sets) : F = G := by cases F; cases G; cases h; rfl

private theorem pointFilter_surjective {X : Type*} [TopologicalSpace X] [QuasiSober X] :
    Function.Surjective (pointFilter : X → FixedPrimeFilter X) := by
  intro F
  obtain ⟨Z, hZ, least⟩ := F.fixed
  have mem_iff (W : Set X) (hw : IsClosed W) : W ∈ F.sets ↔ Z ⊆ W :=
    ⟨least W, F.upward hZ hw⟩
  have hclosed : IsClosed Z := F.closed Z hZ
  have hirr : IsIrreducible Z := by
    refine ⟨Set.nonempty_iff_ne_empty.mpr (fun h => F.empty_not_mem (h ▸ hZ)),
      isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    intro U V hu hv hcov
    exact (F.prime hu hv ((mem_iff _ (hu.union hv)).mpr hcov)).imp (least U) (least V)
  obtain ⟨p, hp⟩ := QuasiSober.sober hirr hclosed
  have eq_sets : (pointFilter p).sets = F.sets := by
    ext W
    change (IsClosed W ∧ p ∈ W) ↔ W ∈ F.sets
    exact ⟨fun ⟨hc, hm⟩ => (mem_iff W hc).mpr ((hp.mem_closed_set_iff hc).mp hm),
      fun h => ⟨F.closed W h, (hp.mem_closed_set_iff (F.closed W h)).mpr (least W h)⟩⟩
  exact ⟨p, fixedFilter_ext eq_sets⟩

theorem OMA.solution : type_of% @OMA.S_mo_110295.main := by
  intro R _
  classical
  have mem (p : PrimeSpectrum R) (f : R) : zeroLocus {f} ∈ (pointFilter p).sets ↔ f ∈ p.asIdeal := by
    simp [pointFilter, isClosed_zeroLocus, mem_zeroLocus]
  have inj : Function.Injective (pointFilter : PrimeSpectrum R → FixedPrimeFilter _) := by
    intro p q h
    apply PrimeSpectrum.ext
    ext f
    rw [← mem p f, ← mem q f, h]
  let e := Equiv.ofBijective pointFilter ⟨inj, pointFilter_surjective⟩
  have inv (F : FixedPrimeFilter (PrimeSpectrum R)) (f : R) :
      f ∈ (e.symm F).asIdeal ↔ zeroLocus {f} ∈ F.sets := by
    have h : pointFilter (e.symm F) = F := e.apply_symm_apply F
    calc
      _ ↔ zeroLocus {f} ∈ (pointFilter (e.symm F)).sets := (mem (e.symm F) f).symm
      _ ↔ _ := by rw [h]
  refine ⟨{ toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ _ => Iff.rfl, inv⟩
  · apply continuous_generateFrom_iff.mpr
    rintro U ⟨Z, hc, rfl⟩
    change IsOpen {p : PrimeSpectrum R | ¬ (IsClosed Z ∧ p ∈ Z)}
    simp only [hc, true_and]
    exact hc.isOpen_compl
  · rw [isTopologicalBasis_basic_opens.continuous_iff]
    rintro U ⟨f, rfl⟩
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    refine ⟨zeroLocus {f}, isClosed_zeroLocus _, ?_⟩
    ext F
    change (e.symm F ∈ basicOpen f) ↔ zeroLocus {f} ∉ F.sets
    simp only [mem_basicOpen, inv]
