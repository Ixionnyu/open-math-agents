import OMAStatements.S_mo_490433

/- Uses the finite-set image and surjectivity lemmas to recover the colors.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/59deab57f005290c86fd1b8b1253f298833877a3/proofs/mo-490433.lean -/

open Finset OMA.S_mo_490433
open scoped BigOperators

private abbrev OntoPalette (m : ℕ) {q : ℕ} (S : Finset (Fin q)) :=
  {f : Fin m → S // Function.Surjective f}

private abbrev PaletteData (m n q : ℕ) :=
  Σ S : Finset (Fin q), OntoPalette m S × (Fin n → ↥(Sᶜ))

private def join {m n q : ℕ} (p : PaletteData m n q) : Coloring m n q :=
  ⟨(fun i => (p.2.1.val i).val, fun j => (p.2.2 j).val), by
    intro i j he
    have hl := (p.2.1.val i).property
    have hr := Finset.mem_compl.mp (p.2.2 j).property
    change (p.2.1.val i).val = (p.2.2 j).val at he
    apply hr
    rw [← he]
    exact hl⟩

private lemma palette_image {m q : ℕ} {S : Finset (Fin q)} (f : OntoPalette m S) :
    univ.image (fun i => (f.val i).val) = S := by
  change univ.image (Subtype.val ∘ f.val) = S
  rw [← image_image, image_univ_of_surjective f.property, univ_eq_attach, attach_image_val]

private theorem join_injective (m n q : ℕ) : Function.Injective (@join m n q) := by
  intro p p' he
  obtain ⟨S, f, g⟩ := p
  obtain ⟨T, F, G⟩ := p'
  have hl (i : Fin m) : (f.val i).val = (F.val i).val :=
    congrArg (fun c : Coloring m n q => c.val.1 i) he
  have hr (j : Fin n) : (g j).val = (G j).val :=
    congrArg (fun c : Coloring m n q => c.val.2 j) he
  have hST : S = T := by
    rw [← palette_image f, ← palette_image F, funext hl]
  subst T
  have hf : f = F := Subtype.ext (funext fun i => Subtype.ext (hl i))
  have hg : g = G := funext fun j => Subtype.ext (hr j)
  rw [hf, hg]

private theorem join_surjective (m n q : ℕ) : Function.Surjective (@join m n q) := by
  intro f
  let S : Finset (Fin q) := univ.image f.val.1
  let L : OntoPalette m S :=
    ⟨fun i => ⟨f.val.1 i, mem_image_of_mem _ (mem_univ _)⟩, by
      rintro ⟨c, hc⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp hc
      exact ⟨i, Subtype.ext hi⟩⟩
  let R : Fin n → ↥(Sᶜ) := fun j => ⟨f.val.2 j, by
    apply Finset.mem_compl.mpr
    intro hj
    obtain ⟨i, _, hi⟩ := mem_image.mp hj
    exact f.property i j hi⟩
  exact ⟨⟨S, L, R⟩, Subtype.ext rfl⟩

private theorem onto_card (m q : ℕ) (S : Finset (Fin q)) :
    Fintype.card (OntoPalette m S) = surjectionCount m S.card := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivOfCardEq (by simp)
  let e' := Equiv.arrowCongr (Equiv.refl (Fin m)) e
  have h (f : Fin m → S) : Function.Surjective f ↔ Function.Surjective (e' f) :=
    (Function.Surjective.of_comp_iff' e.bijective f).symm
  exact Fintype.card_congr (e'.subtypeEquiv h)

theorem OMA.solution : type_of% @OMA.S_mo_490433.main := by
  classical
  intro m n q
  let e := Equiv.ofBijective (@join m n q) ⟨join_injective m n q, join_surjective m n q⟩
  calc
    Fintype.card (Coloring m n q) = Fintype.card (PaletteData m n q) :=
      Fintype.card_congr e.symm
    _ = ∑ S : Finset (Fin q), Fintype.card (OntoPalette m S × (Fin n → ↥(Sᶜ))) :=
      Fintype.card_sigma
    _ = ∑ S : Finset (Fin q), surjectionCount m S.card * (q - S.card)^n := by
      apply Finset.sum_congr rfl
      intro S _
      simp [Fintype.card_prod, onto_card]
    _ = _ := by
      have hu : (univ : Finset (Finset (Fin q))) = (univ : Finset (Fin q)).powerset := by
        ext S
        simp
      rw [hu]
      simpa [nsmul_eq_mul, Nat.mul_assoc] using
        (Finset.sum_powerset_apply_card (fun k => surjectionCount m k * (q - k)^n)
          (x := (univ : Finset (Fin q))))
