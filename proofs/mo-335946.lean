import OMAStatements.S_mo_335946

open OMA.S_mo_335946
open AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_335946.main := by
  intro n k G H e A hA
  have hom_natural {S T : Schemeᵒᵖ} (f : S ⟶ T) (x : G.obj S) :
      e.hom.app T (G.map f x) = H.map f (e.hom.app S x) := by
    have h := congrArg (fun (k : G.obj S ⟶ H.obj T) => k x) (e.hom.naturality f)
    exact h
  have inv_natural {S T : Schemeᵒᵖ} (f : S ⟶ T) (z : H.obj S) :
      e.inv.app T (H.map f z) = G.map f (e.inv.app S z) := by
    have h := congrArg (fun (k : H.obj S ⟶ G.obj T) => k z) (e.inv.naturality f)
    exact h
  have hom_inv_apply (S : Schemeᵒᵖ) (x : G.obj S) :
      e.inv.app S (e.hom.app S x) = x := by
    have h := congrArg (fun (k : G ⟶ G) => k.app S) e.hom_inv_id
    have h' := congrArg (fun (k : G.obj S ⟶ G.obj S) => k x) h
    exact h'
  have inv_hom_apply (S : Schemeᵒᵖ) (z : H.obj S) :
      e.hom.app S (e.inv.app S z) = z := by
    have h := congrArg (fun (k : H ⟶ H) => k.app S) e.inv_hom_id
    have h' := congrArg (fun (k : H.obj S ⟶ H.obj S) => k z) h
    exact h'
  let B : {I : Finset (Fin (n + 1)) // I.card = n - k} → Chart H := fun i =>
    { mem := fun S z => (A i).mem S (e.inv.app (op S) z)
      restrict := by
        intro S T f z hz
        change (A i).mem T (e.inv.app (op T) (H.map f.op z))
        rw [inv_natural]
        exact (A i).restrict f hz }
  refine ⟨B, ?_, ?_, ?_⟩
  · intro S z
    obtain ⟨U, hcover, hmem⟩ := hA S (e.inv.app (op S) z)
    refine ⟨U, hcover, ?_⟩
    intro i T f
    change (A i).mem T (e.inv.app (op T) (H.map f.op z)) ↔ _
    rw [inv_natural]
    exact hmem i T f
  · intro i S z
    rfl
  · intro i
    let a : (A i).functor ≅ (B i).functor :=
      { hom :=
          { app := fun S => TypeCat.ofHom fun x =>
              ⟨e.hom.app S x.1, by
                change (A i).mem S.unop (e.inv.app S (e.hom.app S x.1))
                rw [hom_inv_apply]
                exact x.2⟩
            naturality := by
              intro S T f
              ext x
              apply Subtype.ext
              change e.hom.app T (G.map f x.1) = H.map f (e.hom.app S x.1)
              exact hom_natural f x.1 }
        inv :=
          { app := fun S => TypeCat.ofHom fun y =>
              ⟨e.inv.app S y.1, by
                change (A i).mem S.unop (e.inv.app S y.1)
                exact y.2⟩
            naturality := by
              intro S T f
              ext y
              apply Subtype.ext
              change e.inv.app T (H.map f y.1) = G.map f (e.inv.app S y.1)
              exact inv_natural f y.1 }
        hom_inv_id := by
          ext S x
          apply Subtype.ext
          change e.inv.app S (e.hom.app S x.1) = x.1
          exact hom_inv_apply S x.1
        inv_hom_id := by
          ext S y
          apply Subtype.ext
          change e.hom.app S (e.inv.app S y.1) = y.1
          exact inv_hom_apply S y.1 }
    refine ⟨a, ?_⟩
    intro S x
    rfl
