import OMAStatements.S_mo_4120

open OMA.S_mo_4120
open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_4120.main := by
  intro A B C _ _ _ S _ _ f hf
  let g : B →+* C := IsLocalization.lift (M := S) hf
  have hg : g.comp (algebraMap A B) = f := by
    dsimp [g]
    exact IsLocalization.lift_comp (M := S) hf
  have hring : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom g =
      CommRingCat.ofHom f := by
    ext x
    simpa using congrArg (fun k : A →+* C => k x) hg
  refine ⟨Scheme.Spec.map (CommRingCat.ofHom g).op, ?_⟩
  rw [← Scheme.Spec.map_comp, ← op_comp, hring]

end
