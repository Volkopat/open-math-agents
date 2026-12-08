import OMAStatements.S_mo_337098

open OMA.S_mo_337098
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C _ D _ W L _ _ hsat X Y ⟨e⟩
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W e.hom
  refine ⟨φ.Y', φ.f, φ.s, ?_, φ.hs⟩
  apply hsat
  have h1 : L.map φ.f = e.hom ≫ L.map φ.s := by
    have := MorphismProperty.LeftFraction.map_comp_map_s φ L (Localization.inverts L W)
    rw [← hφ] at this
    exact this.symm
  rw [h1]
  have : IsIso (L.map φ.s) := Localization.inverts L W _ φ.hs
  infer_instance
