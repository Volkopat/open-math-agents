import OMAStatements.S_mo_498332

open OMA.S_mo_498332
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ hC hD L R hadj _ _
  obtain ⟨adj⟩ := hadj
  have hcounit : ∀ Y : D, L.obj (R.obj Y) = Y := by
    intro Y
    have : IsIso (adj.counit.app Y) := inferInstance
    exact hD ⟨asIso (adj.counit.app Y)⟩
  refine ⟨⟨hcounit, ?_, ?_, ?_⟩, ?_⟩
  · intro a b h
    have := congrArg L.obj h
    rwa [hcounit, hcounit] at this
  · intro X
    exact hcounit (L.obj X)
  · intro Y
    exact congrArg R.obj (hcounit Y)
  · intro _ _ X
    have : IsIso (adj.unit.app X) := inferInstance
    exact (hC ⟨asIso (adj.unit.app X)⟩).symm
