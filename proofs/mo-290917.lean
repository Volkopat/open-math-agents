import OMAStatements.S_mo_290917

open OMA.S_mo_290917
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290917.main := by
  intro A B C _ _ _ f g h η
  constructor
  · intro hLE k
    haveI : h.IsLeftKanExtension η := hLE
    exact (Functor.homEquivOfIsLeftKanExtension (L := g) (F := f) h η k).bijective
  · intro hbij
    refine ⟨⟨?hU⟩⟩
    have hex : ∀ Y : Functor.LeftExtension g f,
        ∃ β : h ⟶ Y.right, η ≫ Functor.whiskerLeft g β = Y.hom := by
      intro Y
      simpa using (hbij Y.right).surjective (by simpa using Y.hom)
    let βfun : ∀ Y : Functor.LeftExtension g f, h ⟶ Y.right :=
      fun Y => Classical.choose (hex Y)
    have βspec : ∀ Y : Functor.LeftExtension g f,
        η ≫ Functor.whiskerLeft g (βfun Y) = Y.hom :=
      fun Y => Classical.choose_spec (hex Y)
    let toMorph : ∀ Y : Functor.LeftExtension g f,
        Functor.LeftExtension.mk h η ⟶ Y := fun Y =>
      StructuredArrow.homMk (βfun Y) (by
        simp only [Functor.LeftExtension.mk, StructuredArrow.mk_hom_eq_self,
          Functor.whiskeringLeft_obj_map, Functor.whiskeringLeft_obj_obj]
        exact βspec Y)
    have toMorph_right : ∀ Y : Functor.LeftExtension g f,
        (toMorph Y).right = βfun Y :=
      fun Y => StructuredArrow.homMk_right _ _
    refine Limits.IsInitial.ofUniqueHom toMorph ?uniq
    intro Y m
    apply StructuredArrow.hom_ext
    rw [toMorph_right]
    apply (hbij Y.right).injective
    calc
      η ≫ Functor.whiskerLeft g m.right = Y.hom := by
        simpa only [Functor.LeftExtension.mk, StructuredArrow.mk_hom_eq_self,
          Functor.whiskeringLeft_obj_map, Functor.whiskeringLeft_obj_obj] using m.w
      _ = η ≫ Functor.whiskerLeft g (βfun Y) := (βspec Y).symm
