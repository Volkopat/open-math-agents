import OMAStatements.S_mo_435600
import Mathlib

open OMA.S_mo_435600

namespace OMA.S_mo_435600

lemma strictCatFunctor_ext {C : SmallCat} {F G : StrictCatFunctor C}
    (hf : F.fiber = G.fiber)
    (hr : HEq (@StrictCatFunctor.reidx C F) (@StrictCatFunctor.reidx C G)) :
    F = G := by
  cases F with
  | mk fiber₁ reidx₁ reidx_id₁ reidx_comp₁ =>
    cases G with
    | mk fiber₂ reidx₂ reidx_id₂ reidx_comp₂ =>
      dsimp at hf hr
      cases hf
      have hr' : (@reidx₁) = (@reidx₂) := eq_of_heq hr
      cases hr'
      rfl

def terminalFunctor (D : SmallCat) : Functor D unitCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def terminalPseudoNat {C : SmallCat} (P : IndexedCat C) :
    PseudoNat P (promote (termStrict C)) where
  comp := fun x => terminalFunctor (P.fiber x)
  nat := fun _ =>
    { hom :=
        { app := fun _ => PUnit.unit
          naturality := fun _ => rfl }
      inv :=
        { app := fun _ => PUnit.unit
          naturality := fun _ => rfl }
      hom_inv := fun _ => rfl
      inv_hom := fun _ => rfl }

lemma functor_to_unitCat_eq {D : SmallCat} (F G : Functor D unitCat) : F = G := by
  cases F with
  | mk obj₁ map₁ map_id₁ map_comp₁ =>
    cases G with
    | mk obj₂ map₂ map_id₂ map_comp₂ =>
      have hobj : obj₁ = obj₂ := by
        funext X
        cases obj₁ X
        cases obj₂ X
        rfl
      cases hobj
      have hmap : (@map₁) = (@map₂) := by
        funext X Y f
        cases map₁ f
        cases map₂ f
        rfl
      cases hmap
      rfl

lemma natTrans_to_unitCat_eq {D : SmallCat} {F G : Functor D unitCat}
    (η θ : NatTrans F G) : η = θ := by
  cases η with
  | mk app₁ naturality₁ =>
    cases θ with
    | mk app₂ naturality₂ =>
      have happ : app₁ = app₂ := by
        funext X
        cases app₁ X
        cases app₂ X
        rfl
      cases happ
      rfl

lemma natIso_to_unitCat_eq {D : SmallCat} {F G : Functor D unitCat}
    (η θ : NatIso F G) : η = θ := by
  cases η with
  | mk hom₁ inv₁ hom_inv₁ inv_hom₁ =>
    cases θ with
    | mk hom₂ inv₂ hom_inv₂ inv_hom₂ =>
      have hhom : hom₁ = hom₂ := natTrans_to_unitCat_eq _ _
      cases hhom
      have hinv : inv₁ = inv₂ := natTrans_to_unitCat_eq _ _
      cases hinv
      rfl

lemma pseudoNat_to_terminal_eq {C : SmallCat} {P : IndexedCat C}
    (η θ : PseudoNat P (promote (termStrict C))) : η = θ := by
  cases η with
  | mk comp₁ nat₁ =>
    cases θ with
    | mk comp₂ nat₂ =>
      have hcomp : comp₁ = comp₂ := by
        funext x
        exact functor_to_unitCat_eq _ _
      cases hcomp
      have hnat : (@nat₁) = (@nat₂) := by
        funext x y f
        exact natIso_to_unitCat_eq _ _
      cases hnat
      rfl

lemma modification_to_terminal_eq {C : SmallCat} {P : IndexedCat C}
    {η θ : PseudoNat P (promote (termStrict C))}
    (m n : Modification η θ) : m = n := by
  cases m with
  | mk app₁ compat₁ =>
    cases n with
    | mk app₂ compat₂ =>
      have happ : app₁ = app₂ := by
        funext x
        exact natTrans_to_unitCat_eq _ _
      cases happ
      rfl

def terminalModification {C : SmallCat} {P : IndexedCat C}
    (η θ : PseudoNat P (promote (termStrict C))) : Modification η θ where
  app := fun _ =>
    { app := fun _ => PUnit.unit
      naturality := fun _ => rfl }
  compat := fun _ _ => rfl

def boolCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun f g => f || g
  id_comp := fun f => by
    cases f <;> rfl
  comp_id := fun f => by
    cases f <;> rfl
  assoc := fun f g h => by
    cases f <;> cases g <;> cases h <;> rfl

def boolWitness : StrictCatFunctor unitCat where
  fiber := fun _ => boolCat
  reidx := fun _ => idFunctor boolCat
  reidx_id := fun _ => rfl
  reidx_comp := fun _ _ => rfl

def boolModification (b : Bool) :
    Modification (promoteNat (idStrictNat boolWitness))
      (promoteNat (idStrictNat boolWitness)) where
  app := fun _ =>
    { app := fun _ => b
      naturality := fun f => by
        change (f || b) = (b || f)
        cases f <;> cases b <;> rfl }
  compat := fun _ _ => by
    change (false || b) = (b || false)
    cases b <;> rfl

end OMA.S_mo_435600

theorem OMA.solution : type_of% @OMA.S_mo_435600.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C F₁ F₂ h
    apply strictCatFunctor_ext
    · exact congrArg (fun R : IndexedCat C => R.fiber) h
    · have hh :
          HEq (@IndexedCat.reidx C (promote F₁))
            (@IndexedCat.reidx C (promote F₂)) := by
        rw [h]
      exact hh
  · intro C F G η₁ η₂ h
    have hc : η₁.comp = η₂.comp :=
      congrArg (fun R : PseudoNat (promote F) (promote G) => R.comp) h
    cases η₁ with
    | mk comp₁ naturality₁ =>
      cases η₂ with
      | mk comp₂ naturality₂ =>
        dsimp at hc
        cases hc
        rfl
  · intro C P
    constructor
    · refine ⟨terminalPseudoNat P, True.intro, ?_⟩
      intro η _
      exact pseudoNat_to_terminal_eq _ _
    · intro η θ
      refine ⟨terminalModification η θ, True.intro, ?_⟩
      intro m _
      exact modification_to_terminal_eq _ _
  · refine ⟨unitCat, boolWitness, boolModification false, boolModification true, ?_⟩
    intro h
    have hb : false = true :=
      congrArg
        (fun m : Modification (promoteNat (idStrictNat boolWitness))
            (promoteNat (idStrictNat boolWitness)) =>
          (m.app PUnit.unit).app PUnit.unit)
        h
    cases hb
