import OMAStatements.S_mo_403999

open OMA.S_mo_403999

namespace OMA.S_mo_403999

universe u v

def indIdentity {C : SemiCat.{u, v}} (X : IndObj C) : IndHom X X where
  app i := Quot.mk _ ⟨i, X.map (X.idx.le_refl i)⟩
  compat {i₁ i₂} h := by
    apply Quot.sound
    refine ⟨i₂, X.idx.le_refl i₂, h, ?_⟩
    rw [X.map_comp, X.map_comp, X.map_comp]

theorem indIdentity_comp_left {C : SemiCat.{u, v}} {X Y : IndObj C}
    (f : IndHom X Y) : indComp (indIdentity X) f = f := by
  cases f with
  | mk f_app f_compat =>
    simp only [indComp, indIdentity, IndHom.mk.injEq]
    funext i
    exact f_compat (X.idx.le_refl i)

theorem indIdentity_comp_right {C : SemiCat.{u, v}} {X Y : IndObj C}
    (f : IndHom X Y) : indComp f (indIdentity Y) = f := by
  cases f with
  | mk f_app _ =>
    simp only [indComp, indIdentity, IndHom.mk.injEq]
    funext i
    induction f_app i using Quot.ind with
    | _ p =>
      apply Quot.sound
      refine ⟨p.1, Y.idx.le_refl p.1, Y.idx.le_refl p.1, ?_⟩
      rw [C.assoc, Y.map_comp]

theorem indSemiCat_hasIdentities (C : SemiCat.{u, v}) :
    HasIdentities (indSemiCat C) := by
  refine ⟨fun X => indIdentity X, ?_, ?_⟩
  · intro X Y f
    exact indIdentity_comp_left f
  · intro X Y f
    exact indIdentity_comp_right f

noncomputable def strictUpper {C : SemiCat.{u, v}} (X : StrictIndObj C)
    (i : X.idx.Idx) : X.idx.Idx :=
  Classical.choose (X.idx.directed i i)

theorem strictUpper_gt {C : SemiCat.{u, v}} (X : StrictIndObj C)
    (i : X.idx.Idx) : X.idx.lt i (strictUpper X i) :=
  (Classical.choose_spec (X.idx.directed i i)).1

noncomputable def strictIndIdentity {C : SemiCat.{u, v}} (X : StrictIndObj C) :
    StrictIndHom X X where
  app i := Quot.mk _ ⟨strictUpper X i, X.map (strictUpper_gt X i)⟩
  compat {i₁ i₂} h := by
    obtain ⟨k, h₂k, h₁k⟩ :=
      X.idx.directed (strictUpper X i₂) (strictUpper X i₁)
    apply Quot.sound
    refine ⟨k, h₂k, h₁k, ?_⟩
    rw [C.assoc, X.map_comp, X.map_comp, X.map_comp]

theorem strictIndIdentity_comp_left {C : SemiCat.{u, v}} {X Y : StrictIndObj C}
    (f : StrictIndHom X Y) : strictIndComp (strictIndIdentity X) f = f := by
  cases f with
  | mk f_app f_compat =>
    simp only [strictIndComp, strictIndIdentity, StrictIndHom.mk.injEq]
    funext i
    exact f_compat (strictUpper_gt X i)

theorem strictIndIdentity_comp_right {C : SemiCat.{u, v}} {X Y : StrictIndObj C}
    (f : StrictIndHom X Y) : strictIndComp f (strictIndIdentity Y) = f := by
  cases f with
  | mk f_app _ =>
    simp only [strictIndComp, strictIndIdentity, StrictIndHom.mk.injEq]
    funext i
    induction f_app i using Quot.ind with
    | _ p =>
      obtain ⟨l, hkl, _⟩ :=
        Y.idx.directed (strictUpper Y p.1) (strictUpper Y p.1)
      apply Quot.sound
      refine ⟨l, hkl, Y.idx.lt_trans (strictUpper_gt Y p.1) hkl, ?_⟩
      rw [C.assoc, Y.map_comp]

theorem strictIndSemiCat_hasIdentities (C : SemiCat.{u, v}) :
    HasIdentities (strictIndSemiCat C) := by
  refine ⟨fun X => strictIndIdentity X, ?_, ?_⟩
  · intro X Y f
    exact strictIndIdentity_comp_left f
  · intro X Y f
    exact strictIndIdentity_comp_right f

theorem hasIdentities_op {C : SemiCat.{u, v}} (h : HasIdentities C) :
    HasIdentities C.op := by
  obtain ⟨e, hleft, hright⟩ := h
  exact ⟨e, fun f => hright f, fun f => hleft f⟩

end OMA.S_mo_403999

theorem OMA.solution : type_of% @OMA.S_mo_403999.main := by
  intro C
  exact ⟨indSemiCat_hasIdentities C,
    hasIdentities_op (indSemiCat_hasIdentities C.op),
    strictIndSemiCat_hasIdentities C,
    hasIdentities_op (strictIndSemiCat_hasIdentities C.op)⟩
