import OMAStatements.S_mo_438215

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace OMA.S_mo_438215.Aux

structure N where
  val : Nat

instance : Preorder N where
  le a b := b.val ≤ a.val
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ h1 h2 := Nat.le_trans h2 h1

abbrev tens (X Y : N) : N := ⟨X.val + Y.val⟩

lemma le_iff (a b : N) : a ≤ b ↔ b.val ≤ a.val := Iff.rfl



instance : MonoidalCategory N where
  tensorObj := tens
  whiskerLeft X _ _ f := homOfLE (Nat.add_le_add_left (leOfHom f) _)
  whiskerRight f X := homOfLE (Nat.add_le_add_right (leOfHom f) _)
  tensorUnit := ⟨0⟩
  associator X Y Z := eqToIso (by exact congrArg N.mk (Nat.add_assoc _ _ _))
  leftUnitor X := eqToIso (congrArg N.mk (Nat.zero_add _))
  rightUnitor X := eqToIso (congrArg N.mk (Nat.add_zero _))

instance : SemiCartesianMonoidalCategory N where
  isTerminalTensorUnit := IsTerminal.ofUniqueHom (fun X => homOfLE ((le_iff _ _).mpr (by change 0 ≤ X.val; exact Nat.zero_le _)))
    (fun _ _ => Subsingleton.elim _ _)
  fst X Y := homOfLE ((le_iff _ _).mpr (by
    change X.val ≤ X.val + Y.val
    exact Nat.le_add_right X.val Y.val))
  snd X Y := homOfLE ((le_iff _ _).mpr (by
    change Y.val ≤ X.val + Y.val
    exact Nat.le_add_left Y.val X.val))
  fst_def := by intros; apply Subsingleton.elim
  snd_def := by intros; apply Subsingleton.elim

instance : BraidedCategory N where
  braiding X Y := eqToIso (by change tens X Y = tens Y X; exact congrArg N.mk (Nat.add_comm _ _))
  braiding_naturality_right := by intros; apply Subsingleton.elim
  braiding_naturality_left := by intros; apply Subsingleton.elim
  hexagon_forward := by intros; apply Subsingleton.elim
  hexagon_reverse := by intros; apply Subsingleton.elim

instance : SymmetricCategory N where
  symmetry := by intros; apply Subsingleton.elim


def hom' (X : N) : N ⥤ N :=
  (show Monotone (fun Y : N => (⟨Y.val - X.val⟩ : N)) from
    fun _ _ h => Nat.sub_le_sub_right h _).functor

instance : MonoidalClosed N where
  closed X :=
    { rightAdj := hom' X
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Z Y =>
            { toFun := fun f => homOfLE ((le_iff _ _).mpr (by
                have h0 : (tensorLeft X).obj Z ≤ Y := leOfHom f
                have h : Y.val ≤ X.val + Z.val := h0
                change Y.val - X.val ≤ Z.val
                exact Nat.sub_le_iff_le_add'.mpr h))
              invFun := fun g => homOfLE ((le_iff _ _).mpr (by
                have h : Y.val - X.val ≤ Z.val := leOfHom g
                change Y.val ≤ X.val + Z.val
                exact Nat.sub_le_iff_le_add'.mp h))
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
          homEquiv_naturality_right := by intros; apply Subsingleton.elim } }

end OMA.S_mo_438215.Aux

open OMA.S_mo_438215.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_438215.main := by
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨1⟩, ⟨1⟩, ?_⟩
  rintro ⟨hl⟩
  have key : (⟨1⟩ : N) ⟶ (⟨1⟩ ⊗ ⟨1⟩ : N) :=
    hl.lift (BinaryFan.mk (𝟙 _) (𝟙 _))
  have h := leOfHom key
  change 1 + 1 ≤ 1 at h
  omega
