import OMAStatements.S_mo_179798
import Mathlib

open OMA.S_mo_179798

def mo179798Cat : SmallCat where
  Obj := Bool
  Hom X Y := PLift (X ≤ Y)
  id X := ⟨le_refl X⟩
  comp f g := ⟨le_trans f.down g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _

def mo179798HomEq {X Y : Bool} (f g : mo179798Cat.Hom X Y) : f = g := by
  cases f
  cases g
  rfl

def mo179798Endo : Endo mo179798Cat where
  obj _ := true
  map _ := ⟨le_refl true⟩
  map_id _ := mo179798HomEq _ _
  map_comp _ _ := mo179798HomEq _ _

def mo179798NatTrans {F G : Endo mo179798Cat}
    (a : (X : Bool) → mo179798Cat.Hom (F.obj X) (G.obj X)) :
    NatTrans mo179798Cat F G where
  app := a
  naturality _ := mo179798HomEq _ _

def mo179798ObComonad : ComonadOn mo179798Cat (Endo.id mo179798Cat) where
  counit := mo179798NatTrans fun X => ⟨le_refl X⟩
  comul := mo179798NatTrans fun X => ⟨le_refl X⟩
  left_counit _ := mo179798HomEq _ _
  right_counit _ := mo179798HomEq _ _
  coassoc _ := mo179798HomEq _ _

def mo179798Bicomodule :
    Bicomodule mo179798Cat (Endo.id mo179798Cat) mo179798ObComonad mo179798Endo where
  coactL := mo179798NatTrans fun _ => ⟨le_refl true⟩
  coactR := mo179798NatTrans fun _ => ⟨le_refl true⟩
  counitL _ := mo179798HomEq _ _
  counitR _ := mo179798HomEq _ _
  coassocL _ := mo179798HomEq _ _
  coassocR _ := mo179798HomEq _ _
  compat _ := mo179798HomEq _ _

def mo179798IdArr : NatTrans mo179798Cat (Endo.id mo179798Cat) mo179798Endo :=
  mo179798NatTrans fun _ => ⟨le_top⟩

def mo179798Cotensor : Equalizer mo179798Cat
    (NatTrans.whiskerRight mo179798Bicomodule.coactR mo179798Endo)
    (NatTrans.whiskerLeft mo179798Endo mo179798Bicomodule.coactL) where
  obj := Endo.comp mo179798Cat mo179798Endo mo179798Endo
  incl := mo179798NatTrans fun _ => ⟨le_refl true⟩
  cond _ := mo179798HomEq _ _
  lift _ h _ := h
  lift_fac := by
    intros
    exact mo179798HomEq _ _
  lift_uniq := by
    intros
    exact mo179798HomEq _ _

def mo179798CompArr :
    NatTrans mo179798Cat mo179798Cotensor.obj mo179798Endo :=
  mo179798NatTrans fun _ => ⟨le_refl true⟩

def mo179798Internal : InternalCategory mo179798Cat where
  ob := Endo.id mo179798Cat
  obComonad := mo179798ObComonad
  arr := mo179798Endo
  arrBicom := mo179798Bicomodule
  cotensor := mo179798Cotensor
  idArr := mo179798IdArr
  idArr_coactL _ := mo179798HomEq _ _
  idArr_coactR _ := mo179798HomEq _ _
  compArr := mo179798CompArr
  left_id := by
    intros
    exact mo179798HomEq _ _
  right_id := by
    intros
    exact mo179798HomEq _ _
  assoc := by
    intros
    exact mo179798HomEq _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179798.main) := by
  intro h
  rcases h mo179798Cat mo179798Internal with ⟨F⟩
  have hc := F.toComonad.counit.app false
  have hc' : (true : Bool) ≤ false := hc.down
  exact (by decide : ¬ ((true : Bool) ≤ false)) hc'
