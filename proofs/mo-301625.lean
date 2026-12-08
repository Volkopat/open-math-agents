import OMAStatements.S_mo_301625

open OMA.S_mo_301625
open CategoryTheory Opposite

def swapCopresheaves {C D : Type 0} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ (D ⥤ Type 0)) : D ⥤ (C ⥤ Type 0) where
  obj d :=
    { obj := fun c => (F.obj c).obj d
      map := fun u => (F.map u).app d
      map_id := fun c => congrArg (fun α => α.app d) (F.map_id c)
      map_comp := fun u v => congrArg (fun α => α.app d) (F.map_comp u v) }
  map v :=
    { app := fun c => (F.obj c).map v
      naturality := fun _ _ u => ((F.map u).naturality v).symm }
  map_id d := NatTrans.ext (funext fun c => (F.obj c).map_id d)
  map_comp v w := NatTrans.ext (funext fun c => (F.obj c).map_comp v w)

def copresheafSwapEquiv (C D : Type 0) [Category.{0} C] [Category.{0} D] :
    (C ⥤ (D ⥤ Type 0)) ≃ (D ⥤ (C ⥤ Type 0)) where
  toFun := swapCopresheaves
  invFun := swapCopresheaves
  left_inv := by
    intro F
    rfl
  right_inv := by
    intro F
    rfl

def repEvalInv (C : Type 0) [Category.{0} C] (c : C) (P : C ⥤ Type 0)
    (x : P.obj c) : (coYonedaEmb C).obj (op c) ⟶ P where
  app c' := TypeCat.ofHom (fun u => P.map u x)
  naturality := by
    intro a b u
    ext v
    change P.map (v ≫ u) x = P.map u (P.map v x)
    exact congrArg (fun k : P.obj c ⟶ P.obj b => k x) (P.map_comp v u)

def repEvalIsoAt (C : Type 0) [Category.{0} C] (c : C) (P : C ⥤ Type 0) :
    ((coYonedaEmb C).obj (op c) ⟶ P) ≅ P.obj c where
  hom := TypeCat.ofHom (fun α => α.app c (𝟙 c))
  inv := TypeCat.ofHom (fun x => repEvalInv C c P x)
  hom_inv_id := by
    ext α c' u
    change c ⟶ c' at u
    change P.map u (α.app c (𝟙 c)) = α.app c' u
    have h := congrArg (fun k => k (𝟙 c)) (α.naturality u)
    change α.app c' (𝟙 c ≫ u) = P.map u (α.app c (𝟙 c)) at h
    rw [Category.id_comp] at h
    exact h.symm
  inv_hom_id := by
    ext x
    change P.map (𝟙 c) x = x
    exact congrArg (fun k : P.obj c ⟶ P.obj c => k x) (P.map_id c)

def repEvalIso (C : Type 0) [Category.{0} C] (c : C) :
    (coYonedaEmb (C ⥤ Type 0)).obj (op ((coYonedaEmb C).obj (op c))) ≅
      (evalUnit C).obj c :=
  NatIso.ofComponents (fun P => repEvalIsoAt C c P) (by
    intro P Q α
    ext β
    rfl)

def yonedaAssocIso (C : Type 0) [Category.{0} C] :
    yonedaMul (C ⥤ Type 0) ⋙ precomp (coYonedaOp C) ≅ precomp (evalUnit C) :=
  NatIso.ofComponents
    (fun Φ =>
      NatIso.ofComponents
        (fun c => Φ.mapIso (repEvalIso C c))
        (by
          intro c c' u
          change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
          rw [← Φ.map_comp, ← Φ.map_comp]
          apply congrArg Φ.map
          ext P β
          change β.app c' (u ≫ 𝟙 c') = P.map u (β.app c (𝟙 c))
          have h := congrArg (fun k => k (𝟙 c)) (β.naturality u)
          change β.app c' (𝟙 c ≫ u) = P.map u (β.app c (𝟙 c)) at h
          rw [Category.id_comp] at h
          rw [Category.comp_id]
          exact h))
    (by
      intro Φ Ψ θ
      ext c x
      exact congrArg (fun k => k x) (θ.naturality (repEvalIso C c).hom).symm)

lemma bijectiveOfIsIso {X Y : Type 0} (g : X ⟶ Y) [IsIso g] :
    Function.Bijective g := by
  have leftInv (x : X) : (inv g) (g x) = x := by
    have h := congrArg (fun k : X ⟶ X => k x) (IsIso.hom_inv_id g)
    exact h
  have rightInv (y : Y) : g ((inv g) y) = y := by
    have h := congrArg (fun k : Y ⟶ Y => k y) (IsIso.inv_hom_id g)
    exact h
  constructor
  · intro x y h
    rw [← leftInv x, ← leftInv y, h]
  · intro y
    exact ⟨inv g y, rightInv y⟩

lemma isIsoOfBijective {X Y : Type 0} (g : X ⟶ Y)
    (hg : Function.Bijective g) : IsIso g := by
  let e : X ≃ Y := Equiv.ofBijective g hg
  refine ⟨⟨TypeCat.ofHom e.symm, ?_, ?_⟩⟩
  · ext x
    exact e.symm_apply_apply x
  · ext y
    exact e.apply_symm_apply y

lemma yonedaCellBijective {C D : Type 0} [Category.{0} C] [Category.{0} D]
    (f : C ⥤ D) [h : IsIso (yonedaCell f)] (x y : C) :
    Function.Bijective (fun (u : x ⟶ y) => f.map u) := by
  exact bijectiveOfIsIso (((yonedaCell f).app (op x)).app y)

universe uC vC uD vD

lemma isIsoNatTransOfApps {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D] {F G : C ⥤ D} (α : F ⟶ G)
    [h : ∀ X, IsIso (α.app X)] : IsIso α :=
  NatIso.isIso_of_isIso_app α

theorem OMA.solution : type_of% @OMA.S_mo_301625.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _
    exact ⟨copresheafSwapEquiv C D⟩
  · intro C _
    refine ⟨?_, ?_, ?_⟩ <;> rfl
  · intro C _
    refine ⟨?_, ⟨yonedaAssocIso C⟩⟩
    rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro C _ c c' u
      rfl
    · intro C D E _ _ _ f g
      ext c c' u
      rfl
    · intro C D _ _ f
      constructor
      · intro hf x y
        exact yonedaCellBijective f (h := hf) x y
      · intro hf
        exact isIsoNatTransOfApps (yonedaCell f)
          (h := fun c => isIsoNatTransOfApps ((yonedaCell f).app c)
            (h := fun c' => isIsoOfBijective _ (hf c.unop c')))
  · refine ⟨Discrete Bool, inferInstance, Discrete PUnit, inferInstance,
      (Functor.const (Discrete Bool)).obj (Discrete.mk PUnit.unit), ?_⟩
    refine ⟨?_⟩
    intro e
    have h : (Discrete.mk true : Discrete Bool) ⟶ Discrete.mk false :=
      (((e.app (op (Discrete.mk true))).app (Discrete.mk false)).inv)
        (𝟙 (Discrete.mk PUnit.unit : Discrete PUnit))
    have h' : true = false := h.down.down
    cases h'
