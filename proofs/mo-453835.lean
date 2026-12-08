import OMAStatements.S_mo_453835
import Mathlib

namespace OMA.S_mo_453835

universe u

def terminalPresentation {C : LocSmallCat.{u}} (h : HasFinProds C) :
    SmallPresentation (termPsh C) where
  Idx := PUnit
  gen := fun _ => h.one
  rel := fun _ _ => True
  rel_nat := by
    intro X Y f a b hab
    trivial
  toObj := fun _ => PUnit.unit
  invObj := fun {X} _ => Quot.mk _ ⟨PUnit.unit, h.toOne X⟩
  left_inv := by
    intro X q
    refine Quot.inductionOn q ?_
    rintro ⟨j, f⟩
    cases j
    apply Quot.sound
    trivial
  right_inv := by
    intro X x
    cases x
    rfl
  toObj_nat _ _ := rfl

def binFst {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj}
    (a : Σ jk : P.Idx × Q.Idx,
      C.Hom X (h.prod (P.gen jk.1) (Q.gen jk.2))) :
    Σ j : P.Idx, C.Hom X (P.gen j) :=
  ⟨a.1.1, C.comp a.2 (h.fst _ _)⟩

def binSnd {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj}
    (a : Σ jk : P.Idx × Q.Idx,
      C.Hom X (h.prod (P.gen jk.1) (Q.gen jk.2))) :
    Σ k : Q.Idx, C.Hom X (Q.gen k) :=
  ⟨a.1.2, C.comp a.2 (h.snd _ _)⟩

def binVal {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj}
    (a : Σ jk : P.Idx × Q.Idx,
      C.Hom X (h.prod (P.gen jk.1) (Q.gen jk.2))) :
    F.obj X × G.obj X :=
  (P.toObj (Quot.mk _ (binFst h P Q a)),
    Q.toObj (Quot.mk _ (binSnd h P Q a)))

def binRel {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj}
    (a b : Σ jk : P.Idx × Q.Idx,
      C.Hom X (h.prod (P.gen jk.1) (Q.gen jk.2))) : Prop :=
  binVal h P Q a = binVal h P Q b

def binPairRep {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj}
    (a : Σ j : P.Idx, C.Hom X (P.gen j))
    (b : Σ k : Q.Idx, C.Hom X (Q.gen k)) :
    Σ jk : P.Idx × Q.Idx,
      C.Hom X (h.prod (P.gen jk.1) (Q.gen jk.2)) :=
  ⟨(a.1, b.1), h.pair a.2 b.2⟩

lemma binVal_pairRep {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj}
    (a : Σ j : P.Idx, C.Hom X (P.gen j))
    (b : Σ k : Q.Idx, C.Hom X (Q.gen k)) :
    binVal h P Q (binPairRep h P Q a b) =
      (P.toObj (Quot.mk _ a), Q.toObj (Quot.mk _ b)) := by
  apply Prod.ext
  · dsimp [binVal, binFst, binPairRep]
    rw [h.pair_fst]
  · dsimp [binVal, binSnd, binPairRep]
    rw [h.pair_snd]

lemma binVal_nat {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X Y : C.Obj} (f : C.Hom X Y)
    (a : Σ jk : P.Idx × Q.Idx,
      C.Hom Y (h.prod (P.gen jk.1) (Q.gen jk.2))) :
    (binProdPsh F G).map f (binVal h P Q a) =
      binVal h P Q ⟨a.1, C.comp f a.2⟩ := by
  apply Prod.ext
  · dsimp [binProdPsh, binVal, binFst]
    rw [P.toObj_nat, C.assoc]
  · dsimp [binProdPsh, binVal, binSnd]
    rw [Q.toObj_nat, C.assoc]

def binToObj {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj} (q : Quot (@binRel C h F G P Q X)) :
    (binProdPsh F G).obj X :=
  Quot.lift (binVal h P Q) (fun _ _ hab => hab) q

def binPairQuot {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj}
    (p : Quot (P.rel (X := X))) (q : Quot (Q.rel (X := X))) :
    Quot (@binRel C h F G P Q X) :=
  Quot.liftOn p
    (fun a =>
      Quot.liftOn q
        (fun b => Quot.mk _ (binPairRep h P Q a b))
        (by
          intro b b' hb
          apply Quot.sound
          change binVal h P Q (binPairRep h P Q a b) =
            binVal h P Q (binPairRep h P Q a b')
          rw [binVal_pairRep, binVal_pairRep, Quot.sound hb]))
    (by
      intro a a' ha
      refine Quot.inductionOn q ?_
      intro b
      apply Quot.sound
      change binVal h P Q (binPairRep h P Q a b) =
        binVal h P Q (binPairRep h P Q a' b)
      rw [binVal_pairRep, binVal_pairRep, Quot.sound ha])

lemma binToObj_pairQuot {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G)
    {X : C.Obj}
    (p : Quot (P.rel (X := X))) (q : Quot (Q.rel (X := X))) :
    binToObj h P Q (binPairQuot h P Q p q) =
      (P.toObj p, Q.toObj q) := by
  refine Quot.inductionOn p ?_
  intro a
  refine Quot.inductionOn q ?_
  intro b
  exact binVal_pairRep h P Q a b

def binProdPresentation {C : LocSmallCat.{u}} (h : HasFinProds C)
    {F G : Presheaf C} (P : SmallPresentation F) (Q : SmallPresentation G) :
    SmallPresentation (binProdPsh F G) where
  Idx := P.Idx × Q.Idx
  gen jk := h.prod (P.gen jk.1) (Q.gen jk.2)
  rel := binRel h P Q
  toObj := binToObj h P Q
  invObj x := binPairQuot h P Q (P.invObj x.1) (Q.invObj x.2)
  rel_nat := by
    intro X Y f a b hab
    change binVal h P Q a = binVal h P Q b at hab
    change binVal h P Q ⟨a.1, C.comp f a.2⟩ =
      binVal h P Q ⟨b.1, C.comp f b.2⟩
    rw [← binVal_nat h P Q f a, ← binVal_nat h P Q f b, hab]
  left_inv := by
    intro X q
    refine Quot.inductionOn q ?_
    intro a
    change binPairQuot h P Q
        (P.invObj (P.toObj (Quot.mk _ (binFst h P Q a))))
        (Q.invObj (Q.toObj (Quot.mk _ (binSnd h P Q a)))) =
      Quot.mk _ a
    rw [P.left_inv, Q.left_inv]
    change Quot.mk _
        (binPairRep h P Q (binFst h P Q a) (binSnd h P Q a)) =
      Quot.mk _ a
    apply Quot.sound
    change binVal h P Q
        (binPairRep h P Q (binFst h P Q a) (binSnd h P Q a)) =
      binVal h P Q a
    rw [binVal_pairRep]
    rfl
  right_inv := by
    intro X x
    change binToObj h P Q
      (binPairQuot h P Q (P.invObj x.1) (Q.invObj x.2)) = x
    rw [binToObj_pairQuot]
    exact Prod.ext (P.right_inv x.1) (Q.right_inv x.2)
  toObj_nat := by
    intro X Y f a
    exact binVal_nat h P Q f a

def piComponent {C : LocSmallCat.{u}} {I : Type 0} (h : HasIdxProds C I)
    {F : I → Presheaf C} (P : ∀ i, SmallPresentation (F i))
    {X : C.Obj}
    (a : Σ k : ∀ i, (P i).Idx,
      C.Hom X (h.pi (fun i => (P i).gen (k i)))) (i : I) :
    Σ j : (P i).Idx, C.Hom X ((P i).gen j) :=
  ⟨a.1 i, C.comp a.2 (h.proj _ i)⟩

def piVal {C : LocSmallCat.{u}} {I : Type 0} (h : HasIdxProds C I)
    {F : I → Presheaf C} (P : ∀ i, SmallPresentation (F i))
    {X : C.Obj}
    (a : Σ k : ∀ i, (P i).Idx,
      C.Hom X (h.pi (fun i => (P i).gen (k i)))) :
    ∀ i, (F i).obj X :=
  fun i => (P i).toObj (Quot.mk _ (piComponent h P a i))

def piRel {C : LocSmallCat.{u}} {I : Type 0} (h : HasIdxProds C I)
    {F : I → Presheaf C} (P : ∀ i, SmallPresentation (F i))
    {X : C.Obj}
    (a b : Σ k : ∀ i, (P i).Idx,
      C.Hom X (h.pi (fun i => (P i).gen (k i)))) : Prop :=
  piVal h P a = piVal h P b

lemma piVal_nat {C : LocSmallCat.{u}} {I : Type 0} (h : HasIdxProds C I)
    {F : I → Presheaf C} (P : ∀ i, SmallPresentation (F i))
    {X Y : C.Obj} (f : C.Hom X Y)
    (a : Σ k : ∀ i, (P i).Idx,
      C.Hom Y (h.pi (fun i => (P i).gen (k i)))) :
    (piPsh F).map f (piVal h P a) =
      piVal h P ⟨a.1, C.comp f a.2⟩ := by
  funext i
  dsimp [piPsh, piVal, piComponent]
  rw [(P i).toObj_nat, C.assoc]

def piToObj {C : LocSmallCat.{u}} {I : Type 0} (h : HasIdxProds C I)
    {F : I → Presheaf C} (P : ∀ i, SmallPresentation (F i))
    {X : C.Obj} (q : Quot (@piRel C I h F P X)) :
    (piPsh F).obj X :=
  Quot.lift (piVal h P) (fun _ _ hab => hab) q

noncomputable def piRep {C : LocSmallCat.{u}} {I : Type 0}
    (_h : HasIdxProds C I) {F : I → Presheaf C}
    (P : ∀ i, SmallPresentation (F i)) {X : C.Obj}
    (x : ∀ i, (F i).obj X) (i : I) :
    Σ j : (P i).Idx, C.Hom X ((P i).gen j) :=
  Classical.choose (Quot.exists_rep ((P i).invObj (x i)))

lemma piRep_spec {C : LocSmallCat.{u}} {I : Type 0}
    (h : HasIdxProds C I) {F : I → Presheaf C}
    (P : ∀ i, SmallPresentation (F i)) {X : C.Obj}
    (x : ∀ i, (F i).obj X) (i : I) :
    (Quot.mk ((P i).rel (X := X)) (piRep h P x i) :
      Quot ((P i).rel (X := X))) = (P i).invObj (x i) :=
  Classical.choose_spec (Quot.exists_rep ((P i).invObj (x i)))

noncomputable def piInvRep {C : LocSmallCat.{u}} {I : Type 0}
    (h : HasIdxProds C I) {F : I → Presheaf C}
    (P : ∀ i, SmallPresentation (F i)) {X : C.Obj}
    (x : ∀ i, (F i).obj X) :
    Σ k : ∀ i, (P i).Idx,
      C.Hom X (h.pi (fun i => (P i).gen (k i))) :=
  ⟨fun i => (piRep h P x i).1,
    h.tuple (fun i => (piRep h P x i).2)⟩

lemma piVal_invRep {C : LocSmallCat.{u}} {I : Type 0}
    (h : HasIdxProds C I) {F : I → Presheaf C}
    (P : ∀ i, SmallPresentation (F i)) {X : C.Obj}
    (x : ∀ i, (F i).obj X) :
    piVal h P (piInvRep h P x) = x := by
  funext i
  dsimp [piVal, piComponent, piInvRep]
  rw [h.tuple_proj]
  change (P i).toObj (Quot.mk _ (piRep h P x i)) = x i
  rw [piRep_spec]
  exact (P i).right_inv (x i)

noncomputable def piPresentation {C : LocSmallCat.{u}} {I : Type 0}
    (h : HasIdxProds C I) {F : I → Presheaf C}
    (P : ∀ i, SmallPresentation (F i)) :
    SmallPresentation (piPsh F) where
  Idx := ∀ i, (P i).Idx
  gen k := h.pi (fun i => (P i).gen (k i))
  rel := piRel h P
  toObj := piToObj h P
  invObj x := Quot.mk _ (piInvRep h P x)
  rel_nat := by
    intro X Y f a b hab
    change piVal h P a = piVal h P b at hab
    change piVal h P ⟨a.1, C.comp f a.2⟩ =
      piVal h P ⟨b.1, C.comp f b.2⟩
    rw [← piVal_nat h P f a, ← piVal_nat h P f b, hab]
  left_inv := by
    intro X q
    refine Quot.inductionOn q ?_
    intro a
    apply Quot.sound
    exact piVal_invRep h P (piVal h P a)
  right_inv := by
    intro X x
    exact piVal_invRep h P x
  toObj_nat := by
    intro X Y f a
    exact piVal_nat h P f a

end OMA.S_mo_453835

open OMA.S_mo_453835

theorem OMA.solution : type_of% @OMA.S_mo_453835.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C h
    refine ⟨⟨terminalPresentation h⟩, ?_⟩
    intro F G hF hG
    rcases hF with ⟨P⟩
    rcases hG with ⟨Q⟩
    exact ⟨binProdPresentation h P Q⟩
  · constructor
    · intro I J A
      rintro ⟨f, g⟩ ⟨f', g'⟩ heq
      have hf : f = f' := by
        funext i
        exact congrArg Sigma.fst (congrFun heq i)
      subst f'
      have hg : g = g' := by
        funext i
        exact eq_of_heq (Sigma.mk.inj_iff.mp (congrFun heq i)).2
      subst g'
      rfl
    · constructor
      · intro _ I J hJ
        exact ⟨fun i => Classical.choice (hJ i)⟩
      · intro _ I J A y
        refine ⟨⟨fun i => (y i).1, fun i => (y i).2⟩, ?_⟩
        funext i
        exact Sigma.eta (y i)
  · intro C I h F hF
    let P : ∀ i, SmallPresentation (F i) :=
      fun i => Classical.choice (hF i)
    exact ⟨piPresentation h P⟩
