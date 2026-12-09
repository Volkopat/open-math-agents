import OMAStatements.S_mo_499466

open CategoryTheory Opposite OMA.S_mo_499466

namespace OMA.P_mo_499466

abbrev D1 := SimplexCategory.Truncated 1

/-! ### Monotone maps between `Fin 1` and `Fin 2` -/

lemma key {m n : ℕ} (hn : n ≤ 1) (g : Fin (m + 1) →o Fin (n + 1))
    (h : g 0 ≠ g (Fin.last m)) : g 0 = 0 ∧ g (Fin.last m) = Fin.last n := by
  have hle : g 0 ≤ g (Fin.last m) := g.monotone (Fin.zero_le _)
  have hlt : g 0 < g (Fin.last m) := lt_of_le_of_ne hle h
  rw [Fin.lt_def] at hlt
  have h2 := (g (Fin.last m)).isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · simp only [Fin.val_zero]
    omega
  · simp only [Fin.val_last]
    omega

/-- The monotone map underlying a morphism of `Δ≤1ᵒᵖ`. -/
def ordOf {x y : D1ᵒᵖ} (f : x ⟶ y) : Fin (y.unop.obj.len + 1) →o Fin (x.unop.obj.len + 1) :=
  f.unop.hom.toOrderHom

lemma ordOf_id (x : D1ᵒᵖ) : ordOf (𝟙 x) = OrderHom.id := rfl

lemma ordOf_comp {x y z : D1ᵒᵖ} (f : x ⟶ y) (g : y ⟶ z) :
    ordOf (f ≫ g) = (ordOf f).comp (ordOf g) := rfl

/-! ### The presheaf attached to a reflexive graph -/

/-- Simplices of dimension `n ≤ 1`: a list of `n+1` vertices together with an edge from the
first to the last one, which is the distinguished loop when `n = 0`. -/
def PObj (G : RGraph) (x : D1ᵒᵖ) : Type :=
  {p : (Fin (x.unop.obj.len + 1) → G.V) × G.E //
    G.src p.2 = p.1 0 ∧ G.tgt p.2 = p.1 (Fin.last _) ∧
      (x.unop.obj.len = 0 → p.2 = G.refl (p.1 0))}

def PMap (G : RGraph) {x y : D1ᵒᵖ} (f : x ⟶ y) (p : PObj G x) : PObj G y :=
  ⟨(p.1.1 ∘ ordOf f,
    if ordOf f 0 = ordOf f (Fin.last _) then G.refl (p.1.1 (ordOf f 0)) else p.1.2), by
    obtain ⟨⟨v, e⟩, h1, h2, h3⟩ := p
    have hx : x.unop.obj.len ≤ 1 := x.unop.property
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with hc
      · simp [G.src_refl]
      · obtain ⟨k1, _⟩ := key hx (ordOf f) hc
        simp [h1, k1]
    · split_ifs with hc
      · simp [G.tgt_refl, hc]
      · obtain ⟨_, k2⟩ := key hx (ordOf f) hc
        simp [h2, k2]
    · intro hy0
      have h0 : (0 : Fin (y.unop.obj.len + 1)) = Fin.last _ := Fin.ext (by simp [hy0])
      simp [← h0]⟩

lemma PMap_id (G : RGraph) (x : D1ᵒᵖ) (p : PObj G x) : PMap G (𝟙 x) p = p := by
  obtain ⟨⟨v, e⟩, h1, h2, h3⟩ := p
  apply Subtype.ext
  simp only [PMap, ordOf_id]
  ext1
  · rfl
  · by_cases h : (0 : Fin (x.unop.obj.len + 1)) = Fin.last _
    · have hx0 : x.unop.obj.len = 0 := by
        have := congrArg Fin.val h
        simp at this
        omega
      have he : e = G.refl (v 0) := h3 hx0
      simp [h, he]
    · simp [h]

lemma PMap_comp (G : RGraph) {x y z : D1ᵒᵖ} (f : x ⟶ y) (g : y ⟶ z) (p : PObj G x) :
    PMap G (f ≫ g) p = PMap G g (PMap G f p) := by
  obtain ⟨⟨v, e⟩, h1, h2, h3⟩ := p
  have hy : y.unop.obj.len ≤ 1 := y.unop.property
  apply Subtype.ext
  simp only [PMap, ordOf_comp]
  ext1
  · rfl
  · by_cases hg : ordOf g 0 = ordOf g (Fin.last _)
    · simp [hg]
    · obtain ⟨k1, k2⟩ := key hy (ordOf g) hg
      have hy1 : y.unop.obj.len ≠ 0 := by
        intro hy0
        apply hg
        rw [k1, k2]
        exact Fin.ext (by simp [hy0])
      simp [k1, k2, hy1]

def PsiF (G : RGraph) : D1ᵒᵖ ⥤ Type where
  obj := PObj G
  map f := TypeCat.ofHom (PMap G f)
  map_id x := by
    ext p
    exact PMap_id G x p
  map_comp f g := by
    ext p
    exact PMap_comp G f g p

def psiApp {G H : RGraph} (φ : RGraph.Hom G H) (x : D1ᵒᵖ) (p : PObj G x) : PObj H x :=
  ⟨(φ.fV ∘ p.1.1, φ.fE p.1.2), by
    obtain ⟨⟨v, e⟩, h1, h2, h3⟩ := p
    refine ⟨?_, ?_, ?_⟩
    · simp [φ.src_comm, h1]
    · simp [φ.tgt_comm, h2]
    · intro h0
      have he : e = G.refl (v 0) := h3 h0
      simp [he, φ.refl_comm]⟩

def Psi : RGraph ⥤ (D1ᵒᵖ ⥤ Type) where
  obj G := PsiF G
  map {G H} φ :=
    { app := fun x => TypeCat.ofHom (psiApp φ x)
      naturality := by
        intro x y f
        ext p
        show psiApp φ y (PMap G f p) = PMap H f (psiApp φ x p)
        obtain ⟨⟨v, e⟩, h1, h2, h3⟩ := p
        apply Subtype.ext
        ext1
        · rfl
        · show RGraph.Hom.fE φ
              (if ordOf f 0 = ordOf f (Fin.last _) then G.refl (v (ordOf f 0)) else e) =
            (if ordOf f 0 = ordOf f (Fin.last _) then
              H.refl (RGraph.Hom.fV φ (v (ordOf f 0))) else RGraph.Hom.fE φ e)
          split_ifs
          · exact RGraph.Hom.refl_comm φ _
          · rfl }
  map_id G := by
    ext x p
    rfl
  map_comp f g := by
    ext x p
    rfl

/-! ### The reflexive graph attached to a presheaf -/

def phiMap {X Y : D1ᵒᵖ ⥤ Type} (α : X ⟶ Y) : RGraph.Hom (toRGraph X) (toRGraph Y) :=
  ⟨fun a => α.app (op pt) a, fun e => α.app (op seg) e,
    fun e => (NatTrans.naturality_apply α s.op e).symm,
    fun e => (NatTrans.naturality_apply α t.op e).symm,
    fun v => NatTrans.naturality_apply α ε.op v⟩

def Phi : (D1ᵒᵖ ⥤ Type) ⥤ RGraph where
  obj := toRGraph
  map α := phiMap α
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Some morphisms of `Δ≤1` -/

def vtx (x : D1) (i : Fin (x.obj.len + 1)) : pt ⟶ x :=
  ObjectProperty.homMk (SimplexCategory.Hom.mk ⟨fun _ => i, fun _ _ _ => le_refl i⟩)

def edgFun (n : ℕ) : Fin 2 →o Fin (n + 1) :=
  ⟨fun j => if j = 0 then 0 else Fin.last n, by
    intro a b hab
    by_cases ha : a = 0
    · simp only [ha, if_true]
      split_ifs
      · exact le_refl _
      · exact Fin.zero_le _
    · have hb : b ≠ 0 := by
        intro hb
        subst hb
        exact ha (Fin.le_zero_iff.mp hab)
      simp [ha, hb]⟩

def edg (x : D1) : seg ⟶ x :=
  ObjectProperty.homMk (SimplexCategory.Hom.mk (edgFun x.obj.len))

lemma hom_ext_pt {x : D1} (f g : pt ⟶ x)
    (h : f.hom.toOrderHom 0 = g.hom.toOrderHom 0) : f = g :=
  ObjectProperty.hom_ext _ (SimplexCategory.Hom.ext_zero_left _ _ h)

lemma hom_ext_seg {x : D1} (f g : seg ⟶ x)
    (h0 : f.hom.toOrderHom 0 = g.hom.toOrderHom 0)
    (h1 : f.hom.toOrderHom 1 = g.hom.toOrderHom 1) : f = g :=
  ObjectProperty.hom_ext _ (SimplexCategory.Hom.ext_one_left _ _ h0 h1)

lemma s_eps : s ≫ ε = 𝟙 pt := hom_ext_pt _ _ (Subsingleton.elim (α := Fin 1) _ _)

lemma t_eps : t ≫ ε = 𝟙 pt := hom_ext_pt _ _ (Subsingleton.elim (α := Fin 1) _ _)

lemma s_edg (x : D1) : s ≫ edg x = vtx x 0 := hom_ext_pt _ _ rfl

lemma t_edg (x : D1) : t ≫ edg x = vtx x (Fin.last _) := hom_ext_pt _ _ rfl

lemma edg_len0 (x : D1) (h : x.obj.len = 0) : edg x = ε ≫ vtx x 0 := by
  refine hom_ext_seg (edg x) (ε ≫ vtx x 0) rfl ?_
  show (if (1 : Fin 2) = 0 then 0 else Fin.last x.obj.len) = (0 : Fin (x.obj.len + 1))
  rw [if_neg (by decide)]
  exact Fin.ext (by simp [h])

lemma vtx_comp {x y : D1ᵒᵖ} (f : x ⟶ y) (i : Fin (y.unop.obj.len + 1)) :
    vtx y.unop i ≫ f.unop = vtx x.unop (ordOf f i) := hom_ext_pt _ _ rfl

lemma edg_comp_of_eq {x y : D1ᵒᵖ} (f : x ⟶ y) (hc : ordOf f 0 = ordOf f (Fin.last _)) :
    edg y.unop ≫ f.unop = ε ≫ vtx x.unop (ordOf f 0) := by
  refine hom_ext_seg (edg y.unop ≫ f.unop) (ε ≫ vtx x.unop (ordOf f 0)) rfl ?_
  show ordOf f (if (1 : Fin 2) = 0 then 0 else Fin.last _) = ordOf f 0
  rw [if_neg (by decide)]
  exact hc.symm

lemma edg_comp_of_ne {x y : D1ᵒᵖ} (f : x ⟶ y) (hc : ¬ ordOf f 0 = ordOf f (Fin.last _)) :
    edg y.unop ≫ f.unop = edg x.unop := by
  have hx : x.unop.obj.len ≤ 1 := x.unop.property
  obtain ⟨k1, k2⟩ := key hx (ordOf f) hc
  apply hom_ext_seg
  · show ordOf f (if (0 : Fin 2) = 0 then 0 else Fin.last _) =
      (if (0 : Fin 2) = 0 then 0 else Fin.last _)
    rw [if_pos rfl, if_pos rfl]
    exact k1
  · show ordOf f (if (1 : Fin 2) = 0 then 0 else Fin.last _) =
      (if (1 : Fin 2) = 0 then 0 else Fin.last _)
    rw [if_neg (by decide), if_neg (by decide)]
    exact k2

lemma vtx_pt : vtx pt 0 = 𝟙 pt := hom_ext_pt _ _ rfl

lemma edg_pt : edg pt = ε := hom_ext_seg _ _ rfl rfl

lemma vtx_seg0 : vtx seg 0 = s := hom_ext_pt _ _ rfl

lemma vtx_seg1 : vtx seg 1 = t := hom_ext_pt _ _ rfl

lemma edg_seg : edg seg = 𝟙 seg := hom_ext_seg _ _ rfl rfl

lemma obj_cases (x : D1ᵒᵖ) : x = op pt ∨ x = op seg := by
  obtain ⟨⟨⟨n⟩, hn⟩⟩ := x
  have hn' : n ≤ 1 := hn
  interval_cases n
  · left
    rfl
  · right
    rfl

/-! ### The unit -/

def etaFun (X : D1ᵒᵖ ⥤ Type) (x : D1ᵒᵖ) (a : X.obj x) : PObj (toRGraph X) x :=
  ⟨(fun i => X.map (vtx x.unop i).op a, X.map (edg x.unop).op a), by
    refine ⟨?_, ?_, ?_⟩
    · show X.map s.op (X.map (edg x.unop).op a) = X.map (vtx x.unop 0).op a
      rw [← Functor.map_comp_apply, ← op_comp, s_edg]
    · show X.map t.op (X.map (edg x.unop).op a) = X.map (vtx x.unop (Fin.last _)).op a
      rw [← Functor.map_comp_apply, ← op_comp, t_edg]
    · intro h0
      show X.map (edg x.unop).op a = X.map ε.op (X.map (vtx x.unop 0).op a)
      rw [← Functor.map_comp_apply, ← op_comp, edg_len0 _ h0]⟩

lemma eta_bij (X : D1ᵒᵖ ⥤ Type) (x : D1ᵒᵖ) : Function.Bijective (etaFun X x) := by
  rcases obj_cases x with rfl | rfl
  · constructor
    · intro a b hab
      have h : X.map (vtx pt 0).op a = X.map (vtx pt 0).op b := congrArg (fun p => p.1.1 0) hab
      rw [vtx_pt, op_id] at h
      have ha : X.map (𝟙 (op pt)) a = a := Functor.map_id_apply X (op pt) a
      have hb : X.map (𝟙 (op pt)) b = b := Functor.map_id_apply X (op pt) b
      rw [ha, hb] at h
      exact h
    · rintro ⟨⟨v, e⟩, h1, h2, h3⟩
      refine ⟨v 0, ?_⟩
      apply Subtype.ext
      ext1
      · funext i
        have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        show X.map (vtx pt 0).op (v 0) = v 0
        rw [vtx_pt, op_id]
        exact Functor.map_id_apply X (op pt) (v 0)
      · show X.map (edg pt).op (v 0) = e
        rw [edg_pt]
        exact (h3 rfl).symm
  · constructor
    · intro a b hab
      have h : X.map (edg seg).op a = X.map (edg seg).op b := congrArg (fun p => p.1.2) hab
      rw [edg_seg, op_id] at h
      have ha : X.map (𝟙 (op seg)) a = a := Functor.map_id_apply X (op seg) a
      have hb : X.map (𝟙 (op seg)) b = b := Functor.map_id_apply X (op seg) b
      rw [ha, hb] at h
      exact h
    · rintro ⟨⟨v, e⟩, h1, h2, h3⟩
      refine ⟨e, ?_⟩
      apply Subtype.ext
      ext1
      · funext i
        fin_cases i
        · show X.map (vtx seg 0).op e = v 0
          rw [vtx_seg0]
          exact h1
        · show X.map (vtx seg 1).op e = v 1
          rw [vtx_seg1]
          exact h2
      · show X.map (edg seg).op e = e
        rw [edg_seg, op_id]
        exact Functor.map_id_apply X (op seg) e

lemma eta_nat (X : D1ᵒᵖ ⥤ Type) {x y : D1ᵒᵖ} (f : x ⟶ y) (a : X.obj x) :
    etaFun X y (X.map f a) = PMap (toRGraph X) f (etaFun X x a) := by
  apply Subtype.ext
  ext1
  · funext i
    show X.map (vtx y.unop i).op (X.map f a) = X.map (vtx x.unop (ordOf f i)).op a
    rw [← Functor.map_comp_apply, ← vtx_comp f i, op_comp]
    rfl
  · show X.map (edg y.unop).op (X.map f a) =
      if ordOf f 0 = ordOf f (Fin.last _) then X.map ε.op (X.map (vtx x.unop (ordOf f 0)).op a)
      else X.map (edg x.unop).op a
    split_ifs with hc
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
        ← edg_comp_of_eq f hc, op_comp]
      rfl
    · rw [← Functor.map_comp_apply, ← edg_comp_of_ne f hc, op_comp]
      rfl

noncomputable def etaIso (X : D1ᵒᵖ ⥤ Type) (x : D1ᵒᵖ) : X.obj x ≅ PObj (toRGraph X) x :=
  (Equiv.ofBijective (etaFun X x) (eta_bij X x)).toIso

noncomputable def unitIso : 𝟭 (D1ᵒᵖ ⥤ Type) ≅ Phi ⋙ Psi :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun x => etaIso X x) (by
      intro x y f
      ext a
      exact eta_nat X f a))
    (by
      intro X Y α
      ext x a
      apply Subtype.ext
      ext1
      · funext i
        exact (NatTrans.naturality_apply α (vtx x.unop i).op a).symm
      · exact (NatTrans.naturality_apply α (edg x.unop).op a).symm)

/-! ### The counit -/

lemma rhom_ext {G H : RGraph} {f g : RGraph.Hom G H} (h1 : f.fV = g.fV) (h2 : f.fE = g.fE) :
    f = g := by
  obtain ⟨fV, fE, _, _, _⟩ := f
  obtain ⟨gV, gE, _, _, _⟩ := g
  simp only at h1 h2
  subst h1
  subst h2
  rfl

def counitHom (G : RGraph) : RGraph.Hom (toRGraph (PsiF G)) G :=
  ⟨fun p => p.1.1 0, fun p => p.1.2,
    fun p => p.2.1,
    fun p => p.2.2.1,
    fun p => by
      obtain ⟨⟨v, e⟩, h1, h2, h3⟩ := p
      show (PMap G ε.op ⟨(v, e), h1, h2, h3⟩).1.2 = G.refl (v 0)
      simp [PMap]
      rfl⟩

def counitInvV (G : RGraph) (v : G.V) : PObj G (op pt) :=
  ⟨(fun _ => v, G.refl v), G.src_refl v, G.tgt_refl v, fun _ => rfl⟩

def counitInvE (G : RGraph) (e : G.E) : PObj G (op seg) :=
  ⟨(fun i => if i = 0 then G.src e else G.tgt e, e), by simp, by
    show G.tgt e = if (Fin.last 1 : Fin 2) = 0 then G.src e else G.tgt e
    rw [if_neg (by decide)], fun h => absurd h (by decide)⟩

def counitInv (G : RGraph) : RGraph.Hom G (toRGraph (PsiF G)) :=
  ⟨counitInvV G, counitInvE G,
    fun e => by
      apply Subtype.ext
      show (PMap G s.op (counitInvE G e)).1 = (counitInvV G (G.src e)).1
      ext1
      · funext j
        have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst hj
        rfl
      · show (if ordOf s.op 0 = ordOf s.op (Fin.last _) then
            G.refl ((counitInvE G e).1.1 (ordOf s.op 0)) else e) = G.refl (G.src e)
        split_ifs with hc
        · rfl
        · exact absurd (congrArg (ordOf s.op) (Subsingleton.elim (α := Fin 1) _ _)) hc,
    fun e => by
      apply Subtype.ext
      show (PMap G t.op (counitInvE G e)).1 = (counitInvV G (G.tgt e)).1
      ext1
      · funext j
        have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst hj
        rfl
      · show (if ordOf t.op 0 = ordOf t.op (Fin.last _) then
            G.refl ((counitInvE G e).1.1 (ordOf t.op 0)) else e) = G.refl (G.tgt e)
        split_ifs with hc
        · rfl
        · exact absurd (congrArg (ordOf t.op) (Subsingleton.elim (α := Fin 1) _ _)) hc,
    fun v => by
      apply Subtype.ext
      show (counitInvE G (G.refl v)).1 = (PMap G ε.op (counitInvV G v)).1
      ext1
      · funext j
        fin_cases j
        · show G.src (G.refl v) = v
          exact G.src_refl v
        · show G.tgt (G.refl v) = v
          exact G.tgt_refl v
      · show G.refl v = (if ordOf ε.op 0 = ordOf ε.op (Fin.last 1) then
            G.refl v else G.refl v)
        split_ifs <;> rfl⟩

def counitIsoG (G : RGraph) : toRGraph (PsiF G) ≅ G where
  hom := counitHom G
  inv := counitInv G
  hom_inv_id := by
    apply rhom_ext
    · funext p
      obtain ⟨⟨v, e⟩, h1, h2, h3⟩ := p
      apply Subtype.ext
      ext1
      · funext j
        have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst hj
        rfl
      · exact (h3 rfl).symm
    · funext p
      obtain ⟨⟨v, e⟩, h1, h2, h3⟩ := p
      apply Subtype.ext
      ext1
      · funext j
        fin_cases j
        · exact h1
        · exact h2
      · rfl
  inv_hom_id := by
    apply rhom_ext
    · rfl
    · rfl

def counitIso : Psi ⋙ Phi ≅ 𝟭 RGraph :=
  NatIso.ofComponents (fun G => counitIsoG G) (by
    intro G H φ
    apply rhom_ext
    · rfl
    · rfl)

end OMA.P_mo_499466

open OMA.P_mo_499466

theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  refine ⟨s_eps, t_eps, ?_, ?_, Phi, ?_, fun X => rfl⟩
  · intro h
    have h1 := congrArg (fun f : seg ⟶ seg => f.hom.toOrderHom 1) h
    have h2 : (ε ≫ s).hom.toOrderHom 1 = 0 := rfl
    have h3 : (𝟙 seg : seg ⟶ seg).hom.toOrderHom 1 = 1 := rfl
    rw [h2, h3] at h1
    exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg (fun f : seg ⟶ seg => f.hom.toOrderHom 0) h
    have h2 : (ε ≫ t).hom.toOrderHom 0 = 1 := rfl
    have h3 : (𝟙 seg : seg ⟶ seg).hom.toOrderHom 0 = 0 := rfl
    rw [h2, h3] at h1
    exact absurd h1 (by decide)
  · exact (CategoryTheory.Equivalence.mk Phi Psi unitIso counitIso).isEquivalence_functor
