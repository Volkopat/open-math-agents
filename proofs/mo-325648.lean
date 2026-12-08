import OMAStatements.S_mo_325648

open OMA.S_mo_325648 AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct

noncomputable section

/-- the relation `u ^ 2 + y ^ 2 = 0` in `ℝ[y][u]`. -/
def qpoly : ℝ[X][X] := (X : ℝ[X][X]) ^ 2 + C ((X : ℝ[X]) ^ 2)

lemma qpoly_monic : qpoly.Monic := by
  unfold qpoly
  apply monic_X_pow_add
  exact lt_of_le_of_lt degree_C_le (by norm_num)

lemma qpoly_irreducible : Irreducible qpoly := by
  refine Polynomial.Monic.irreducible_of_irreducible_map (Polynomial.evalRingHom (1 : ℝ)) qpoly qpoly_monic ?_
  have h : qpoly.map (Polynomial.evalRingHom (1 : ℝ)) = (X : ℝ[X]) ^ 2 + C 1 := by
    simp [qpoly]
  rw [h]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]
    have : ((X : ℝ[X]) ^ 2 + C 1).natDegree = 2 := by
      rw [map_one]
      exact natDegree_X_pow_add_C
    omega
  · intro x hx
    simp at hx
    nlinarith [sq_nonneg x]

instance qpoly_domain : IsDomain (AdjoinRoot qpoly) :=
  AdjoinRoot.isDomain_of_prime qpoly_irreducible.prime

abbrev R0 : CommRingCat := CommRingCat.of ℝ[X]

def ψ1 : ℝ[X] →+* ℝ[X] := (Polynomial.aeval (C (1:ℝ) * X ^ 2 : ℝ[X])).toRingHom
def ψ2 : ℝ[X] →+* ℝ[X] := (Polynomial.aeval (C (-1:ℝ) * X ^ 2 : ℝ[X])).toRingHom

def φ1 : R0 ⟶ R0 := CommRingCat.ofHom ψ1
def φ2 : R0 ⟶ R0 := CommRingCat.ofHom ψ2

lemma sqMap_one : sqMap 1 = Spec.map φ1 := rfl
lemma sqMap_neg : sqMap (-1) = Spec.map φ2 := rfl

/-- the structure ring hom `ℝ[x] → ℝ[y][u]/(u^2+y^2)`. -/
def inlQ : ℝ[X] →+* AdjoinRoot qpoly :=
  Polynomial.eval₂RingHom ((AdjoinRoot.of qpoly).comp C) (AdjoinRoot.root qpoly)

lemma root_sq : (AdjoinRoot.root qpoly) ^ 2 + AdjoinRoot.of qpoly ((X : ℝ[X]) ^ 2) = 0 := by
  have := AdjoinRoot.eval₂_root qpoly
  rw [qpoly, eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at this
  exact this

lemma ψ1_C (r : ℝ) : ψ1 (C r) = C r := by simp [ψ1]
lemma ψ2_C (r : ℝ) : ψ2 (C r) = C r := by simp [ψ2]
lemma ψ1_X : ψ1 X = X ^ 2 := by simp [ψ1]
lemma ψ2_X : ψ2 X = - X ^ 2 := by simp [ψ2]

lemma inlQ_X : inlQ X = AdjoinRoot.root qpoly := by simp [inlQ]
lemma inlQ_X_sq : inlQ (X ^ 2) = (AdjoinRoot.root qpoly) ^ 2 := by simp [inlQ]

lemma inlQ_w : inlQ.comp ψ1 = (AdjoinRoot.of qpoly).comp ψ2 := by
  apply Polynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, ψ1_C, ψ2_C]
    simp [inlQ]
  · have hs := root_sq
    rw [RingHom.comp_apply, RingHom.comp_apply, ψ1_X, ψ2_X, inlQ_X_sq, map_neg]
    linear_combination hs

/-- the pushout of `φ1` and `φ2` is a domain. -/
lemma pushout_isDomain : IsDomain ↥(pushout φ1 φ2) := by
  let σ : pushout φ1 φ2 ⟶ CommRingCat.of (AdjoinRoot qpoly) :=
    pushout.desc (CommRingCat.ofHom inlQ) (CommRingCat.ofHom (AdjoinRoot.of qpoly))
      (by apply CommRingCat.hom_ext; exact inlQ_w)
  have hcond : ∀ x : ℝ[X], (pushout.inl φ1 φ2).hom (ψ1 x) = (pushout.inr φ1 φ2).hom (ψ2 x) := by
    intro x
    have := congrArg (fun h => h.hom x) (pushout.condition (f := φ1) (g := φ2))
    exact this
  have hrel : (pushout.inl φ1 φ2).hom (X ^ 2) = (pushout.inr φ1 φ2).hom (- X ^ 2) := by
    have := hcond X
    rwa [ψ1_X, ψ2_X] at this
  let τ : AdjoinRoot qpoly →+* ↥(pushout φ1 φ2) :=
    AdjoinRoot.lift (pushout.inr φ1 φ2).hom ((pushout.inl φ1 φ2).hom X) (by
      rw [qpoly, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
      have h := hrel
      simp only [map_pow, map_neg] at h ⊢
      linear_combination h)
  have hσl : ∀ z, σ.hom ((pushout.inl φ1 φ2).hom z) = inlQ z := by
    intro z
    show (pushout.inl φ1 φ2 ≫ σ).hom z = inlQ z
    rw [show pushout.inl φ1 φ2 ≫ σ = CommRingCat.ofHom inlQ from pushout.inl_desc _ _ _]
    rfl
  have hσr : ∀ z, σ.hom ((pushout.inr φ1 φ2).hom z) = AdjoinRoot.of qpoly z := by
    intro z
    show (pushout.inr φ1 φ2 ≫ σ).hom z = AdjoinRoot.of qpoly z
    rw [show pushout.inr φ1 φ2 ≫ σ = CommRingCat.ofHom (AdjoinRoot.of qpoly) from
      pushout.inr_desc _ _ _]
    rfl
  have hτl : τ.comp inlQ = (pushout.inl φ1 φ2).hom := by
    apply Polynomial.ringHom_ext
    · intro r
      have h := hcond (C r)
      rw [ψ1_C, ψ2_C] at h
      rw [show τ.comp inlQ (C r) = (pushout.inr φ1 φ2).hom (C r) by simp [τ, inlQ]]
      exact h.symm
    · simp [τ, inlQ]
  have hτσ : ∀ z, τ (σ.hom z) = z := by
    have : σ ≫ CommRingCat.ofHom τ = 𝟙 _ := by
      apply pushout.hom_ext
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro z
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, hσl,
          Category.comp_id]
        exact congrArg (fun h => h z) hτl
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro z
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, hσr,
          Category.comp_id]
        simp [τ]
    intro z
    exact congrArg (fun h => h.hom z) this
  have hinj : Function.Injective σ.hom := Function.LeftInverse.injective hτσ
  exact Function.Injective.isDomain σ.hom hinj

lemma irred_pullback : IrreducibleSpace ↥(Limits.pullback (sqMap 1) (sqMap (-1))) := by
  have h := isPullback_SpecMap_pushout φ1 φ2
  have := pushout_isDomain
  have : IrreducibleSpace (Spec (pushout φ1 φ2)) := inferInstance
  exact ObjectProperty.prop_of_iso (P := fun X : Scheme => IrreducibleSpace ↥X) h.isoPullback this

lemma sq_comp_str (c : ℝ) : sqMap c ≫ str = str := by
  unfold sqMap str
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  simp

lemma str_geom : GeometricallyIrreducible str := by
  refine ⟨?_⟩
  rw [geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  have h' := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct ℝ K ℝ[X])
  have e : IsDomain (K ⊗[ℝ] ℝ[X]) :=
    MulEquiv.isDomain K[X] ((polyEquivTensor ℝ K).symm.toRingEquiv.toMulEquiv)
  have : IrreducibleSpace (Spec (CommRingCat.of (K ⊗[ℝ] ℝ[X]))) := inferInstance
  have h2 : IsPullback fst snd (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℝ[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ K))) := h
  exact ObjectProperty.prop_of_iso (P := fun X : Scheme => IrreducibleSpace ↥X) (h2.isoIsPullback _ _ h'.flip).symm this

lemma contra {Y : Scheme} (hY : IrreducibleSpace Y) (u v : Γ(Y, ⊤)) (huv : u * v = 0)
    (p q : Spec (CommRingCat.of ℂ) ⟶ Y) (hp : IsUnit (p.appTop u)) (hq : IsUnit (q.appTop v)) :
    False := by
  have h1 : p ⁻¹ᵁ Y.basicOpen u = ⊤ := by
    rw [Scheme.preimage_basicOpen_top]
    exact Scheme.basicOpen_of_isUnit _ hp
  have h2 : q ⁻¹ᵁ Y.basicOpen v = ⊤ := by
    rw [Scheme.preimage_basicOpen_top]
    exact Scheme.basicOpen_of_isUnit _ hq
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstance
  have hz1 : p z ∈ Y.basicOpen u := by
    have : z ∈ p ⁻¹ᵁ Y.basicOpen u := by rw [h1]; trivial
    exact this
  have hz2 : q z ∈ Y.basicOpen v := by
    have : z ∈ q ⁻¹ᵁ Y.basicOpen v := by rw [h2]; trivial
    exact this
  have hpre := (PreirreducibleSpace.isPreirreducible_univ (X := Y))
  obtain ⟨w, -, hw1, hw2⟩ := hpre (Y.basicOpen u).1 (Y.basicOpen v).1 (Y.basicOpen u).2
    (Y.basicOpen v).2 ⟨p z, trivial, hz1⟩ ⟨q z, trivial, hz2⟩
  have : w ∈ Y.basicOpen (u * v) := by
    rw [Scheme.basicOpen_mul]
    exact ⟨hw1, hw2⟩
  rw [huv, Scheme.basicOpen_zero] at this
  exact this


def evC (z : ℂ) : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z

def GG (R : CommRingCat) : R →+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom

lemma appTop_GG {R S : CommRingCat} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop (GG R r) = GG S (f.hom r) := by
  have := congrArg (fun h => h.hom r) (Scheme.ΓSpecIso_inv_naturality f)
  exact this.symm

lemma evC_comp (z : ℂ) (hz : z ^ 2 = -1) : (evC 1).comp ψ1 = (evC z).comp ψ2 := by
  apply Polynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, ψ1_C, ψ2_C]
    simp [evC]
  · rw [RingHom.comp_apply, RingHom.comp_apply, ψ1_X, ψ2_X]
    simp [evC, hz]

def ptT (z : ℂ) (hz : z ^ 2 = -1) :
    Spec (CommRingCat.of ℂ) ⟶ Limits.pullback (sqMap 1) (sqMap (-1)) :=
  Limits.pullback.lift (Spec.map (CommRingCat.ofHom (evC 1))) (Spec.map (CommRingCat.ofHom (evC z)))
    (by
      rw [sqMap_one, sqMap_neg, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (evC_comp z hz))

abbrev cc : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

abbrev YY : Scheme :=
  Limits.pullback (Limits.pullback.fst (sqMap 1) (sqMap (-1)) ≫ str) cc

abbrev TT : Scheme := Limits.pullback (sqMap 1) (sqMap (-1))
abbrev aa : TT ⟶ Spec R0 := Limits.pullback.fst _ _
abbrev bb : TT ⟶ Spec R0 := Limits.pullback.snd _ _
abbrev Y1 : YY ⟶ TT := Limits.pullback.fst _ _
abbrev Y2 : YY ⟶ Spec (CommRingCat.of ℂ) := Limits.pullback.snd _ _

def ptY (z : ℂ) (hz : z ^ 2 = -1) : Spec (CommRingCat.of ℂ) ⟶ YY :=
  Limits.pullback.lift (ptT z hz) (𝟙 _) (by
    rw [Category.id_comp, ← Category.assoc]
    have : ptT z hz ≫ aa = Spec.map (CommRingCat.ofHom (evC 1)) := Limits.pullback.lift_fst _ _ _
    rw [this]
    unfold str cc
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp [evC])

lemma ptY_Y1 (z : ℂ) (hz : z ^ 2 = -1) : ptY z hz ≫ Y1 = ptT z hz := Limits.pullback.lift_fst _ _ _
lemma ptY_Y2 (z : ℂ) (hz : z ^ 2 = -1) : ptY z hz ≫ Y2 = 𝟙 _ := Limits.pullback.lift_snd _ _ _
lemma ptT_aa (z : ℂ) (hz : z ^ 2 = -1) : ptT z hz ≫ aa = Spec.map (CommRingCat.ofHom (evC 1)) :=
  Limits.pullback.lift_fst _ _ _
lemma ptT_bb (z : ℂ) (hz : z ^ 2 = -1) : ptT z hz ≫ bb = Spec.map (CommRingCat.ofHom (evC z)) :=
  Limits.pullback.lift_snd _ _ _

lemma rel_T : (aa.appTop (GG R0 X)) ^ 2 + (bb.appTop (GG R0 X)) ^ 2 = 0 := by
  have hc : aa ≫ sqMap 1 = bb ≫ sqMap (-1) := Limits.pullback.condition
  have e1 : (aa ≫ sqMap 1).appTop (GG R0 X) = (aa.appTop (GG R0 X)) ^ 2 := by
    show aa.appTop ((sqMap 1).appTop (GG R0 X)) = _
    rw [sqMap_one, appTop_GG, show φ1.hom X = X ^ 2 from ψ1_X, map_pow, map_pow]
  have e2 : (bb ≫ sqMap (-1)).appTop (GG R0 X) = - (bb.appTop (GG R0 X)) ^ 2 := by
    show bb.appTop ((sqMap (-1)).appTop (GG R0 X)) = _
    rw [sqMap_neg, appTop_GG, show φ2.hom X = - X ^ 2 from ψ2_X, map_neg, map_pow, map_neg,
      map_pow]
  rw [hc] at e1
  have := e1.symm.trans e2
  linear_combination this

lemma rel_Y : (Y1.appTop (aa.appTop (GG R0 X))) ^ 2 + (Y1.appTop (bb.appTop (GG R0 X))) ^ 2 = 0 := by
  have h : Y1.appTop ((aa.appTop (GG R0 X)) ^ 2 + (bb.appTop (GG R0 X)) ^ 2) = 0 := by
    rw [rel_T, map_zero]
  rw [map_add, map_pow, map_pow] at h
  exact h

lemma ev_ξ (z : ℂ) (hz : z ^ 2 = -1) :
    (ptY z hz).appTop (Y1.appTop (aa.appTop (GG R0 X))) = 1 := by
  have h1 : ptY z hz ≫ Y1 ≫ aa = Spec.map (CommRingCat.ofHom (evC 1)) := by
    rw [← Category.assoc, ptY_Y1, ptT_aa]
  have : (ptY z hz ≫ Y1 ≫ aa).appTop (GG R0 X) =
      (ptY z hz).appTop (Y1.appTop (aa.appTop (GG R0 X))) := rfl
  rw [← this, h1, appTop_GG]
  have e : (CommRingCat.ofHom (evC 1)).hom X = 1 := by simp [evC]
  rw [e, map_one]

lemma ev_η (z : ℂ) (hz : z ^ 2 = -1) :
    (ptY z hz).appTop (Y1.appTop (bb.appTop (GG R0 X))) = GG (CommRingCat.of ℂ) z := by
  have h1 : ptY z hz ≫ Y1 ≫ bb = Spec.map (CommRingCat.ofHom (evC z)) := by
    rw [← Category.assoc, ptY_Y1, ptT_bb]
  have : (ptY z hz ≫ Y1 ≫ bb).appTop (GG R0 X) =
      (ptY z hz).appTop (Y1.appTop (bb.appTop (GG R0 X))) := rfl
  rw [← this, h1, appTop_GG]
  have e : (CommRingCat.ofHom (evC z)).hom X = z := by simp [evC]
  rw [e]

lemma ev_ι (z : ℂ) (hz : z ^ 2 = -1) :
    (ptY z hz).appTop (Y2.appTop (GG (CommRingCat.of ℂ) Complex.I)) =
      GG (CommRingCat.of ℂ) Complex.I := by
  have : (ptY z hz ≫ Y2).appTop (GG (CommRingCat.of ℂ) Complex.I) =
      (ptY z hz).appTop (Y2.appTop (GG (CommRingCat.of ℂ) Complex.I)) := rfl
  rw [← this, ptY_Y2]
  simp

lemma not_geom : ¬ GeometricallyIrreducible (Limits.pullback.fst (sqMap 1) (sqMap (-1)) ≫ str) := by
  intro hg
  have hg' := hg.1
  rw [geometrically_iff_of_commRing] at hg'
  have hY : IrreducibleSpace ↥YY :=
    @hg' ℂ _ _ _ (Limits.pullback.fst _ _) (Limits.pullback.snd _ _) (IsPullback.of_hasPullback _ _)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hmI : (-Complex.I) ^ 2 = -1 := by rw [neg_sq]; exact Complex.I_sq
  have hι2 : (Y2.appTop (GG (CommRingCat.of ℂ) Complex.I)) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, hI, map_neg, map_one, map_neg, map_one]
  have huv : (Y1.appTop (aa.appTop (GG R0 X)) + Y2.appTop (GG (CommRingCat.of ℂ) Complex.I) *
      Y1.appTop (bb.appTop (GG R0 X))) *
      (Y1.appTop (aa.appTop (GG R0 X)) - Y2.appTop (GG (CommRingCat.of ℂ) Complex.I) *
      Y1.appTop (bb.appTop (GG R0 X))) = 0 := by
    linear_combination rel_Y - (Y1.appTop (bb.appTop (GG R0 X))) ^ 2 * hι2
  refine contra hY _ _ huv (ptY (-Complex.I) hmI) (ptY Complex.I hI) ?_ ?_
  · rw [map_add, map_mul, ev_ξ, ev_ι, ev_η]
    have : (1 : Γ(Spec (CommRingCat.of ℂ), ⊤)) + GG (CommRingCat.of ℂ) Complex.I *
        GG (CommRingCat.of ℂ) (-Complex.I) = GG (CommRingCat.of ℂ) 2 := by
      rw [← map_mul, ← map_one (GG (CommRingCat.of ℂ)), ← map_add]
      congr 1
      linear_combination (-1 : ℂ) * hI
    rw [this]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map _
  · rw [map_sub, map_mul, ev_ξ, ev_ι, ev_η]
    have : (1 : Γ(Spec (CommRingCat.of ℂ), ⊤)) - GG (CommRingCat.of ℂ) Complex.I *
        GG (CommRingCat.of ℂ) Complex.I = GG (CommRingCat.of ℂ) 2 := by
      rw [← map_mul, ← map_one (GG (CommRingCat.of ℂ)), ← map_sub]
      congr 1
      linear_combination (-1 : ℂ) * hI
    rw [this]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map _

theorem main_proof : GeometricallyIrreducible str ∧ sqMap 1 ≫ str = str ∧ sqMap (-1) ≫ str = str ∧
    IrreducibleSpace ↥(Limits.pullback (sqMap 1) (sqMap (-1))) ∧
    ¬ GeometricallyIrreducible (Limits.pullback.fst (sqMap 1) (sqMap (-1)) ≫ str) :=
  ⟨str_geom, sq_comp_str 1, sq_comp_str (-1), irred_pullback, not_geom⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_325648.main := by
  exact main_proof
