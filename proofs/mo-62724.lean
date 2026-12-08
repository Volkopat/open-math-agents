import OMAStatements.S_mo_62724

open OMA.S_mo_62724 Polynomial

theorem orbit_finite_aux (L : Type*) [Field L] (H : Subgroup (L ≃+* L))
    (hH : @IsCompact (L ≃+* L) (pointwiseTopology L) (H : Set (L ≃+* L))) (x : L) :
    Set.Finite {y : L | ∃ h ∈ H, h x = y} := by
  let _t1 : TopologicalSpace L := ⊥
  have _t2 : DiscreteTopology L := ⟨rfl⟩
  let _t3 : TopologicalSpace (L ≃+* L) := pointwiseTopology L
  have hc : Continuous (fun σ : L ≃+* L => σ x) := by
    have h1 : Continuous (fun σ : L ≃+* L => (fun x : L => σ x)) := continuous_induced_dom
    exact (continuous_apply x).comp h1
  have h2 := (hH.image hc).finite_of_discrete
  convert h2 using 1
  ext y
  simp

theorem poly_aux (L : Type*) [Field L] (H : Subgroup (L ≃+* L))
    (hH : @IsCompact (L ≃+* L) (pointwiseTopology L) (H : Set (L ≃+* L))) (x : L) :
    ∃ q : (FixedPoints.subfield H L)[X], q.Monic ∧ aeval x q = 0 ∧
      Splits (q.map (algebraMap (FixedPoints.subfield H L) L)) ∧
      (q.map (algebraMap (FixedPoints.subfield H L) L)).Separable := by
  classical
  have hfin := orbit_finite_aux L H hH x
  set S : Finset L := hfin.toFinset with hS
  have hmem : ∀ y, y ∈ S ↔ ∃ h ∈ H, h x = y := by
    intro y; simp [hS]
  set p : L[X] := ∏ y ∈ S, (X - C y) with hp
  have hfix : ∀ h ∈ H, p.map (h : L →+* L) = p := by
    intro h hh
    rw [hp, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_nbij' (fun y => h y) (fun y => h⁻¹ y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨g, hg, rfl⟩ := (hmem y).1 hy
      exact (hmem _).2 ⟨h * g, H.mul_mem hh hg, rfl⟩
    · intro y hy
      obtain ⟨g, hg, rfl⟩ := (hmem y).1 hy
      refine (hmem _).2 ⟨h⁻¹ * g, H.mul_mem (H.inv_mem hh) hg, rfl⟩
    · intro y _; simp
    · intro y _; simp
    · intro y _; rfl
  have hco : p ∈ Polynomial.lifts (algebraMap (FixedPoints.subfield H L) L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨p.coeff n, ?_⟩, rfl⟩
    intro ⟨h, hh⟩
    have := congrArg (fun r => r.coeff n) (hfix h hh)
    simpa [Polynomial.coeff_map] using this
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hco
  have hpm : p.Monic := monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact (Polynomial.monic_map_iff (f := algebraMap (FixedPoints.subfield H L) L)).1 (hq ▸ hpm)
  · rw [aeval_def, eval₂_eq_eval_map]
    change eval x (q.map (algebraMap (FixedPoints.subfield H L) L)) = 0
    rw [hq, hp, eval_prod]
    exact Finset.prod_eq_zero ((hmem x).2 ⟨1, H.one_mem, rfl⟩) (by simp)
  · rw [hq]
    exact Splits.prod (fun y _ => Splits.X_sub_C y)
  · rw [hq, hp]
    exact Polynomial.separable_prod_X_sub_C_iff'.2 (fun a _ b _ h => h)

theorem isGalois_aux (L : Type*) [Field L] (H : Subgroup (L ≃+* L))
    (hH : @IsCompact (L ≃+* L) (pointwiseTopology L) (H : Set (L ≃+* L))) :
    IsGalois (FixedPoints.subfield H L) L := by
  have hint : ∀ x : L, IsIntegral (FixedPoints.subfield H L) x := fun x => by
    obtain ⟨q, hq, hx, -, -⟩ := poly_aux L H hH x
    exact ⟨q, hq, by rwa [aeval_def] at hx⟩
  have hdvd : ∀ x : L, ∃ q : (FixedPoints.subfield H L)[X],
      minpoly (FixedPoints.subfield H L) x ∣ q ∧ q.Monic ∧
      Splits (q.map (algebraMap (FixedPoints.subfield H L) L)) ∧
      (q.map (algebraMap (FixedPoints.subfield H L) L)).Separable := by
    intro x
    obtain ⟨q, hq, hx, hs, hsep⟩ := poly_aux L H hH x
    exact ⟨q, minpoly.dvd _ x hx, hq, hs, hsep⟩
  refine isGalois_iff.2 ⟨⟨fun x => ?_⟩, ?_⟩
  · obtain ⟨q, hd, -, -, hsep⟩ := hdvd x
    exact (Polynomial.separable_map _).1 (Separable.of_dvd hsep (Polynomial.map_dvd _ hd))
  · have _ha : Algebra.IsAlgebraic (FixedPoints.subfield H L) L := ⟨fun x => (hint x).isAlgebraic⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hd, hq, hs, -⟩ := hdvd x
    exact Splits.of_dvd hs ((hq.map _).ne_zero) (Polynomial.map_dvd _ hd)

theorem OMA.solution : type_of% @OMA.S_mo_62724.main := by
  intro L _ H hH
  have hG := isGalois_aux L H hH
  refine ⟨hG, ?_⟩
  intro σ hσ
  set K := FixedPoints.subfield H L with hK
  let f : (L ≃ₐ[K] L) →* (L ≃+* L) :=
    { toFun := fun τ => τ.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hfix : ∀ h ∈ H, ∀ r : K, h (algebraMap K L r) = algebraMap K L r := by
    intro h hh r
    exact r.2 ⟨h, hh⟩
  have hcont : @Continuous (L ≃ₐ[K] L) (L ≃+* L) _ (pointwiseTopology L) f := by
    let _t1 : TopologicalSpace L := ⊥
    have _t2 : DiscreteTopology L := ⟨rfl⟩
    let _t3 : TopologicalSpace (L ≃+* L) := pointwiseTopology L
    apply continuous_induced_rng.2
    apply continuous_pi
    intro x
    rw [continuous_discrete_rng]
    intro y
    show IsOpen ((fun τ : L ≃ₐ[K] L => (fun x : L => f τ x) x) ⁻¹' {y})
    by_cases hne : ((fun τ : L ≃ₐ[K] L => (fun x : L => f τ x) x) ⁻¹' {y}).Nonempty
    · obtain ⟨τ0, hτ0⟩ := hne
      have hτ0' : τ0 x = y := hτ0
      have hst := stabilizer_isOpen_of_isIntegral (K := K) (L := L) x
      have : ((fun τ : L ≃ₐ[K] L => (fun x : L => f τ x) x) ⁻¹' {y}) =
          (fun τ : L ≃ₐ[K] L => τ0⁻¹ * τ) ⁻¹'
            (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)) := by
        ext τ
        constructor
        · intro h
          have h1 : τ x = y := h
          show τ0.symm (τ x) = x
          rw [h1, ← hτ0']
          exact τ0.symm_apply_apply x
        · intro h
          have h' : τ0.symm (τ x) = x := h
          show τ x = y
          calc τ x = τ0 (τ0.symm (τ x)) := (τ0.apply_symm_apply _).symm
            _ = τ0 x := by rw [h']
            _ = y := hτ0'
      rw [this]
      exact (continuous_const.mul continuous_id).isOpen_preimage _ hst
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact isOpen_empty
  have hT2 : @T2Space (L ≃+* L) (pointwiseTopology L) := by
    let _t1 : TopologicalSpace L := ⊥
    have _t2 : DiscreteTopology L := ⟨rfl⟩
    let _t3 : TopologicalSpace (L ≃+* L) := pointwiseTopology L
    exact (Function.Injective.isEmbedding_induced (f := fun σ : L ≃+* L => (fun x : L => σ x))
      (fun a b h => RingEquiv.ext (congrFun h))).t2Space
  have hHc : @IsClosed (L ≃+* L) (pointwiseTopology L) (H : Set (L ≃+* L)) :=
    @IsCompact.isClosed _ (pointwiseTopology L) hT2 _ hH
  have hcl : IsClosed ((H.comap f : Subgroup (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)) := by
    let _t3 : TopologicalSpace (L ≃+* L) := pointwiseTopology L
    exact hHc.preimage hcont
  let Hc : ClosedSubgroup (L ≃ₐ[K] L) := ⟨H.comap f, hcl⟩
  have key := InfiniteGalois.fixingSubgroup_fixedField Hc
  let σ' : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := σ) (fun r => hσ _ r.2)
  have hmem : σ' ∈ (IntermediateField.fixedField Hc.toSubgroup).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxK : x ∈ FixedPoints.subfield H L := by
      rintro ⟨h, hh⟩
      have hh' : (AlgEquiv.ofRingEquiv (f := h) (hfix h hh)) ∈ Hc.toSubgroup := hh
      exact hx _ hh'
    exact hσ x hxK
  rw [key] at hmem
  exact hmem
