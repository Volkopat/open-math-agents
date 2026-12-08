import OMAStatements.S_mo_391827

open OMA.S_mo_391827

lemma span_D_of_adjoin_top {k E : Type} [Field k] [Field E] [Algebra k E] (S : Set E)
    (h : IntermediateField.adjoin k S = ⊤) :
    Submodule.span E (KaehlerDifferential.D k E '' S) = ⊤ := by
  set N : Submodule E (Ω[E⁄k]) := Submodule.span E (KaehlerDifferential.D k E '' S) with hN
  let L : IntermediateField k E :=
    { carrier := {x | KaehlerDifferential.D k E x ∈ N}
      mul_mem' := by
        intro a b ha hb
        change KaehlerDifferential.D k E (a * b) ∈ N
        change KaehlerDifferential.D k E a ∈ N at ha
        change KaehlerDifferential.D k E b ∈ N at hb
        rw [Derivation.leibniz]
        exact N.add_mem (N.smul_mem _ hb) (N.smul_mem _ ha)
      add_mem' := by
        intro a b ha hb
        change KaehlerDifferential.D k E (a + b) ∈ N
        change KaehlerDifferential.D k E a ∈ N at ha
        change KaehlerDifferential.D k E b ∈ N at hb
        rw [map_add]
        exact N.add_mem ha hb
      algebraMap_mem' := by
        intro c
        change KaehlerDifferential.D k E (algebraMap k E c) ∈ N
        rw [Derivation.map_algebraMap]
        exact N.zero_mem
      inv_mem' := by
        intro a ha
        change KaehlerDifferential.D k E a ∈ N at ha
        change KaehlerDifferential.D k E a⁻¹ ∈ N
        rw [Derivation.leibniz_inv]
        exact N.smul_mem _ ha }
  have hS : S ⊆ (L : Set E) := fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  have hle : IntermediateField.adjoin k S ≤ L := IntermediateField.adjoin_le_iff.mpr hS
  have hall : ∀ x : E, KaehlerDifferential.D k E x ∈ N := by
    intro x
    have : x ∈ L := hle (by rw [h]; trivial)
    exact this
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation k E]
  exact Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hall x)

theorem OMA.solution : type_of% @OMA.S_mo_391827.main := by
  intro k K _ _ _ _ _
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  refine ⟨s, hs, hsep, ?_⟩
  set F : IntermediateField k K := IntermediateField.adjoin k (s : Set K) with hF
  set W : Submodule K (Ω[K⁄k]) :=
    Submodule.span K (Set.range fun x : s => KaehlerDifferential.D k K (x : K)) with hW
  have hFtop : IntermediateField.adjoin k (((↑) : F → K) ⁻¹' (s : Set K)) = ⊤ := by
    apply IntermediateField.lift_injective F
    unfold IntermediateField.lift
    have himg : (F.val : F → K) '' (((↑) : F → K) ⁻¹' (s : Set K)) = (s : Set K) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, IntermediateField.subset_adjoin k (s : Set K) hx⟩, hx, rfl⟩
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
      himg]
  have hspan := span_D_of_adjoin_top (k := k) (E := F) _ hFtop
  have key : ∀ ω : Ω[F⁄k], KaehlerDifferential.map k k F K ω ∈ W := by
    intro ω
    have hω : ω ∈ Submodule.span F (KaehlerDifferential.D k F '' (((↑) : F → K) ⁻¹' (s : Set K))) := by
      rw [hspan]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨⟨y.1, hy⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul, ← algebraMap_smul K a]
      exact W.smul_mem _ hx
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  rw [eq_top_iff]
  intro η hη
  clear hη
  obtain ⟨t, rfl⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F K).surjective η
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c ω =>
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul]
    exact W.smul_mem _ (key ω)
  | add x y hx hy => rw [map_add]; exact W.add_mem hx hy
