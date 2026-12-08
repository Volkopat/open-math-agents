import OMAStatements.S_mo_292403

open OMA.S_mo_292403 Topology Set AlgebraicGeometry

section aux

variable {X : Type*} [TopologicalSpace X]

lemma ccl_inter {s t : Set X} (hs : IsClosed[constructibleTopology X] s)
    (ht : IsClosed[constructibleTopology X] t) : IsClosed[constructibleTopology X] (s ∩ t) :=
  @IsClosed.inter X s t (constructibleTopology X) hs ht

lemma ccl_union {s t : Set X} (hs : IsClosed[constructibleTopology X] s)
    (ht : IsClosed[constructibleTopology X] t) : IsClosed[constructibleTopology X] (s ∪ t) :=
  @IsClosed.union X s t (constructibleTopology X) hs ht

lemma ccl_sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsClosed[constructibleTopology X] s) :
    IsClosed[constructibleTopology X] (⋂₀ S) :=
  @isClosed_sInter X (constructibleTopology X) S hS

lemma ccl_of_cpt {W : Set X} (hWo : IsOpen W) (hWc : IsCompact W) :
    IsClosed[constructibleTopology X] W := by
  refine (@isOpen_compl_iff X W (constructibleTopology X)).1 ?_
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  right
  exact ⟨hWo.isClosed_compl, by simpa using hWc⟩

lemma ccl_compl_of_cpt {W : Set X} (hWo : IsOpen W) (hWc : IsCompact W) :
    IsClosed[constructibleTopology X] Wᶜ :=
  (@isClosed_compl_iff X (constructibleTopology X) W).2
    (hWc.isOpen_constructibleTopology_of_isOpen hWo)

lemma ccl_of_isClosed [PrespectralSpace X] {F : Set X} (hF : IsClosed F) :
    IsClosed[constructibleTopology X] F := by
  refine (@isOpen_compl_iff X F (constructibleTopology X)).1 ?_
  obtain ⟨S, hS, hSeq⟩ := PrespectralSpace.isTopologicalBasis.open_eq_sUnion hF.isOpen_compl
  rw [hSeq]
  exact @isOpen_sUnion X (constructibleTopology X) S
    (fun t ht => (hS ht).2.isOpen_constructibleTopology_of_isOpen (hS ht).1)

lemma cons_elim [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    {ι : Type*} [Nonempty ι] (t : ι → Set X)
    (ht : ∀ i, IsClosed[constructibleTopology X] (t i))
    (hd : Directed (· ⊇ ·) t) (h : ⋂ i, t i = ∅) : ∃ i, t i = ∅ := by
  have hc : CompactSpace (WithConstructibleTopology X) := inferInstance
  have hc' : @CompactSpace X (constructibleTopology X) :=
    @Function.Surjective.compactSpace (WithConstructibleTopology X) X _ (constructibleTopology X)
      WithTopology.ofTopology (WithTopology.continuous_ofTopology _) hc
      (WithTopology.equiv X _).surjective
  obtain ⟨i, hi⟩ := @IsCompact.elim_directed_family_closed X (constructibleTopology X) univ ι _
    (@isCompact_univ X (constructibleTopology X) hc') t ht (by simpa using h) hd
  exact ⟨i, by simpa using hi⟩

lemma cons_nonempty [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    {ι : Type*} [Nonempty ι] (t : ι → Set X)
    (ht : ∀ i, IsClosed[constructibleTopology X] (t i))
    (hd : Directed (· ⊇ ·) t) (hne : ∀ i, (t i).Nonempty) : (⋂ i, t i).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  obtain ⟨i, hi⟩ := cons_elim t ht hd hcon
  exact (hne i).ne_empty hi

lemma gen_eq [PrespectralSpace X] (x : X) :
    {y : X | y ⤳ x} = ⋂₀ {N : Set X | IsOpen N ∧ IsCompact N ∧ x ∈ N} := by
  ext y
  simp only [mem_ofPred_eq, mem_sInter, and_imp]
  constructor
  · intro hy N hNo _ hxN
    exact (specializes_iff_forall_open.1 hy) N hNo hxN
  · intro h
    rw [specializes_iff_forall_open]
    intro W hW hxW
    obtain ⟨N, hN, hxN, hNW⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxW hW
    exact hNW (h N hN.1 hN.2 hxN)

lemma ccl_gen [PrespectralSpace X] (x : X) :
    IsClosed[constructibleTopology X] {y : X | y ⤳ x} := by
  rw [gen_eq]
  apply ccl_sInter
  intro N hN
  exact ccl_of_cpt hN.1 hN.2.1

lemma exists_gen [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    {V : Set X} (hVo : IsOpen V) (hVc : IsCompact V) {x : X} (hx : x ∈ closure V) :
    ∃ v ∈ V, v ⤳ x := by
  by_contra hcon
  push Not at hcon
  let ι := {N : Set X // IsOpen N ∧ IsCompact N ∧ x ∈ N}
  have : Nonempty ι := ⟨⟨univ, isOpen_univ, isCompact_univ, mem_univ _⟩⟩
  have hex := cons_elim (fun N : ι => V ∩ N.1)
    (fun N => ccl_inter (ccl_of_cpt hVo hVc) (ccl_of_cpt N.2.1 N.2.2.1))
    (by
      intro N M
      refine ⟨⟨N.1 ∩ M.1, N.2.1.inter M.2.1, QuasiSeparatedSpace.inter_isCompact _ _ N.2.1 N.2.2.1 M.2.1 M.2.2.1, N.2.2.2, M.2.2.2⟩, ?_, ?_⟩
      · exact fun y hy => ⟨hy.1, hy.2.1⟩
      · exact fun y hy => ⟨hy.1, hy.2.2⟩)
    (by
      ext y
      simp only [mem_iInter, mem_inter_iff, mem_empty_iff_false, iff_false, not_forall]
      by_cases hyV : y ∈ V
      · have : ¬ y ⤳ x := hcon y hyV
        rw [specializes_iff_forall_open] at this
        push Not at this
        obtain ⟨W, hW, hxW, hyW⟩ := this
        obtain ⟨N, hN, hxN, hNW⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxW hW
        exact ⟨⟨N, hN.1, hN.2, hxN⟩, fun h => hyW (hNW h.2)⟩
      · exact ⟨⟨univ, isOpen_univ, isCompact_univ, mem_univ _⟩, fun h => hyV h.1⟩)
  obtain ⟨N, hN⟩ := hex
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx N.1 N.2.1 N.2.2.2
  have : y ∈ V ∩ N.1 := ⟨hy2, hy1⟩
  rw [hN] at this
  exact this

end aux

section main

variable {X : Type*} [TopologicalSpace X]

def Cl (U V : Set X) : Prop := IsOpen V ∧ V ⊆ U ∧ IsOpen (U \ V)

lemma Cl.inter {U V W : Set X} (hV : Cl U V) (hW : Cl U W) : Cl U (V ∩ W) := by
  refine ⟨hV.1.inter hW.1, fun y hy => hV.2.1 hy.1, ?_⟩
  have : U \ (V ∩ W) = (U \ V) ∪ (U \ W) := by
    ext y; simp only [mem_sdiff, mem_inter_iff, mem_union]; tauto
  rw [this]
  exact hV.2.2.union hW.2.2

lemma Cl.isCompact {U V : Set X} (hUc : IsCompact U) (hV : Cl U V) : IsCompact V := by
  have : V = U ∩ (U \ V)ᶜ := by
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, not_and, not_not]
    constructor
    · exact fun hy => ⟨hV.2.1 hy, fun _ => hy⟩
    · exact fun h => h.2 h.1
  rw [this]
  exact hUc.inter_right hV.2.2.isClosed_compl

lemma Q_preconnected [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) {z : X} (hz : z ∈ U) :
    IsPreconnected (⋂₀ {V : Set X | Cl U V ∧ z ∈ V}) := by
  set S : Set (Set X) := {V | Cl U V ∧ z ∈ V} with hS
  have hUS : U ∈ S := ⟨⟨hUo, subset_rfl, by simp⟩, hz⟩
  have hQU : ⋂₀ S ⊆ U := sInter_subset_of_mem hUS
  have hQc : IsCompact (⋂₀ S) := by
    have : ⋂₀ S = U ∩ ⋂₀ ((fun V => (U \ V)ᶜ) '' S) := by
      ext y
      simp only [mem_sInter, mem_inter_iff, mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, mem_compl_iff, mem_sdiff, not_and, not_not]
      constructor
      · intro hy
        exact ⟨hQU (by simpa [mem_sInter] using hy), fun V hV hyU => hy V hV⟩
      · intro h V hV
        exact h.2 V hV h.1
    rw [this]
    refine hUc.inter_right (isClosed_sInter ?_)
    rintro _ ⟨V, hV, rfl⟩
    exact hV.1.2.2.isClosed_compl
  intro u v hu hv hQuv ⟨a, haQ, hau⟩ ⟨b, hbQ, hbv⟩
  by_contra hne
  have hne' : ∀ y ∈ ⋂₀ S, y ∈ u → y ∈ v → False := fun y hy h1 h2 => hne ⟨y, hy, h1, h2⟩
  obtain ⟨O, hOc, hOo, hAO, hOu⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (hQc.diff hv) hu (K := ⋂₀ S \ v) (fun y hy => (hQuv hy.1).resolve_right hy.2)
  obtain ⟨P, hPc, hPo, hBP, hPv⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (hQc.diff hu) hv (K := ⋂₀ S \ u) (fun y hy => (hQuv hy.1).resolve_left hy.2)
  have haO : a ∈ O := hAO ⟨haQ, fun h => hne' a haQ hau h⟩
  have hbP : b ∈ P := hBP ⟨hbQ, fun h => hne' b hbQ h hbv⟩
  have hQOP : ⋂₀ S ⊆ O ∪ P := by
    intro y hy
    by_cases hyv : y ∈ v
    · right
      exact hBP ⟨hy, fun h => hne' y hy h hyv⟩
    · left
      exact hAO ⟨hy, hyv⟩
  have hOPQ : ∀ y ∈ ⋂₀ S, y ∈ O → y ∈ P → False := fun y hy h1 h2 => hne' y hy (hOu h1) (hPv h2)
  have : Nonempty S := ⟨⟨U, hUS⟩⟩
  have hOPc : IsCompact (O ∪ P) := hOc.union hPc
  have hOPo : IsOpen (O ∪ P) := hOo.union hPo
  obtain ⟨V, hV⟩ := cons_elim (fun V : S => (V.1 ∩ (O ∪ P)ᶜ) ∪ (V.1 ∩ O ∩ P))
    (fun V => ccl_union
      (ccl_inter (ccl_of_cpt V.2.1.1 (V.2.1.isCompact hUc)) (ccl_compl_of_cpt hOPo hOPc))
      (ccl_inter (ccl_inter (ccl_of_cpt V.2.1.1 (V.2.1.isCompact hUc)) (ccl_of_cpt hOo hOc))
        (ccl_of_cpt hPo hPc)))
    (by
      intro V W
      refine ⟨⟨V.1 ∩ W.1, V.2.1.inter W.2.1, V.2.2, W.2.2⟩, ?_, ?_⟩
      · intro y hy
        rcases hy with hy | hy
        · exact Or.inl ⟨hy.1.1, hy.2⟩
        · exact Or.inr ⟨⟨hy.1.1.1, hy.1.2⟩, hy.2⟩
      · intro y hy
        rcases hy with hy | hy
        · exact Or.inl ⟨hy.1.2, hy.2⟩
        · exact Or.inr ⟨⟨hy.1.1.2, hy.1.2⟩, hy.2⟩)
    (by
      ext y
      simp only [mem_iInter, mem_union, mem_inter_iff, mem_compl_iff, mem_empty_iff_false,
        iff_false, not_forall]
      by_cases hy : y ∈ ⋂₀ S
      · refine ⟨⟨U, hUS⟩, ?_⟩
        rintro (h | h)
        · exact h.2 (hQOP hy)
        · exact hOPQ y hy h.1.2 h.2
      · rw [mem_sInter] at hy
        push Not at hy
        obtain ⟨V, hVS, hyV⟩ := hy
        refine ⟨⟨V, hVS⟩, ?_⟩
        rintro (h | h)
        · exact hyV h.1
        · exact hyV h.1.1)
  have hVsub : V.1 ⊆ O ∪ P := by
    intro y hy
    by_contra hyOP
    have : y ∈ (V.1 ∩ (O ∪ P)ᶜ) ∪ (V.1 ∩ O ∩ P) := Or.inl ⟨hy, hyOP⟩
    rw [hV] at this
    exact this
  have hVOP : ∀ y ∈ V.1, y ∈ O → y ∈ P → False := by
    intro y hy h1 h2
    have : y ∈ (V.1 ∩ (O ∪ P)ᶜ) ∪ (V.1 ∩ O ∩ P) := Or.inr ⟨⟨hy, h1⟩, h2⟩
    rw [hV] at this
    exact this
  have hClO : Cl U (V.1 ∩ O) := by
    refine ⟨V.2.1.1.inter hOo, fun y hy => V.2.1.2.1 hy.1, ?_⟩
    have : U \ (V.1 ∩ O) = (U \ V.1) ∪ (V.1 ∩ P) := by
      ext y
      simp only [mem_sdiff, mem_inter_iff, mem_union]
      constructor
      · rintro ⟨hyU, hn⟩
        by_cases hyV : y ∈ V.1
        · right
          refine ⟨hyV, ?_⟩
          rcases hVsub hyV with h | h
          · exact absurd ⟨hyV, h⟩ hn
          · exact h
        · left; exact ⟨hyU, hyV⟩
      · rintro (⟨hyU, hyV⟩ | ⟨hyV, hyP⟩)
        · exact ⟨hyU, fun h => hyV h.1⟩
        · exact ⟨V.2.1.2.1 hyV, fun h => hVOP y hyV h.2 hyP⟩
    rw [this]
    exact V.2.1.2.2.union (V.2.1.1.inter hPo)
  have hClP : Cl U (V.1 ∩ P) := by
    refine ⟨V.2.1.1.inter hPo, fun y hy => V.2.1.2.1 hy.1, ?_⟩
    have : U \ (V.1 ∩ P) = (U \ V.1) ∪ (V.1 ∩ O) := by
      ext y
      simp only [mem_sdiff, mem_inter_iff, mem_union]
      constructor
      · rintro ⟨hyU, hn⟩
        by_cases hyV : y ∈ V.1
        · right
          refine ⟨hyV, ?_⟩
          rcases hVsub hyV with h | h
          · exact h
          · exact absurd ⟨hyV, h⟩ hn
        · left; exact ⟨hyU, hyV⟩
      · rintro (⟨hyU, hyV⟩ | ⟨hyV, hyO⟩)
        · exact ⟨hyU, fun h => hyV h.1⟩
        · exact ⟨V.2.1.2.1 hyV, fun h => hVOP y hyV hyO h.2⟩
    rw [this]
    exact V.2.1.2.2.union (V.2.1.1.inter hOo)
  have hzV : z ∈ V.1 := V.2.2
  rcases hVsub hzV with hzO | hzP
  · have hQsub : ⋂₀ S ⊆ V.1 ∩ O := sInter_subset_of_mem ⟨hClO, hzV, hzO⟩
    exact hVOP b (hQsub hbQ).1 (hQsub hbQ).2 hbP
  · have hQsub : ⋂₀ S ⊆ V.1 ∩ P := sInter_subset_of_mem ⟨hClP, hzV, hzP⟩
    exact hVOP a (hQsub haQ).1 haO (hQsub haQ).2

lemma top_main [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    {U Z : Set X} (hUo : IsOpen U) (hUc : IsCompact U) (hZ : IsClosed Z) {z : X} (hz : z ∈ U)
    (hZU : Z = connectedComponentIn U z) : Z = connectedComponent z := by
  set S : Set (Set X) := {V | Cl U V ∧ z ∈ V} with hS
  have hUS : U ∈ S := ⟨⟨hUo, subset_rfl, by simp⟩, hz⟩
  have hQU : ⋂₀ S ⊆ U := sInter_subset_of_mem hUS
  have hzQ : z ∈ ⋂₀ S := fun V hV => hV.2
  have hQZ : ⋂₀ S ⊆ Z := by
    rw [hZU]
    exact (Q_preconnected hUo hUc hz).subset_connectedComponentIn hzQ hQU
  have hex : ∃ V ∈ S, closure V ∩ Uᶜ = ∅ := by
    by_contra hcon
    push Not at hcon
    have : Nonempty S := ⟨⟨U, hUS⟩⟩
    have hdir : Directed (· ⊇ ·) (fun V : S => closure V.1 ∩ Uᶜ) := by
      intro V W
      refine ⟨⟨V.1 ∩ W.1, V.2.1.inter W.2.1, V.2.2, W.2.2⟩, ?_, ?_⟩
      · exact inter_subset_inter_left _ (closure_mono inter_subset_left)
      · exact inter_subset_inter_left _ (closure_mono inter_subset_right)
    obtain ⟨x, hx⟩ := cons_nonempty (fun V : S => closure V.1 ∩ Uᶜ)
      (fun V => ccl_of_isClosed (isClosed_closure.inter hUo.isClosed_compl)) hdir
      (fun V => hcon V.1 V.2)
    simp only [mem_iInter, mem_inter_iff] at hx
    have hxU : x ∈ Uᶜ := (hx ⟨U, hUS⟩).2
    have hxcl : ∀ V : S, x ∈ closure V.1 := fun V => (hx V).1
    have hdir2 : Directed (· ⊇ ·) (fun V : S => V.1 ∩ {y | y ⤳ x}) := by
      intro V W
      refine ⟨⟨V.1 ∩ W.1, V.2.1.inter W.2.1, V.2.2, W.2.2⟩, ?_, ?_⟩
      · exact inter_subset_inter_left _ inter_subset_left
      · exact inter_subset_inter_left _ inter_subset_right
    obtain ⟨y, hy⟩ := cons_nonempty (fun V : S => V.1 ∩ {y | y ⤳ x})
      (fun V => ccl_inter (ccl_of_cpt V.2.1.1 (V.2.1.isCompact hUc)) (ccl_gen x)) hdir2
      (fun V => by
        obtain ⟨v, hv, hvx⟩ := exists_gen V.2.1.1 (V.2.1.isCompact hUc) (hxcl V)
        exact ⟨v, hv, hvx⟩)
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq] at hy
    have hyQ : y ∈ ⋂₀ S := fun V hV => (hy ⟨V, hV⟩).1
    have hyx : y ⤳ x := (hy ⟨U, hUS⟩).2
    have hxZ : x ∈ Z := by
      have : x ∈ closure {y} := specializes_iff_mem_closure.1 hyx
      exact hZ.closure_subset_iff.2 (singleton_subset_iff.2 (hQZ hyQ)) this
    rw [hZU] at hxZ
    exact hxU (connectedComponentIn_subset U z hxZ)
  obtain ⟨V, hVS, hVcl⟩ := hex
  have hVclosed : IsClosed V := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxU : x ∈ U := by
      by_contra h
      have : x ∈ closure V ∩ Uᶜ := ⟨hx, h⟩
      rw [hVcl] at this
      exact this
    by_contra hxV
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx (U \ V) hVS.1.2.2 ⟨hxU, hxV⟩
    exact hy1.2 hy2
  have hVclopen : IsClopen V := ⟨hVclosed, hVS.1.1⟩
  apply Subset.antisymm
  · rw [hZU] at hZ ⊢
    exact isPreconnected_connectedComponentIn.subset_connectedComponent (mem_connectedComponentIn hz)
  · have h1 : connectedComponent z ⊆ V := hVclopen.connectedComponent_subset hVS.2
    rw [hZU]
    exact isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent
      (h1.trans hVS.1.2.1)

end main

theorem OMA.solution : type_of% @OMA.S_mo_292403.main := by
  intro X _ _ U hU Z hZ hZU
  obtain ⟨z, hz, hZz⟩ := hZU
  exact ⟨z, top_main U.isOpen hU.isCompact hZ hz hZz⟩
