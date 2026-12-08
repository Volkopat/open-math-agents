import OMAStatements.S_mo_468519

open OMA.S_mo_468519

theorem OMA.solution : type_of% @OMA.S_mo_468519.main := by
  intro α M e hne hcol
  have hcoind : M.Coindep {e} := by
    rw [Matroid.coindep_def]
    have hE : e ∈ M✶.E := by simpa using hne.mem_ground
    exact (Matroid.isNonloop_of_not_isLoop hE hcol).indep
  have hind : M.Indep {e} := hne.indep
  refine ⟨fun B => ?_, fun C => ?_⟩
  · by_cases heB : e ∈ B
    · rw [hind.contract_isBase_iff]
      simp [heB, Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 heB)]
    · rw [hcoind.delete_isBase_iff]
      simp [heB]
  · by_cases heC : e ∈ C
    · have hCeq : C \ {e} ∪ {e} = C :=
        Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 heC)
      have key : M.IsCircuit C ↔ (M.contract {e}).IsCircuit (C \ {e}) ∧
          (M.delete {e}).Indep (C \ {e}) := by
        constructor
        · intro hC
          have hnt : C.Nontrivial := by
            by_contra h
            rw [Set.not_nontrivial_iff] at h
            have := h.eq_singleton_of_mem heC
            subst this
            exact hne.not_isLoop (Matroid.singleton_isCircuit.1 hC)
          refine ⟨hC.contractElem_isCircuit hnt heC, ?_⟩
          rw [Matroid.delete_indep_iff]
          refine ⟨(Matroid.isCircuit_iff_forall_ssubset.1 hC).2 ?_, by simp⟩
          refine ⟨Set.sdiff_subset, fun h => ?_⟩
          have := h heC
          simp at this
        · rintro ⟨h1, h2⟩
          rw [Matroid.delete_indep_iff] at h2
          rw [Matroid.isCircuit_iff_forall_ssubset] at h1 ⊢
          obtain ⟨hd, hs⟩ := h1
          have hdj : Disjoint (C \ {e}) {e} := by simp
          have hsub : C ⊆ M.E := by
            have := hd.subset_ground
            simp only [Matroid.contract_ground] at this
            intro x hx
            by_cases hxe : x = e
            · subst hxe; exact hne.mem_ground
            · exact (this ⟨hx, hxe⟩).1
          have hdep : ¬ M.Indep C := by
            intro hI
            apply hd.not_indep
            rw [hind.contract_indep_iff]
            exact ⟨hdj, by rw [hCeq]; exact hI⟩
          refine ⟨Matroid.dep_iff.2 ⟨hdep, hsub⟩, fun I hI => ?_⟩
          by_cases heI : e ∈ I
          · have hI' : I \ {e} ⊂ C \ {e} := by
              refine ⟨Set.sdiff_subset_sdiff_left hI.subset, fun h => ?_⟩
              apply hI.not_subset
              intro x hx
              by_cases hxe : x = e
              · subst hxe; exact heI
              · exact (h ⟨hx, hxe⟩).1
            have h3 := hs hI'
            rw [hind.contract_indep_iff] at h3
            have h4 := h3.2
            rwa [Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 heI)] at h4
          · refine h2.1.subset ?_
            intro x hx
            exact ⟨hI.subset hx, fun h => heI (by rw [Set.mem_singleton_iff.1 h] at hx; exact hx)⟩
      rw [key]
      simp [heC]
    · simp [heC]
