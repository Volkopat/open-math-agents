import OMAStatements.S_mo_232949

open OMA.S_mo_232949

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  constructor
  · intro D _ _ a b ha hb h
    have hab : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} := by
      constructor
      · exact Ideal.mem_span_singleton.mpr ⟨b, rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨a, mul_comm a b⟩
    have hab0 : a * b ∈ (⊥ : Ideal D) := h ▸ hab
    have hz : a * b = 0 := Ideal.mem_bot.mp hab0
    exact mul_ne_zero ha hb hz
  · intro R _ _
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hmax
        have htopbot : (⊤ : Ideal R) ≤ ⊥ :=
          hmax (show (⊥ : Ideal R) ≤ ⊤ from bot_le)
        have h1 : (1 : R) ∈ (⊥ : Ideal R) := htopbot (by simp)
        have h10 : (1 : R) = 0 := Ideal.mem_bot.mp h1
        exact one_ne_zero h10
      · intro I J hIJ
        by_cases hI : I = ⊥
        · exact Or.inl hI
        by_cases hJ : J = ⊥
        · exact Or.inr hJ
        exfalso
        obtain ⟨a, haI, ha0⟩ : ∃ a, a ∈ I ∧ a ≠ 0 := by
          by_contra hno
          apply hI
          apply le_antisymm
          · intro x hx
            have hx0 : x = 0 := by
              by_contra hx0
              exact hno ⟨x, hx, hx0⟩
            exact Ideal.mem_bot.mpr hx0
          · exact bot_le
        obtain ⟨b, hbJ, hb0⟩ : ∃ b, b ∈ J ∧ b ≠ 0 := by
          by_contra hno
          apply hJ
          apply le_antisymm
          · intro x hx
            have hx0 : x = 0 := by
              by_contra hx0
              exact hno ⟨x, hx, hx0⟩
            exact Ideal.mem_bot.mpr hx0
          · exact bot_le
        have hspanI : Ideal.span {a} ≤ I :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI)
        have hspanJ : Ideal.span {b} ≤ J :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ)
        apply h a b ha0 hb0
        apply bot_unique
        calc
          Ideal.span {a} ⊓ Ideal.span {b} ≤ I ⊓ J := inf_le_inf hspanI hspanJ
          _ = ⊥ := hIJ
    · intro hIrred a b ha hb hspan
      rcases hIrred.2 hspan with hA | hB
      · apply ha
        have ha' : a ∈ (⊥ : Ideal R) := by
          rw [← hA]
          exact Ideal.subset_span (Set.mem_singleton a)
        exact Ideal.mem_bot.mp ha'
      · apply hb
        have hb' : b ∈ (⊥ : Ideal R) := by
          rw [← hB]
          exact Ideal.subset_span (Set.mem_singleton b)
        exact Ideal.mem_bot.mp hb'
