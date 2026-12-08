import OMAStatements.S_mo_355868

open OMA.S_mo_355868

theorem OMA.solution : type_of% @OMA.S_mo_355868.main := by
  refine ⟨(⟨3, by norm_num⟩ : Polygon), (⟨4, by norm_num⟩ : Polygon), ?_, ?_, ?_⟩
  · unfold twoSegments incident
    decide
  · unfold twoSegments incident
    decide
  · intro h
    rcases h with ⟨ve, _, _⟩
    have hcard : (3 : ℕ) = 4 := by
      simpa using Fintype.card_congr ve
    omega
