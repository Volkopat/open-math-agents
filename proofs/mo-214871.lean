import OMAStatements.S_mo_214871

open OMA.S_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    by_cases h : x₁ * y₁ + x₂ * y₂ ≤ 0
    · left
      nlinarith
    · right
      have h' : 0 < x₁ * y₁ + x₂ * y₂ := lt_of_not_ge h
      nlinarith
  · intro m hm h
    rcases h with h | h <;> norm_num at h <;> linarith
