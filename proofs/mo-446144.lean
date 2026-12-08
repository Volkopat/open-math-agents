import OMAStatements.S_mo_446144

open OMA.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g hf hg
  rcases hf with ⟨hf_nonneg, hf_zero, hf_add, hf_mul⟩
  rcases hg with ⟨hg_nonneg, hg_zero, hg_add, hg_mul⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg (hf_nonneg x) (hg_nonneg x)
  · intro x
    constructor
    · intro h
      have hfx : f x = 0 := by
        have hfn := hf_nonneg x
        have hgn := hg_nonneg x
        dsimp at h
        linarith
      exact (hf_zero x).mp hfx
    · intro hx
      subst x
      change f 0 + g 0 = 0
      rw [(hf_zero 0).mpr rfl, (hg_zero 0).mpr rfl, add_zero]
  · intro x y
    dsimp
    have h₁ := hf_add x y
    have h₂ := hg_add x y
    linarith
  · intro x y
    dsimp
    calc
      f (x * y) + g (x * y) ≤ f x * f y + g x * g y :=
        add_le_add (hf_mul x y) (hg_mul x y)
      _ ≤ (f x + g x) * (f y + g y) := by
        nlinarith [mul_nonneg (hf_nonneg x) (hg_nonneg y),
          mul_nonneg (hg_nonneg x) (hf_nonneg y)]
