import OMAStatements.S_mo_381382

open OMA.S_mo_381382

theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  dsimp
  have hpow : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hlin : (1 : ℝ) + t ≠ 0 := by linarith
  have hsq : ((1 : ℝ) + t) ^ 2 ≠ 0 := pow_ne_zero 2 hlin
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
