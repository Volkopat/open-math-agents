import OMAStatements.S_mo_356257

open OMA.S_mo_356257

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  constructor
  · simp [Matrix.det_fin_two] <;> ring
  constructor
  · simp [Matrix.det_fin_two] <;> ring
  · have hdet : Matrix.det !![(0:ℝ), a; b, 0] = -a * b := by
      simp [Matrix.det_fin_two] <;> ring
    rw [hdet]
    constructor
    · intro h
      constructor
      · intro ha
        apply h
        rw [ha]
        ring
      · intro hb
        apply h
        rw [hb]
        ring
    · rintro ⟨ha, hb⟩
      exact mul_ne_zero (neg_ne_zero.mpr ha) hb
