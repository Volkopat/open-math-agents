import OMAStatements.S_mse_4265002

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  constructor
  · simp only [pow_succ] at h₃
    linear_combination i * h₃ - (q - 1) * h₁ + q * h₂
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hi)).2
    linear_combination -i * h₁ - 2 * h₂
