import OMAStatements.S_mo_145804

open OMA.S_mo_145804

theorem OMA.solution : type_of% @OMA.S_mo_145804.main := by
  intro s hs
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  have h2 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  rw [h2] at h1
  have hne : riemannZeta s ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  exact eq_one_div_of_mul_eq_one_right h1
