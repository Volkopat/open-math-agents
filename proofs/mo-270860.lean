import OMAStatements.S_mo_270860

open OMA.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  dsimp
  constructor
  · intro hv
    have hzero : Complex.I * (a : ℂ) = 0 := by
      simpa only [Matrix.cons_val_zero, Pi.zero_apply] using congrFun hv 0
    have haC : (a : ℂ) ≠ 0 := by
      exact_mod_cast ha
    exact mul_ne_zero Complex.I_ne_zero haC hzero
  · funext i
    fin_cases i
    · simp [M, Matrix.mulVec, Fin.sum_univ_succ, smul_eq_mul]
      ring
    · simp [M, Matrix.mulVec, Fin.sum_univ_succ, smul_eq_mul]
      calc
        _ = (Complex.I * Complex.I) * ((a : ℂ) * b) := by ring
        _ = -(a : ℂ) * b := by
          rw [Complex.I_mul_I]
          ring
        _ = lam ^ 2 := hlam.symm
        _ = _ := by ring
