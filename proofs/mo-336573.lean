import OMAStatements.S_mo_336573

open OMA.S_mo_336573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336573.main) := by
  intro H
  obtain ⟨a, b, hab⟩ := H 1 1 (by norm_num) (by norm_num) 1
  norm_num [topQuotient, Finset.sum_range_succ] at hab
  have hab' : h = h ^ 2 * a + k ^ 2 * b := by
    linear_combination hab
  have hX : (Polynomial.X : Polynomial ℤ) =
      Polynomial.X ^ 2 * Polynomial.eval 0 a := by
    simpa [h, k] using
      congrArg (Polynomial.eval (0 : Polynomial ℤ)) hab'
  have hX0 : (Polynomial.X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
  have hunit : (1 : Polynomial ℤ) =
      Polynomial.X * Polynomial.eval 0 a := by
    apply mul_left_cancel₀ hX0
    calc
      (Polynomial.X : Polynomial ℤ) * 1 = Polynomial.X := by ring
      _ = Polynomial.X ^ 2 * Polynomial.eval 0 a := hX
      _ = Polynomial.X * (Polynomial.X * Polynomial.eval 0 a) := by ring
  have hzero := congrArg (Polynomial.eval (0 : ℤ)) hunit
  norm_num at hzero
