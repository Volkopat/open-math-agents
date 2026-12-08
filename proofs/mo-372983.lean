import OMAStatements.S_mo_372983

open OMA.S_mo_372983

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372983.main) := by
  intro h
  have hc :
      crystalWord [((0 : Color), false), ((1 : Color), false), ((0 : Color), true)] = none := by
    decide
  have hz :
      lieWord [((0 : Color), false), ((1 : Color), false), ((0 : Color), true)] = 0 :=
    h _ hc
  have hcoord :
      (lieWord [((0 : Color), false), ((1 : Color), false), ((0 : Color), true)])
        (0 : Ix) (1 : Ix) = (0 : ℚ) := by
    rw [hz]
    simp
  have hval :
      (lieWord [((0 : Color), false), ((1 : Color), false), ((0 : Color), true)])
        (0 : Ix) (1 : Ix) = (-1 : ℚ) := by
    have hstep :
        lieWord [((0 : Color), false), ((1 : Color), false), ((0 : Color), true)] =
          lieStep ((0 : Color), true)
            (lieStep ((1 : Color), false)
              (lieStep ((0 : Color), false) (unitMat 0 2))) := rfl
    rw [hstep]
    simp [lieStep, unitMat, Matrix.mul_apply, Matrix.sub_apply,
      Fin.sum_univ_three, Fin.castSucc, Fin.succ] <;> norm_num
  rw [hval] at hcoord
  have hne : (-1 : ℚ) ≠ 0 := by norm_num
  exact hne hcoord
