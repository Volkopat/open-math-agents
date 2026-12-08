import OMAStatements.S_mo_307106

open OMA.S_mo_307106

theorem jk_key (U : Matrix (Fin 3) (Fin 3) ℂ) (hd : U.det ≠ 0)
    (hx : ∀ i j, star (U i j) = (U.adjugate j i) / U.det) (b : Fin 3 → ℂ) :
    (b 0 * U 0 0 * star (U 1 0) + b 1 * U 0 1 * star (U 1 1) + b 2 * U 0 2 * star (U 1 2))
      * (b 0 * U 1 0 * star (U 2 0) + b 1 * U 1 1 * star (U 2 1) + b 2 * U 1 2 * star (U 2 2))
      * (b 0 * U 2 0 * star (U 0 0) + b 1 * U 2 1 * star (U 0 1) + b 2 * U 2 2 * star (U 0 2))
    - (b 0 * U 0 0 * star (U 2 0) + b 1 * U 0 1 * star (U 2 1) + b 2 * U 0 2 * star (U 2 2))
      * (b 0 * U 1 0 * star (U 0 0) + b 1 * U 1 1 * star (U 0 1) + b 2 * U 1 2 * star (U 0 2))
      * (b 0 * U 2 0 * star (U 1 0) + b 1 * U 2 1 * star (U 1 1) + b 2 * U 2 2 * star (U 1 2))
    = ((b 0 - b 1) * (b 1 - b 2) * (b 2 - b 0))
      * (U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)
        - star (U 0 0) * star (U 1 1) * U 0 1 * U 1 0) := by
  simp only [hx]
  rw [Matrix.adjugate_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  field_simp
  rw [Matrix.det_fin_three]
  ring

theorem jk_det (a : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.det (Matrix.diagonal (fun i => (a i : ℂ)) * M - M * Matrix.diagonal (fun i => (a i : ℂ)))
      = (((a 0 - a 1) * (a 1 - a 2) * (a 2 - a 0) : ℝ) : ℂ)
        * (M 0 1 * M 1 2 * M 2 0 - M 0 2 * M 1 0 * M 2 1) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.mul_apply, Matrix.diagonal_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_307106.main := by
  intro U hU a b
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hadj : U.adjugate = U.det • star U := by
    calc U.adjugate = U.adjugate * (U * star U) := by rw [hUU, Matrix.mul_one]
      _ = (U.adjugate * U) * star U := by rw [Matrix.mul_assoc]
      _ = U.det • star U := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hd : U.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at this
    exact zero_ne_one this
  have hx : ∀ i j, star (U i j) = (U.adjugate j i) / U.det := by
    intro i j
    rw [hadj, eq_div_iff hd]
    simp [Matrix.star_apply, mul_comm]
  have key := jk_key U hd hx (fun i => (b i : ℂ))
  rw [jk_det]
  have e : ∀ i j, (U * Matrix.diagonal (fun i => (b i : ℂ)) * U.conjTranspose) i j
      = (b 0 : ℂ) * U i 0 * star (U j 0) + (b 1 : ℂ) * U i 1 * star (U j 1)
        + (b 2 : ℂ) * U i 2 * star (U j 2) := by
    intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    ring
  simp only [e]
  rw [key]
  have hz : U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)
      - star (U 0 0) * star (U 1 1) * U 0 1 * U 1 0
      = 2 * Complex.I * ((U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)).im : ℂ) := by
    have := Complex.sub_conj (U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0))
    simp only [Complex.star_def, map_mul, Complex.conj_conj] at this ⊢
    rw [this]
    push_cast
    ring
  push_cast
  rw [hz]
  ring
