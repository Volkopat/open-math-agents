import OMAStatements.S_oeis_a220555

namespace OMA.P_oeis_a220555

open Matrix OMA.S_oeis_a220555

private def D1_mod11 : Matrix (Fin 2) (Fin 2) (ZMod 11) :=
  !![(0 : ZMod 11), 1; 1, 1]

private def W_int : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(0 : ℤ), -1; 1, 5]

private def W_mod11 : Matrix (Fin 2) (Fin 2) (ZMod 11) :=
  !![(0 : ZMod 11), 10; 1, 5]

private lemma danzerBase_two_mod11 :
    matMod 11 (danzerMatrix 2 1) = D1_mod11 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMod, danzerMatrix, chebSMat, danzerBase, D1_mod11]

private lemma matMod_W_eq :
    matMod 11 W_int = W_mod11 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [matMod, W_int, W_mod11]; try decide)

private lemma D1_mod11_pow_10 : D1_mod11 ^ 10 = 1 := by
  have h2 : D1_mod11 ^ 2 = !![(1 : ZMod 11), 1; 1, 2] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [D1_mod11, Matrix.mul_apply]; try decide)
  have h4 : D1_mod11 ^ 4 = !![(2 : ZMod 11), 3; 3, 5] := by
    have hp : D1_mod11 ^ 4 = D1_mod11 ^ 2 * D1_mod11 ^ 2 := by rw [← pow_add]
    rw [hp, h2]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply]; try decide)
  have h8 : D1_mod11 ^ 8 = !![(2 : ZMod 11), 10; 10, 1] := by
    have hp : D1_mod11 ^ 8 = D1_mod11 ^ 4 * D1_mod11 ^ 4 := by rw [← pow_add]
    rw [hp, h4]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply]; try decide)
  have hp : D1_mod11 ^ 10 = D1_mod11 ^ 8 * D1_mod11 ^ 2 := by rw [← pow_add]
  rw [hp, h8, h2]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply]; try decide)

private lemma orderOf_D1_mod11_le_10 : orderOf D1_mod11 ≤ 10 :=
  orderOf_le_of_pow_eq_one (by norm_num) D1_mod11_pow_10

private lemma a220555_one_11 : a220555 1 11 ≤ 10 := by
  unfold a220555
  rw [Finset.sup_le_iff]
  intro N _
  fin_cases N
  dsimp only
  have h1 : matMod 11 (danzerMatrix 1 0) = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [matMod, danzerMatrix, chebSMat]
  rw [h1, orderOf_one]
  norm_num

private lemma a220555_two_11 : a220555 2 11 ≤ 10 := by
  unfold a220555
  rw [Finset.sup_le_iff]
  intro N _
  fin_cases N
  · dsimp only
    have h1 : matMod 11 (danzerMatrix 2 0) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matMod, danzerMatrix, chebSMat]
    rw [h1, orderOf_one]
    norm_num
  · dsimp only
    rw [danzerBase_two_mod11]
    exact orderOf_D1_mod11_le_10

private lemma W_mod11_pow_2 : W_mod11 ^ 2 = !![(10 : ZMod 11), 6; 5, 2] := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    (simp [W_mod11, Matrix.mul_apply]; try decide)

private lemma W_mod11_pow_4 : W_mod11 ^ 4 = !![(9 : ZMod 11), 6; 5, 1] := by
  have hp : W_mod11 ^ 4 = W_mod11 ^ 2 * W_mod11 ^ 2 := by rw [← pow_add]
  rw [hp, W_mod11_pow_2]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply]; try decide)

private lemma W_mod11_pow_6 : W_mod11 ^ 6 = !![(10 : ZMod 11), 0; 0, 10] := by
  have hp : W_mod11 ^ 6 = W_mod11 ^ 4 * W_mod11 ^ 2 := by rw [← pow_add]
  rw [hp, W_mod11_pow_4, W_mod11_pow_2]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply]; try decide)

private lemma W_mod11_pow_12 : W_mod11 ^ 12 = 1 := by
  have hp : W_mod11 ^ 12 = W_mod11 ^ 6 * W_mod11 ^ 6 := by rw [← pow_add]
  rw [hp, W_mod11_pow_6]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply]; try decide)

private lemma W_mod11_pow_6_ne_one : W_mod11 ^ 6 ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 11) => M 0 0) h
  rw [W_mod11_pow_6] at h00
  simp at h00
  exact absurd h00 (by decide)

private lemma W_mod11_pow_4_ne_one : W_mod11 ^ 4 ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 11) => M 0 0) h
  rw [W_mod11_pow_4] at h00
  simp at h00
  exact absurd h00 (by decide)

private lemma orderOf_W_mod11 : orderOf W_mod11 = 12 := by
  have hdvd : orderOf W_mod11 ∣ 12 := orderOf_dvd_of_pow_eq_one W_mod11_pow_12
  have hpos : 0 < orderOf W_mod11 :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega)
  have hnot6 : ¬ (orderOf W_mod11 ∣ 6) := fun hd =>
    W_mod11_pow_6_ne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hnot4 : ¬ (orderOf W_mod11 ∣ 4) := fun hd =>
    W_mod11_pow_4_ne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hle : orderOf W_mod11 ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : orderOf W_mod11
  all_goals omega

private theorem main_disproof : ¬ (type_of% @OMA.S_oeis_a220555.main) := by
  intro hmain
  have hord : orderOf (matMod 11 W_int) = 12 := by
    rw [matMod_W_eq]; exact orderOf_W_mod11
  have hpos : 0 < orderOf (matMod 11 W_int) := by rw [hord]; norm_num
  obtain ⟨r, hr1, hr2, hle⟩ := hmain 2 11 (by norm_num) (by norm_num) W_int hpos
  rw [hord] at hle
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl
  · have := a220555_one_11; omega
  · have := a220555_two_11; omega

end OMA.P_oeis_a220555

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a220555.main) :=
  OMA.P_oeis_a220555.main_disproof

