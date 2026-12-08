import OMAStatements.S_mo_194176

open OMA.S_mo_194176 Matrix ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_194176.main := by
  intro n g
  classical
  set M : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ) with hM
  have hunit : IsUnit M := g.isUnit
  have hpd : (M * Mᴴ).PosDef :=
    Matrix.PosDef.mul_conjTranspose_self M (Matrix.vecMul_injective_iff_isUnit.mpr hunit)
  have hH : (M * Mᴴ).IsHermitian := hpd.isHermitian
  set Uu := hH.eigenvectorUnitary with hUu
  set U : Matrix (Fin n) (Fin n) ℂ := (Uu : Matrix (Fin n) (Fin n) ℂ) with hU
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 Uu.2
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 Uu.2
  set E : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) with hE
  have hspec : M * Mᴴ = U * E * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hpos : ∀ i, 0 < hH.eigenvalues i := fun i => hpd.eigenvalues_pos i
  set Dinv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) with hDinv
  set W : Matrix (Fin n) (Fin n) ℂ := Mᴴ * U * Dinv with hW
  have hDD : Dinv * E * Dinv = 1 := by
    rw [hDinv, hE, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have h1 : 0 < Real.sqrt (hH.eigenvalues i) := Real.sqrt_pos.mpr (hpos i)
    have h2 := Real.mul_self_sqrt (hpos i).le
    have h3 : (Real.sqrt (hH.eigenvalues i)) ≠ 0 := h1.ne'
    have : ((Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) = 1 := by
      field_simp
      nlinarith [h2]
    exact_mod_cast this
  have hWu : W ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hDs : star Dinv = Dinv := by
      rw [hDinv, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      simp
    calc star W * W = star Dinv * star U * (M * Mᴴ) * U * Dinv := by
          rw [hW, star_mul, star_mul, Matrix.star_eq_conjTranspose Mᴴ, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hDs, hspec]
          calc Dinv * star U * (U * E * star U) * U * Dinv
              = Dinv * (star U * U) * E * (star U * U) * Dinv := by
                simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [hUU, Matrix.mul_one, Matrix.mul_one]
                exact hDD
  have hUs : star U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [star_star]
    exact hUU'
  refine ⟨star U, hUs, W, hWu, fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ), ?_⟩
  calc star U * M * W = star U * (M * Mᴴ) * U * Dinv := by
        rw [hW]; simp only [Matrix.mul_assoc]
    _ = E * Dinv := by
        rw [hspec]
        calc star U * (U * E * star U) * U * Dinv
            = (star U * U) * E * (star U * U) * Dinv := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
        rw [hDinv, hE, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        have h1 : 0 < Real.sqrt (hH.eigenvalues i) := Real.sqrt_pos.mpr (hpos i)
        have h2 := Real.mul_self_sqrt (hpos i).le
        have : hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹ = Real.sqrt (hH.eigenvalues i) := by
          field_simp
          nlinarith [h2]
        exact_mod_cast this
