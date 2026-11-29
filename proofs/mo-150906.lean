import OMAStatements.S_mo_150906

theorem OMA.solution : type_of% @OMA.S_mo_150906.main := by
  classical
  refine ⟨1, by norm_num, ?_⟩
  intro N G _hG
  have hcard (σ : Equiv.Perm (Fin N)) :
      OMA.S_mo_150906.localMaximaCard G σ ≤ N := by
    calc
      OMA.S_mo_150906.localMaximaCard G σ =
          (OMA.S_mo_150906.localMaximaValues G σ).card := rfl
      _ ≤ (Finset.univ : Finset (Fin N)).card := by
        unfold OMA.S_mo_150906.localMaximaValues
        exact Finset.card_image_le
      _ = N := by simp
  have hsum :
      (∑ σ : Equiv.Perm (Fin N),
        (OMA.S_mo_150906.localMaximaCard G σ : ℝ)) ≤
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (N : ℝ) := by
    calc
      (∑ σ : Equiv.Perm (Fin N),
        (OMA.S_mo_150906.localMaximaCard G σ : ℝ)) ≤
          ∑ _σ : Equiv.Perm (Fin N), (N : ℝ) := by
            apply Finset.sum_le_sum
            intro σ _hσ
            exact_mod_cast hcard σ
      _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (N : ℝ) := by
        simp [nsmul_eq_mul]
  have hden_nat : 0 < Fintype.card (Equiv.Perm (Fin N)) :=
    Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  have hden : 0 < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast hden_nat
  unfold OMA.S_mo_150906.expectedLocalMaxima
  apply (div_le_iff₀ hden).2
  calc
    (∑ σ : Equiv.Perm (Fin N),
      (OMA.S_mo_150906.localMaximaCard G σ : ℝ)) ≤
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (N : ℝ) := hsum
    _ = 1 * (N : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by ring
