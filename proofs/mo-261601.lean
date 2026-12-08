import OMAStatements.S_mo_261601

open OMA.S_mo_261601

theorem OMA.solution : type_of% @OMA.S_mo_261601.main := by
  intro τ hτ
  dsimp only
  intro η
  have hc : star τ - τ ≠ 0 := by
    intro h
    have h2 : star τ = τ := sub_eq_zero.mp h
    have him := congrArg Complex.im h2
    simp at him
    linarith
  have hvec :
      (star τ - τ)⁻¹ • (wedge (z₁ τ) (z₁ (star τ)) +
        wedge (z₂ τ) (z₂ (star τ)) - wedge (z₁ τ) (z₂ (star τ)) -
        wedge (z₂ τ) (z₁ (star τ))) = ![1, 0, -1, 1, 0, 1] := by
    have hw :
        wedge (z₁ τ) (z₁ (star τ)) + wedge (z₂ τ) (z₂ (star τ)) -
          wedge (z₁ τ) (z₂ (star τ)) - wedge (z₂ τ) (z₁ (star τ)) =
            (star τ - τ) • (![1, 0, -1, 1, 0, 1] : Two) := by
      ext i
      fin_cases i <;>
        simp [wedge, z₁, z₂, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [hw, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hvec]
  simp [pair, diagIntegral] <;> ring
