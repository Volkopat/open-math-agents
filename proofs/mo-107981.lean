import OMAStatements.S_mo_107981

open OMA.S_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hdisc
  dsimp only
  have hq : q ≠ 0 := by
    intro hq
    subst q
    simp at hqs
  have hs : s ≠ 0 := by
    intro hs
    subst s
    simp at hqs
  have hd : Real.sqrt (1 - 4 * p * q * s ^ 2) ^ 2 = 1 - 4 * p * q * s ^ 2 :=
    Real.sq_sqrt hdisc
  have hroot : ∀ d : ℝ, d ^ 2 = 1 - 4 * p * q * s ^ 2 →
      (1 - d) / (2 * q * s) = p * s + q * s * ((1 - d) / (2 * q * s)) ^ 2 := by
    intro d hd'
    have hid : (1 - d) ^ 2 = 2 * (1 - d) - 4 * p * q * s ^ 2 := by
      nlinarith [hd']
    have hcalc : p * s + q * s * ((1 - d) / (2 * q * s)) ^ 2 =
        (4 * p * q * s ^ 2 + (1 - d) ^ 2) / (4 * q * s) := by
      field_simp [hq, hs] <;> ring
    rw [hcalc, hid]
    field_simp [hq, hs] <;> ring
  have hdneg : (-Real.sqrt (1 - 4 * p * q * s ^ 2)) ^ 2 =
      1 - 4 * p * q * s ^ 2 := by
    nlinarith [hd]
  refine ⟨hroot _ hd, ?_, ?_⟩
  · simpa only [sub_neg_eq_add] using
      hroot (-Real.sqrt (1 - 4 * p * q * s ^ 2)) hdneg
  · have hden : 0 < 2 * q * s := by
      nlinarith
    have hrec : 0 ≤ (2 * q * s)⁻¹ := (inv_pos.mpr hden).le
    have hnum : 1 - Real.sqrt (1 - 4 * p * q * s ^ 2) ≤
        1 + Real.sqrt (1 - 4 * p * q * s ^ 2) := by
      have := Real.sqrt_nonneg (1 - 4 * p * q * s ^ 2)
      linarith
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hnum hrec
