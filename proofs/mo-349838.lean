import OMAStatements.S_mo_349838

open OMA.S_mo_349838

theorem OMA.solution : type_of% @OMA.S_mo_349838.main := by
  intro θ _ _
  constructor
  · constructor
    · rintro ⟨f, _, _, _, hf⟩
      simpa using hf 0
    · intro hzero
      refine ⟨fun _ => 1, ?_, contDiff_const, ?_, ?_⟩
      · intro s
        rfl
      · intro h
        have h' : (1 : ℝ) = 0 := by
          simpa using congrFun h 0
        norm_num at h'
      · intro h
        simp only [mul_one]
        calc
          (∫ s in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos (h : ℝ) : ℂ)) =
              ∫ s in (0 : ℝ)..(2 * Real.pi),
                (Real.cos (h : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (θ s : ℂ)) := by
            apply intervalIntegral.integral_congr
            intro s _
            exact mul_comm _ _
          _ = (Real.cos (h : ℝ) : ℂ) *
              (∫ s in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (Complex.I * (θ s : ℂ))) := by
            rw [intervalIntegral.integral_const_mul]
          _ = 0 := by
            rw [hzero, mul_zero]
  · constructor
    · rintro ⟨f, _, _, _, hf⟩
      simpa using hf 0
    · intro hzero
      refine ⟨fun _ => 1, ?_, analyticOnNhd_const, ?_, ?_⟩
      · intro s
        rfl
      · intro h
        have h' : (1 : ℝ) = 0 := by
          simpa using congrFun h 0
        norm_num at h'
      · intro h
        simp only [mul_one]
        calc
          (∫ s in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos (h : ℝ) : ℂ)) =
              ∫ s in (0 : ℝ)..(2 * Real.pi),
                (Real.cos (h : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (θ s : ℂ)) := by
            apply intervalIntegral.integral_congr
            intro s _
            exact mul_comm _ _
          _ = (Real.cos (h : ℝ) : ℂ) *
              (∫ s in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (Complex.I * (θ s : ℂ))) := by
            rw [intervalIntegral.integral_const_mul]
          _ = 0 := by
            rw [hzero, mul_zero]
