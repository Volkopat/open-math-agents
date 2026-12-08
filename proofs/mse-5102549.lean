import OMAStatements.S_mse_5102549

open OMA.S_mse_5102549

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hperiod r hr hmin
  let f : ℝ → ℝ := fun t => rho (t + Real.pi / 2) - rho t
  have hf : Continuous f := by
    dsimp [f]
    exact (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hf_shift (t : ℝ) : f (t + Real.pi / 2) = -f t := by
    dsimp [f]
    have harg : t + Real.pi / 2 + Real.pi / 2 = t + Real.pi := by ring
    rw [harg, hperiod t]
    ring
  have hf0 : f (Real.pi / 2) = -f 0 := by
    simpa using hf_shift 0
  have hzero : ∃ t, f t = 0 := by
    rcases le_total (f 0) 0 with h | h
    · have hm : (0 : ℝ) ∈ Set.Icc (f 0) (f (Real.pi / 2)) := by
        constructor
        · exact h
        · rw [hf0]
          linarith
      rcases intermediate_value_Icc
          (show (0 : ℝ) ≤ Real.pi / 2 by positivity) hf.continuousOn hm with
        ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    · have hm : (0 : ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0) := by
        constructor
        · rw [hf0]
          linarith
        · exact h
      rcases intermediate_value_Icc'
          (show (0 : ℝ) ≤ Real.pi / 2 by positivity) hf.continuousOn hm with
        ⟨t, _, ht⟩
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hzero
  have hrho : rho (t + Real.pi / 2) = rho t := by
    dsimp [f] at ht
    linarith
  have h1 : point rho (t + Real.pi / 2) = quarterTurn (point rho t) := by
    simp [point, quarterTurn, hrho, Real.cos_add, Real.sin_add] <;> ring
  have h2 : point rho (t + Real.pi) =
      quarterTurn (point rho (t + Real.pi / 2)) := by
    simp [point, quarterTurn, hperiod, hrho, Real.cos_add, Real.sin_add] <;> ring
  have h3 : point rho (t + 3 * Real.pi / 2) =
      quarterTurn (point rho (t + Real.pi)) := by
    have harg : t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi := by ring
    rw [harg]
    simp [point, quarterTurn, hperiod, hrho, Real.cos_add, Real.sin_add] <;> ring
  refine ⟨t, h1, h2, h3, ?_⟩
  rw [h1]
  have hdist : sqDist (point rho t) (quarterTurn (point rho t)) =
      2 * (rho t) ^ 2 := by
    simp only [sqDist, quarterTurn, point]
    calc
      (rho t * Real.cos t - -(rho t * Real.sin t)) ^ 2 +
          (rho t * Real.sin t - rho t * Real.cos t) ^ 2 =
          2 * (rho t) ^ 2 * ((Real.cos t) ^ 2 + (Real.sin t) ^ 2) := by ring
      _ = 2 * (rho t) ^ 2 := by
        rw [add_comm ((Real.cos t) ^ 2) ((Real.sin t) ^ 2),
          Real.sin_sq_add_cos_sq]
        ring
  rw [hdist]
  have hmul : 0 ≤ (rho t - r) * (rho t + r) := by
    apply mul_nonneg
    · linarith [hmin t]
    · linarith [hmin t]
  nlinarith
