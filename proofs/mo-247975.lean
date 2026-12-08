import OMAStatements.S_mo_247975

theorem OMA.solution : type_of% @OMA.S_mo_247975.main := by
  intro Φ h₁ h₂ hc₁ hc₂ H
  have h01 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hne : h₁ 0 ≠ h₁ 1 := by
    intro h
    have e0 := H 0 h01 1 h11
    have e1 := H 1 h11 1 h11
    rw [h] at e0
    rw [← e1] at e0
    norm_num at e0
  set a := h₁ 0 with ha
  set b := h₁ 1 with hb
  set c := (a + b) / 2 with hc
  have hr : 0 < |b - a| / 2 := by
    have : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    positivity
  have hcont2 := hc₂ 0 h01
  rw [Metric.continuousWithinAt_iff] at hcont2
  obtain ⟨δ, hδ, hδ2⟩ := hcont2 (|b - a| / 2) hr
  set ε := min (δ / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ∈ Set.Icc (0:ℝ) 1 := ⟨hε0.le, min_le_right _ _⟩
  have hεd : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd := hδ2 hε1 hεd
  rw [Real.dist_eq] at hd
  have hIcc : Set.uIcc a b ⊆ h₁ '' Set.Icc 0 1 := by
    have := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) (f := h₁)
      (by rw [Set.uIcc_of_le zero_le_one]; exact hc₁)
    rw [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at this
    exact this
  have hcmem : c ∈ Set.uIcc a b := by
    rw [Set.mem_uIcc]
    rcases le_total a b with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨x₀, hx₀, hx₀c⟩ := hIcc hcmem
  have hx₀pos : 0 < x₀ := by
    rcases hx₀.1.eq_or_lt with h | h
    · exfalso
      rw [← h] at hx₀c
      have : a = c := hx₀c
      apply hne
      rw [hc] at this
      linarith
    · exact h
  have hmem : c + (h₂ ε - h₂ 0) ∈ Set.uIcc a b := by
    rw [Set.mem_uIcc]
    rw [abs_lt] at hd
    rcases le_total a b with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hd
      left; constructor <;> linarith [hd.1, hd.2]
    · rw [abs_of_nonpos (by linarith : b - a ≤ 0)] at hd
      right; constructor <;> linarith [hd.1, hd.2]
  obtain ⟨x', hx', hx'c⟩ := hIcc hmem
  have e1 := H x₀ hx₀ ε hε1
  have e2 := H x' hx' 0 h01
  have hsum : h₁ x₀ + h₂ ε = h₁ x' + h₂ 0 := by
    rw [hx₀c, hx'c]; ring
  rw [← hsum, ← e1] at e2
  have : 0 < x₀ * ε := mul_pos hx₀pos hε0
  linarith [e2, mul_zero x']
