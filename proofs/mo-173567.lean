import OMAStatements.S_mo_173567

open OMA.S_mo_173567

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173567.main) := by
  intro h
  obtain ⟨φ, hφ⟩ := h {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1}
    (by
      apply isOpen_lt
      · fun_prop
      · fun_prop)
    (by intro x; simp)
    (by
      intro x
      have : {t : ℝ | (x, t) ∈ {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1}}
          = Set.Ioo (-(1 / (1 + x ^ 2))) (1 / (1 + x ^ 2)) := by
        ext t
        have hp : 0 < 1 + x ^ 2 := by positivity
        simp only [Set.mem_setOf_eq, Set.mem_Ioo]
        rw [← abs_lt, lt_div_iff₀ hp]
      rw [this]
      exact Set.ordConnected_Ioo)
    (by
      rintro ⟨ε, hε, hall⟩
      set x : ℝ := max 1 (2 / ε) with hx
      have hx1 : 1 ≤ x := le_max_left _ _
      have hx2 : 2 / ε ≤ x := le_max_right _ _
      have hxe : 2 ≤ x * ε := by
        have := (div_le_iff₀ hε).1 hx2
        linarith
      have := hall x (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
      simp only [Set.mem_setOf_eq] at this
      rw [abs_of_pos (by positivity)] at this
      nlinarith [sq_nonneg x, mul_pos hε (by linarith : (0:ℝ) < x)])
  have h1 := hφ 0 (1 / 2) (by simp only [Set.mem_setOf_eq]; norm_num) (-6 / 5)
  have h2 : ((0:ℝ), 1 / 2 + (-6 / 5)) ∈ {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1} := by
    simp only [Set.mem_setOf_eq]; norm_num [abs_of_neg]
  have h3 := h1.2 h2
  simp only [Set.mem_setOf_eq] at h3
  have hp : 0 < 1 + φ 0 (1 / 2) ^ 2 := by positivity
  have : |(-6 / 5 : ℝ)| = 6 / 5 := by norm_num [abs_of_neg]
  rw [this] at h3
  nlinarith [sq_nonneg (φ 0 (1 / 2))]
