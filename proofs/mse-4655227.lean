import OMAStatements.S_mse_4655227

open OMA.S_mse_4655227

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hcosarc : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have harcmem : Real.arccos (1 / 3) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcospi : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hpimem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · positivity
    · nlinarith [Real.pi_pos]
  have hlower : Real.pi / 3 < Real.arccos (1 / 3) := by
    by_contra h
    have hle : Real.arccos (1 / 3) ≤ Real.pi / 3 := le_of_not_gt h
    rcases eq_or_lt_of_le hle with heq | hlt
    · have he := congrArg Real.cos heq
      rw [hcosarc, hcospi] at he
      norm_num at he
    · have hh := Real.strictAntiOn_cos harcmem hpimem hlt
      rw [hcosarc, hcospi] at hh
      norm_num at hh
  have hcosfive : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring,
      Real.cos_two_mul, Real.cos_pi_div_five]
    have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsqrt_lt : Real.sqrt 5 < 7 / 3 := by
    have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  have hcosfive_lt : Real.cos (2 * Real.pi / 5) < 1 / 3 := by
    rw [hcosfive]
    linarith
  have h5mem : 2 * Real.pi / 5 ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · positivity
    · nlinarith [Real.pi_pos]
  have hupper : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    by_contra h
    have hle : 2 * Real.pi / 5 ≤ Real.arccos (1 / 3) := le_of_not_gt h
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hcosarc] at hcosfive_lt
      exact lt_irrefl _ hcosfive_lt
    · have hh := Real.strictAntiOn_cos h5mem harcmem hlt
      rw [hcosarc] at hh
      linarith
  refine ⟨hlower, hupper, ?_⟩
  intro n hn
  rcases lt_or_ge n 6 with hnlt | hnge
  · have hnle : n ≤ 5 := by omega
    have hnle' : (n : ℝ) ≤ 5 := by exact_mod_cast hnle
    have hprod : (n : ℝ) * Real.arccos (1 / 3) ≤ 5 * Real.arccos (1 / 3) :=
      mul_le_mul_of_nonneg_right hnle' (Real.arccos_nonneg _)
    have hupper5 : 5 * Real.arccos (1 / 3) < 2 * Real.pi := by
      nlinarith
    linarith
  · have hnge' : (6 : ℝ) ≤ n := by exact_mod_cast hnge
    have hprod : 6 * Real.arccos (1 / 3) ≤ (n : ℝ) * Real.arccos (1 / 3) :=
      mul_le_mul_of_nonneg_right hnge' (Real.arccos_nonneg _)
    have hlower6 : 2 * Real.pi < 6 * Real.arccos (1 / 3) := by
      nlinarith
    linarith
