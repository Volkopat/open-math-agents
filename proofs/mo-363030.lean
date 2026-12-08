import OMAStatements.S_mo_363030

open OMA.S_mo_363030

theorem OMA.solution : type_of% @OMA.S_mo_363030.main := by
  intro n m x _hmn hx0 hx1
  let q := m.natAbs
  have hterm (j : ℕ) :
      |(-1 : ℝ) ^ j * c n q j * x ^ (n - q - 2 * j)| ≤ c n q j := by
    have hc : 0 ≤ c n q j := by
      unfold c
      positivity
    have hxp : 0 ≤ x ^ (n - q - 2 * j) := pow_nonneg hx0 _
    have hxp1 : x ^ (n - q - 2 * j) ≤ 1 := pow_le_one₀ hx0 hx1
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg hc, abs_of_nonneg hxp]
    simpa using mul_le_mul_of_nonneg_left hxp1 hc
  have hsum :
      |∑ j ∈ Finset.range ((n - q) / 2 + 1),
        (-1 : ℝ) ^ j * c n q j * x ^ (n - q - 2 * j)| ≤
        ∑ j ∈ Finset.range ((n - q) / 2 + 1), c n q j := by
    calc
      _ ≤ ∑ j ∈ Finset.range ((n - q) / 2 + 1),
          |(-1 : ℝ) ^ j * c n q j * x ^ (n - q - 2 * j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm j
  have hsign : |(if m < 0 then (1 : ℝ) else (-1 : ℝ) ^ q)| = 1 := by
    split_ifs <;> simp
  have hfac : 0 ≤ normFactor n q * Real.sqrt ((1 - x ^ 2) ^ q) := by
    unfold normFactor
    positivity
  change |(if m < 0 then (1 : ℝ) else (-1 : ℝ) ^ q) *
      (normFactor n q * Real.sqrt ((1 - x ^ 2) ^ q)) *
        ∑ j ∈ Finset.range ((n - q) / 2 + 1),
          (-1 : ℝ) ^ j * c n q j * x ^ (n - q - 2 * j)| ≤
    normFactor n q * Real.sqrt ((1 - x ^ 2) ^ q) *
      ∑ j ∈ Finset.range ((n - q) / 2 + 1), c n q j
  rw [abs_mul, abs_mul, hsign, abs_of_nonneg hfac, one_mul]
  exact mul_le_mul_of_nonneg_left hsum hfac
