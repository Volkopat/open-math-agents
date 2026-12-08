import OMAStatements.S_mo_381308

open OMA.S_mo_381308

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  intro n m hnm
  have hle :
      ((⌊(n : ℝ) + Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ) + 1 ≤
        (m : ℝ) + Real.sqrt (m : ℝ) := by
    have hfloor_le :
        ((⌊(n : ℝ) + Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ) ≤
          (n : ℝ) + Real.sqrt (n : ℝ) := by
      exact Nat.floor_le (by positivity)
    have hn1_nat : n + 1 ≤ m := Nat.succ_le_of_lt hnm
    have hn1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast hn1_nat
    have hnm_real : (n : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_lt hnm
    have hsqrtle : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt hnm_real
    nlinarith
  have hfloor_succ :
      ⌊(n : ℝ) + Real.sqrt (n : ℝ)⌋₊ + 1 ≤
        ⌊(m : ℝ) + Real.sqrt (m : ℝ)⌋₊ := by
    apply Nat.le_floor
    simpa [Nat.cast_add, Nat.cast_one] using hle
  exact Nat.lt_of_succ_le hfloor_succ
