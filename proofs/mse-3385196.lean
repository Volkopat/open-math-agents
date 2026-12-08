import OMAStatements.S_mse_3385196

open OMA.S_mse_3385196

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k heq
  have hs : (0 : ℚ) < S := by exact_mod_cast hS
  have hd : (0 : ℚ) < 2 * S + 1 := by positivity
  have hval : (S : ℚ) / similarity 1 (2 * S) =
      2 * S - 1 + 1 / (2 * S + 1) := by
    simp only [similarity, Nat.gcd_one_left, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp
    <;> ring
  have hpos : (0 : ℚ) < 1 / (2 * S + 1) := one_div_pos.mpr hd
  have hlt : (1 : ℚ) / (2 * S + 1) < 1 := (div_lt_one hd).mpr (by linarith)
  rw [heq] at hval
  have hlow : (2 * S : ℕ) ≤ k := by
    have : (2 * S : ℚ) < (k : ℚ) + 1 := by linarith
    have : 2 * S < k + 1 := by exact_mod_cast this
    omega
  have hhigh : k < 2 * S := by
    have : (k : ℚ) < 2 * S := by linarith
    exact_mod_cast this
  omega
