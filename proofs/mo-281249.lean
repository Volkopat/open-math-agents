import OMAStatements.S_mo_281249

open OMA.S_mo_281249
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_281249.main := by
  rintro ⟨E, hadd, _hsmul, hbounded⟩
  let a : ℕ → ℝ≥0 := fun n => (2 : ℝ≥0) ^ (n + 1) * (n + 1 : ℕ)
  let b : ℕ → (ℕ → ℝ≥0) := fun k n => if n = k then a k else 0
  let c : ℕ → (ℕ → ℝ≥0) := fun k n => if n = k then 0 else a n
  have hbc (k : ℕ) : b k + c k = a := by
    ext n
    by_cases h : n = k
    · subst n
      simp [b, c]
    · simp [b, c, h]
  have hbdd (k : ℕ) : ∃ C : ℝ≥0, ∀ n, b k n ≤ C := by
    refine ⟨a k, fun n => ?_⟩
    by_cases h : n = k
    · subst n
      simp [b]
    · simp [b, h]
  have htrace_single (k : ℕ) :
      trace (b k) = (2 : ℝ≥0)⁻¹ ^ (k + 1) * a k := by
    unfold trace
    rw [tsum_eq_single k]
    · simp [b]
    · intro n hn
      simp [b, hn]
  have htrace (k : ℕ) : trace (b k) = (k + 1 : ℕ) := by
    rw [htrace_single]
    have hpow :
        (2 : ℝ≥0)⁻¹ ^ (k + 1) * (2 : ℝ≥0) ^ (k + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (2 : ℝ≥0)⁻¹ ^ (k + 1) * a k =
          ((2 : ℝ≥0)⁻¹ ^ (k + 1) * (2 : ℝ≥0) ^ (k + 1)) *
            (k + 1 : ℕ) := by
        simp [a]
      _ = (k + 1 : ℕ) := by rw [hpow, one_mul]
  have hle (k : ℕ) : trace (b k) ≤ E a 0 := by
    have hEa : E a = E (b k) + E (c k) := by
      rw [← hbc k, hadd]
    calc
      trace (b k) = E (b k) 0 := by rw [hbounded (b k) (hbdd k)]
      _ ≤ E (b k) 0 + E (c k) 0 := le_add_of_nonneg_right zero_le
      _ = (E (b k) + E (c k)) 0 := rfl
      _ = E a 0 := by rw [← hEa]
  obtain ⟨k, hk⟩ := exists_nat_gt (E a 0)
  have hlarge := hle k
  rw [htrace k] at hlarge
  have hcast : (k : ℝ≥0) ≤ ((k + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_succ k
  exact (not_lt_of_ge hlarge) (hk.trans_le hcast)
