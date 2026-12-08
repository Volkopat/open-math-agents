import OMAStatements.S_oeis_a162175
import Mathlib

open OMA.S_oeis_a162175

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := by
  intro n h
  rcases h with ⟨_, w, hwg, _, _, hwle⟩
  have hwpos : 0 < w := lt_of_le_of_lt (Nat.zero_le (primeGap n)) hwg
  have hgw1 : primeGap n + 1 ≤ w := Nat.succ_le_of_lt hwg
  have hww : w * w ≤ reducedPrime n := by
    have h := (Nat.le_div_iff_mul_le hwpos).mp hwle
    simpa using h
  have hsqw : (primeGap n + 1) ^ 2 ≤ w ^ 2 := by
    calc
      (primeGap n + 1) ^ 2 = (primeGap n + 1) * (primeGap n + 1) := by rw [pow_two]
      _ ≤ w * w := Nat.mul_le_mul hgw1 hgw1
      _ = w ^ 2 := by rw [pow_two]
  have hsqm : (primeGap n + 1) ^ 2 ≤ reducedPrime n := by
    calc
      (primeGap n + 1) ^ 2 ≤ w ^ 2 := hsqw
      _ = w * w := by rw [pow_two]
      _ ≤ reducedPrime n := hww
  let x : ℝ := ((primeGap n + 1 : ℕ) : ℝ)
  let s : ℝ := Real.sqrt (reducedPrime n : ℝ)
  have hsqm_real : x ^ 2 ≤ (reducedPrime n : ℝ) := by
    dsimp [x]
    exact_mod_cast hsqm
  have hs_sq : s ^ 2 = (reducedPrime n : ℝ) := by
    dsimp [s]
    exact Real.sq_sqrt (by positivity)
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact Real.sqrt_nonneg _
  have hsqrt_le : x ≤ s := by
    by_contra hnot
    have hsx : s < x := not_le.mp hnot
    have hdiff_pos : 0 < x - s := by linarith
    have hsum_pos : 0 < x + s := by linarith [hx_nonneg, hs_nonneg]
    have hprod_pos : 0 < (x - s) * (x + s) := mul_pos hdiff_pos hsum_pos
    have hprod_eq : (x - s) * (x + s) = x ^ 2 - s ^ 2 := by ring
    have hpos_diff : 0 < x ^ 2 - s ^ 2 := by
      rw [← hprod_eq]
      exact hprod_pos
    have hsq_lt : s ^ 2 < x ^ 2 := sub_pos.mp hpos_diff
    nlinarith [hsq_lt, hsqm_real, hs_sq]
  have hsqrt_le' : ((primeGap n + 1 : ℕ) : ℝ) ≤ Real.sqrt (reducedPrime n : ℝ) := by
    simpa [x, s] using hsqrt_le
  have hsqrt'' : (primeGap n : ℝ) + 1 ≤ Real.sqrt (reducedPrime n : ℝ) := by
    simpa using hsqrt_le'
  linarith
