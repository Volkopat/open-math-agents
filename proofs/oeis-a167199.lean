import OMAStatements.S_oeis_a167199
import Mathlib

namespace OMA.S_oeis_a167199

open PowerSeries

/-- Uniqueness of the solution `G : ℕ → ℚ⟦X⟧` to the continued-fraction recurrence. -/
private lemma G_unique (G₁ G₂ : ℕ → PowerSeries ℚ)
    (h0₁ : ∀ k, PowerSeries.coeff 0 (G₁ k) = 1)
    (h0₂ : ∀ k, PowerSeries.coeff 0 (G₂ k) = 1)
    (hrec₁ : ∀ k,
      ((1 + PowerSeries.X) * (PowerSeries.X * G₁ (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X)) -
        PowerSeries.X * (1 + PowerSeries.X) * G₁ (k + 1)) * (1 - G₁ k) =
      PowerSeries.X * (PowerSeries.X * G₁ (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X)))
    (hrec₂ : ∀ k,
      ((1 + PowerSeries.X) * (PowerSeries.X * G₂ (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X)) -
        PowerSeries.X * (1 + PowerSeries.X) * G₂ (k + 1)) * (1 - G₂ k) =
      PowerSeries.X * (PowerSeries.X * G₂ (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X))) :
    ∀ n k, PowerSeries.coeff n (G₁ k) = PowerSeries.coeff n (G₂ k) := by
  -- Notice the factor in front of `(1 - G k)` simplifies algebraically to `-2 * (1 + X)^2`!
  have hsimp : ∀ (G : ℕ → PowerSeries ℚ) (k : ℕ),
      ((1 + PowerSeries.X) * (PowerSeries.X * G (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X)) -
        PowerSeries.X * (1 + PowerSeries.X) * G (k + 1)) * (1 - G k) =
      -(PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X) ^ 2) * (1 - G k) := fun G k => by ring
  intro n
  induction n using Nat.strong_induction_on with
  | h N ih =>
    intro k
    by_cases hN0 : N = 0
    · subst hN0; rw [h0₁ k, h0₂ k]
    have h1 := hrec₁ k; rw [hsimp] at h1
    have h2 := hrec₂ k; rw [hsimp] at h2
    have hc1 := congrArg (PowerSeries.coeff N) h1
    have hc2 := congrArg (PowerSeries.coeff N) h2
    have hRHS : PowerSeries.coeff N (PowerSeries.X * (PowerSeries.X * G₁ (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X))) =
        PowerSeries.coeff N (PowerSeries.X * (PowerSeries.X * G₂ (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X))) := by
      rw [mul_sub, mul_sub,
          ← mul_assoc PowerSeries.X PowerSeries.X (G₁ (k + 1)),
          ← mul_assoc PowerSeries.X PowerSeries.X (G₂ (k + 1)),
          ← sq, map_sub, map_sub,
          PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs with h2N
      · rw [ih (N - 2) (by omega) (k + 1)]
      · rfl
    set D : PowerSeries ℚ := -(PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X) ^ 2)
    have hD0 : PowerSeries.coeff 0 D = -2 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [D]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a D * PowerSeries.coeff b (1 - G₁ k)),
        Finset.sum_range_succ'] at hc1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a D * PowerSeries.coeff b (1 - G₂ k)),
        Finset.sum_range_succ'] at hc2
    have hsum : ∑ j ∈ Finset.range N, PowerSeries.coeff (j + 1) D * PowerSeries.coeff (N - (j + 1)) (1 - G₁ k) =
        ∑ j ∈ Finset.range N, PowerSeries.coeff (j + 1) D * PowerSeries.coeff (N - (j + 1)) (1 - G₂ k) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      rw [map_sub, map_sub, ih (N - (j + 1)) (by omega) k]
    rw [hsum, Nat.sub_zero, hD0, map_sub, PowerSeries.coeff_one, if_neg hN0, zero_sub] at hc1
    rw [Nat.sub_zero, hD0, map_sub, PowerSeries.coeff_one, if_neg hN0, zero_sub] at hc2
    linarith

theorem main_proof :
    ∀ G : ℕ → PowerSeries ℚ,
      (∀ k, PowerSeries.coeff 0 (G k) = 1) →
      (∀ k,
        ((1 + PowerSeries.X) * (PowerSeries.X * G (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X)) -
          PowerSeries.X * (1 + PowerSeries.X) * G (k + 1)) * (1 - G k) =
        PowerSeries.X * (PowerSeries.X * G (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X))) →
      (PowerSeries.C (2 : ℚ) + PowerSeries.C (4 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) * G 0 =
        PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X) := by
  intro G hG0 hGrec
  have hG10 : G 1 = G 0 :=
    PowerSeries.ext fun n => G_unique (fun k => G (k + 1)) G (fun k => hG0 (k + 1)) hG0
      (fun k => hGrec (k + 1)) hGrec n 0
  have h0 := hGrec 0
  rw [hG10] at h0
  have hC2 : PowerSeries.C (2 : ℚ) = 2 := by rw [map_ofNat]
  have hC4 : PowerSeries.C (4 : ℚ) = 4 := by rw [map_ofNat]
  rw [hC2] at h0 ⊢
  rw [hC4]
  linear_combination h0

end OMA.S_oeis_a167199

theorem OMA.solution : type_of% @OMA.S_oeis_a167199.main :=
  OMA.S_oeis_a167199.main_proof
