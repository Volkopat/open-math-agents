import OMAStatements.S_oeis_a129507
import Mathlib

namespace OMA.S_oeis_a129507

open PowerSeries

/-- Uniqueness: any two families `G₁, G₂` satisfying the CF recurrence with constant term `1` are equal. -/
private lemma G_unique (G₁ G₂ : ℕ → PowerSeries ℚ)
    (h0₁ : ∀ k, PowerSeries.coeff 0 (G₁ k) = 1)
    (h0₂ : ∀ k, PowerSeries.coeff 0 (G₂ k) = 1)
    (hrec₁ : ∀ k, (G₁ (k + 1) + PowerSeries.X ^ 2) * (G₁ k - 1) = PowerSeries.X * G₁ (k + 1))
    (hrec₂ : ∀ k, (G₂ (k + 1) + PowerSeries.X ^ 2) * (G₂ k - 1) = PowerSeries.X * G₂ (k + 1)) :
    ∀ n k, PowerSeries.coeff n (G₁ k) = PowerSeries.coeff n (G₂ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h N ih =>
    intro k
    by_cases hN0 : N = 0
    · subst hN0; rw [h0₁ k, h0₂ k]
    have h1 := congrArg (PowerSeries.coeff N) (hrec₁ k)
    have h2 := congrArg (PowerSeries.coeff N) (hrec₂ k)
    have hRHS : PowerSeries.coeff N (PowerSeries.X * G₁ (k + 1)) =
        PowerSeries.coeff N (PowerSeries.X * G₂ (k + 1)) := by
      cases N with
      | zero => exact absurd rfl hN0
      | succ M =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
          exact ih M (by omega) (k + 1)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (G₁ (k + 1) + PowerSeries.X ^ 2) * PowerSeries.coeff b (G₁ k - 1)),
        Finset.sum_range_succ'] at h1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (G₂ (k + 1) + PowerSeries.X ^ 2) * PowerSeries.coeff b (G₂ k - 1)),
        Finset.sum_range_succ'] at h2
    have hsum : ∑ j ∈ Finset.range N,
          PowerSeries.coeff (j + 1) (G₁ (k + 1) + PowerSeries.X ^ 2) * PowerSeries.coeff (N - (j + 1)) (G₁ k - 1) =
        ∑ j ∈ Finset.range N,
          PowerSeries.coeff (j + 1) (G₂ (k + 1) + PowerSeries.X ^ 2) * PowerSeries.coeff (N - (j + 1)) (G₂ k - 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hterm1 : PowerSeries.coeff (N - (j + 1)) (G₁ k - 1) = PowerSeries.coeff (N - (j + 1)) (G₂ k - 1) := by
        rw [map_sub, map_sub, ih (N - (j + 1)) (by omega) k]
      by_cases hjN1 : j + 1 < N
      · rw [map_add, map_add, ih (j + 1) hjN1 (k + 1), hterm1]
      · have hjeq : j + 1 = N := by omega
        have hsub0 : N - (j + 1) = 0 := by omega
        rw [hsub0, map_sub, map_sub, h0₁ k, h0₂ k, PowerSeries.coeff_one, if_pos rfl, sub_self, mul_zero, mul_zero]
    have hD0₁ : PowerSeries.coeff 0 (G₁ (k + 1) + PowerSeries.X ^ 2) = 1 := by
      rw [map_add, h0₁ (k + 1), PowerSeries.coeff_X_pow, if_neg (by norm_num), add_zero]
    have hD0₂ : PowerSeries.coeff 0 (G₂ (k + 1) + PowerSeries.X ^ 2) = 1 := by
      rw [map_add, h0₂ (k + 1), PowerSeries.coeff_X_pow, if_neg (by norm_num), add_zero]
    rw [hsum, Nat.sub_zero, hD0₁, one_mul, map_sub, PowerSeries.coeff_one, if_neg hN0, sub_zero] at h1
    rw [Nat.sub_zero, hD0₂, one_mul, map_sub, PowerSeries.coeff_one, if_neg hN0, sub_zero] at h2
    linarith

theorem main_proof :
    ∀ (G : ℕ → PowerSeries ℚ) (invG0 : PowerSeries ℚ),
      (∀ k, PowerSeries.coeff 0 (G k) = 1) →
      (∀ k, (G (k + 1) + PowerSeries.X ^ 2) * (G k - 1) = PowerSeries.X * G (k + 1)) →
      G 0 * invG0 = 1 →
      let A : PowerSeries ℚ := PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 2 * (1 - invG0)
      (1 + PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.C (1 / 2 : ℚ) * A) ^ 2 =
        1 + PowerSeries.C (2 : ℚ) * PowerSeries.X + PowerSeries.C (3 : ℚ) * PowerSeries.X ^ 2 -
        PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
  intro G invG0 hG0 hGrec hinv
  -- Because `G(k + 1)` satisfies the exact same recurrence as `G(k)`, `G 1 = G 0` by `G_unique`!
  have hG10 : G 1 = G 0 :=
    PowerSeries.ext fun n => G_unique (fun k => G (k + 1)) G (fun k => hG0 (k + 1)) hG0
      (fun k => hGrec (k + 1)) hGrec n 0
  have hquad : (G 0 + PowerSeries.X ^ 2) * (G 0 - 1) = PowerSeries.X * G 0 := by
    have := hGrec 0; rwa [hG10] at this
  -- Multiply `hquad` by `invG0 ^ 2` to get `1 - (1 + X - X^2) * invG0 - X^2 * invG0^2 = 0`!
  have hinv_quad : 1 - (1 + PowerSeries.X - PowerSeries.X ^ 2) * invG0 -
      PowerSeries.X ^ 2 * invG0 ^ 2 = 0 := by
    have h := congrArg (· * invG0 ^ 2) hquad
    have h1 : (G 0 + PowerSeries.X ^ 2) * (G 0 - 1) * invG0 ^ 2 =
        (1 + PowerSeries.X ^ 2 * invG0) * (1 - invG0) := by
      calc (G 0 + PowerSeries.X ^ 2) * (G 0 - 1) * invG0 ^ 2
        _ = (G 0 * invG0 + PowerSeries.X ^ 2 * invG0) * (G 0 * invG0 - invG0) := by ring
        _ = (1 + PowerSeries.X ^ 2 * invG0) * (1 - invG0) := by rw [hinv]
    have h2 : PowerSeries.X * G 0 * invG0 ^ 2 = PowerSeries.X * invG0 := by
      calc PowerSeries.X * G 0 * invG0 ^ 2
        _ = PowerSeries.X * (G 0 * invG0) * invG0 := by ring
        _ = PowerSeries.X * invG0 := by rw [hinv, mul_one]
    rw [h1, h2] at h
    linear_combination h
  dsimp only
  have hC2 : PowerSeries.C (2 : ℚ) = 2 := by rw [map_ofNat]
  have hC3 : PowerSeries.C (3 : ℚ) = 3 := by rw [map_ofNat]
  have hC4 : PowerSeries.C (4 : ℚ) = 4 := by rw [map_ofNat]
  have hChalf : PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C (4 : ℚ) = 2 := by
    rw [← map_mul, show (1 / 2 : ℚ) * 4 = 2 by norm_num, map_ofNat]
  rw [← mul_assoc, ← mul_assoc, hChalf, hC2, hC3]
  linear_combination -4 * PowerSeries.X ^ 2 * hinv_quad

end OMA.S_oeis_a129507

theorem OMA.solution : type_of% @OMA.S_oeis_a129507.main :=
  OMA.S_oeis_a129507.main_proof
