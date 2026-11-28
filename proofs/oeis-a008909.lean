import OMAStatements.S_oeis_a008909
namespace OMA.P_oeis_a008909

open OMA.S_oeis_a008909

/-- Eliminating `D1, D2, D3, D4` from `IsCF008909 G` yields the quadratic equation
`X^2 * G^2 + (1 - 2*X - X^2) * G + X = 0`. -/
private lemma cf_quad {G : PowerSeries ℚ} (hG : IsCF008909 G) :
    PowerSeries.X ^ 2 * G ^ 2 + (1 - PowerSeries.C 2 * PowerSeries.X - PowerSeries.X ^ 2) * G +
      PowerSeries.X = 0 := by
  rcases hG with ⟨_, D1, D2, D3, D4, _, _, _, _, h4, h3, h2, h1, h0⟩
  have h4' : D4 * (1 - PowerSeries.X * G) = 1 := by
    calc D4 * (1 - PowerSeries.X * G)
        = -(D4 * (PowerSeries.X * G - 1)) := by ring
      _ = -(-1) := by rw [h4]
      _ = 1 := by ring
  -- Step 1: D3 = 1 - X + X^2 * G
  have e3 : D3 = 1 - PowerSeries.X + PowerSeries.X ^ 2 * G := by
    have h := congrArg (· * (1 - PowerSeries.X * G)) h3
    calc D3 = D3 * 1 := by ring
      _ = D3 * (D4 * (1 - PowerSeries.X * G)) := by rw [h4']
      _ = D3 * D4 * (1 - PowerSeries.X * G) := by ring
      _ = (D4 - PowerSeries.X) * (1 - PowerSeries.X * G) := h
      _ = D4 * (1 - PowerSeries.X * G) - PowerSeries.X * (1 - PowerSeries.X * G) := by ring
      _ = 1 - PowerSeries.X * (1 - PowerSeries.X * G) := by rw [h4']
      _ = 1 - PowerSeries.X + PowerSeries.X ^ 2 * G := by ring
  -- Step 2: D2 * (1 - X + X^2 * G) = 1 - 2*X + X^2 * G
  have e2 : D2 * (1 - PowerSeries.X + PowerSeries.X ^ 2 * G) =
      1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G := by
    have hC2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
    rw [← e3, h2, e3, hC2]; ring
  -- Step 3: D1 * (1 - 2*X + X^2 * G) = 1 - 3*X + X^2 + X^2*(1-X)*G
  have e1 : D1 * (1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G) =
      1 - PowerSeries.C 3 * PowerSeries.X + PowerSeries.X ^ 2 +
        PowerSeries.X ^ 2 * (1 - PowerSeries.X) * G := by
    have h := congrArg (· * (1 - PowerSeries.X + PowerSeries.X ^ 2 * G)) h1
    have hC2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
    have hC3 : PowerSeries.C (3 : ℚ) = (3 : PowerSeries ℚ) := rfl
    calc D1 * (1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G)
        = D1 * (D2 * (1 - PowerSeries.X + PowerSeries.X ^ 2 * G)) := by rw [e2]
      _ = D1 * D2 * (1 - PowerSeries.X + PowerSeries.X ^ 2 * G) := by ring
      _ = (D2 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2 * G) := h
      _ = D2 * (1 - PowerSeries.X + PowerSeries.X ^ 2 * G) -
            PowerSeries.X * (1 - PowerSeries.X + PowerSeries.X ^ 2 * G) := by ring
      _ = (1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G) -
            PowerSeries.X * (1 - PowerSeries.X + PowerSeries.X ^ 2 * G) := by rw [e2]
      _ = 1 - PowerSeries.C 3 * PowerSeries.X + PowerSeries.X ^ 2 +
            PowerSeries.X ^ 2 * (1 - PowerSeries.X) * G := by rw [hC2, hC3]; ring
  -- Step 4: Multiply (1 - G) * D1 = 1 by (1 - 2*X + X^2 * G)
  have h := congrArg (· * (1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G)) h0
  have hprod : (1 - PowerSeries.X) *
      (PowerSeries.X ^ 2 * G ^ 2 + (1 - PowerSeries.C 2 * PowerSeries.X - PowerSeries.X ^ 2) * G +
        PowerSeries.X) = 0 := by
    have hC2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
    have hC3 : PowerSeries.C (3 : ℚ) = (3 : PowerSeries ℚ) := rfl
    have heq : (1 - G) * (1 - PowerSeries.C 3 * PowerSeries.X + PowerSeries.X ^ 2 +
          PowerSeries.X ^ 2 * (1 - PowerSeries.X) * G) =
        1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G := by
      calc (1 - G) * (1 - PowerSeries.C 3 * PowerSeries.X + PowerSeries.X ^ 2 +
              PowerSeries.X ^ 2 * (1 - PowerSeries.X) * G)
          = (1 - G) * (D1 * (1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G)) := by
              rw [e1]
        _ = (1 - G) * D1 * (1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G) := by ring
        _ = 1 * (1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G) := h
        _ = 1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G := one_mul _
    have hsub := sub_eq_zero.mpr heq
    have hfact : (1 - PowerSeries.X) *
          (PowerSeries.X ^ 2 * G ^ 2 + (1 - PowerSeries.C 2 * PowerSeries.X - PowerSeries.X ^ 2) * G +
            PowerSeries.X) =
        -((1 - G) * (1 - PowerSeries.C 3 * PowerSeries.X + PowerSeries.X ^ 2 +
            PowerSeries.X ^ 2 * (1 - PowerSeries.X) * G) -
          (1 - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 * G)) := by
      rw [hC2, hC3]; ring
    rw [hfact, hsub, neg_zero]
  have h1mx : IsUnit (1 - PowerSeries.X : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero]
    exact isUnit_one
  exact h1mx.mul_right_eq_zero.mp hprod

end OMA.P_oeis_a008909

theorem OMA.solution : type_of% @OMA.S_oeis_a008909.main := by
  intro G A hG hA
  have hq := OMA.P_oeis_a008909.cf_quad hG
  have hC2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
  have hC4 : PowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) := rfl
  have hA' : (PowerSeries.C 2 * PowerSeries.X ^ 2 - PowerSeries.C 2 * PowerSeries.X) * A =
      -(PowerSeries.C 2 * PowerSeries.X ^ 2) * (1 - PowerSeries.X - G) := by
    calc (PowerSeries.C 2 * PowerSeries.X ^ 2 - PowerSeries.C 2 * PowerSeries.X) * A
        = -(PowerSeries.C 2 * PowerSeries.X) * ((1 - PowerSeries.X) * A) := by rw [hC2]; ring
      _ = -(PowerSeries.C 2 * PowerSeries.X) * (PowerSeries.X * (1 - PowerSeries.X - G)) := by rw [hA]
      _ = -(PowerSeries.C 2 * PowerSeries.X ^ 2) * (1 - PowerSeries.X - G) := by ring
  rw [hA']
  have hdiff :
      (-(PowerSeries.C 2 * PowerSeries.X ^ 2) * (1 - PowerSeries.X - G) -
        (PowerSeries.C 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 2 +
          PowerSeries.C 2 * PowerSeries.X - 1)) ^ 2 -
      (PowerSeries.X ^ 4 + PowerSeries.C 2 * PowerSeries.X ^ 2 -
        PowerSeries.C 4 * PowerSeries.X + 1) =
      PowerSeries.C 4 * PowerSeries.X ^ 2 *
        (PowerSeries.X ^ 2 * G ^ 2 + (1 - PowerSeries.C 2 * PowerSeries.X - PowerSeries.X ^ 2) * G +
          PowerSeries.X) := by
    rw [hC2, hC4]; ring
  exact sub_eq_zero.mp (by rw [hdiff, hq, mul_zero])
