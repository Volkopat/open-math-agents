import Mathlib

/-!
# No uniform bound on E||M|| when n < d: the case n = 1, d = 2
Source: https://mathoverflow.net/questions/495492
The asker wants a bound on E||M||_op valid for every positive definite covariance C when n < d.
Here n = 1, d = 2. We write C = S * S with S = C^(1/2) positive definite, and a sample X = S G with
G standard Gaussian in R^2, so X ~ N(0, C). The empirical covariance is X X^T = U V U^T with
U = X / |X| (one column) and V = |X|^2 (a 1x1 diagonal matrix). Then
M = (U^T S U) * V^(-1) * (U^T S U) is a 1x1 matrix, so ||M||_op = M.
Claim: for EVERY positive definite C, E||M||_op = infinity. Hence no bound at all holds
uniformly in C (or even for a single C) when d = n + 1 (the case n = 1, d = 2 is the smallest).
-/

namespace OMA.S_mo_495492

open MeasureTheory ProbabilityTheory Matrix

/-- the 1x1 matrix M for one sample x = C^(1/2) g, where S = C^(1/2) -/
noncomputable def Mval (S : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  let u : Fin 2 → ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x
  let V : ℝ := x ⬝ᵥ x
  (u ⬝ᵥ (S *ᵥ u)) * V⁻¹ * (u ⬝ᵥ (S *ᵥ u))

theorem main : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef →
    ∫⁻ g, ENNReal.ofReal (Mval S (S *ᵥ g)) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) = ⊤ := by
  sorry

end OMA.S_mo_495492
