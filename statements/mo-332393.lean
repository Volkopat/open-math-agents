import Mathlib

/-!
# Expectation of z z^H / (1 + z^H Q z) for a standard complex Gaussian vector
Source: https://mathoverflow.net/questions/332393
The asker wants a way to evaluate E[ z z^H / (1 + z^H Q z) ] for z ~ CN(0, I_N) and a fixed
matrix Q (in the natural setting where the denominator is positive, i.e. Q is positive
semidefinite Hermitian). The claim below is a closed form for every entry:
E[ z_i conj(z_j) / (1 + z^H Q z) ] = int_0^inf e^{-t} det(I + tQ)^{-1} ((I + tQ)^{-1})_{ij} dt.
The standard complex Gaussian density on C^N is pi^{-N} exp(-|z|^2) with respect to Lebesgue
measure on EuclideanSpace C (Fin N).
-/

namespace OMA.S_mo_332393

open MeasureTheory Matrix ComplexConjugate ComplexOrder

theorem main : ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin N) ℂ), Q.PosSemidef → ∀ i j : Fin N,
    ((Real.pi : ℂ) ^ N)⁻¹ *
      ∫ z : EuclideanSpace ℂ (Fin N),
        z i * conj (z j) / (1 + (star (fun k => z k) ⬝ᵥ Q.mulVec (fun k => z k))) *
          (Real.exp (-(∑ k, ‖z k‖ ^ 2)) : ℂ)
    = ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (Matrix.det (1 + (t : ℂ) • Q))⁻¹ * ((1 + (t : ℂ) • Q)⁻¹ i j) := by
  sorry

end OMA.S_mo_332393
