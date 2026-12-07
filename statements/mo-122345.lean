import Mathlib

/-!
# An $n \times n$ matrix $A$ is similar to its transpose $A^{\top}$: elementary proof?

Source: https://mathoverflow.net/questions/122345
Credit: @gabriellignelli

The question: a classical result in linear algebra is that an $n \times n$ matrix $A$ over a field
$\mathbb{F}$ is similar to its transpose $A^{\top}$. The author knows one proof via the Smith
Normal Form and asks for an elementary proof, with the requirements: do not use the structure
theorem over a PID, the Smith normal form, the Jordan canonical form or invariant factors, and
provide an explicit invertible matrix $P$ with $A = P A^{\top} P^{-1}$.

What `main` states: the theorem itself, over an arbitrary field, in the explicit form asked for
(the last requirement of the question): for every square matrix over a field there is an
invertible matrix `P` with `A = P * Aᵀ * P⁻¹`. Here `Aᵀ` is `Matrix.transpose A`, and invertibility is
`IsUnit P.det`. This is the precise mathematical content; the informal "elementary" constraints on
the proof (no SNF, no Jordan form, no invariant factors) are a requirement on the proof, not on the
statement, so they are recorded here in words but not encoded.

Conventions: the field is arbitrary (`Field 𝔽`), the matrix is square of size `n : ℕ`
(including `n = 0`, where the statement is trivial), and rows/columns are indexed by `Fin n`.
-/

namespace OMA.S_mo_122345

/-- Every square matrix over a field is similar to its transpose: there is an explicit
invertible `P` with `A = P * Aᵀ * P⁻¹`. -/
theorem main : ∀ (𝔽 : Type) (n : ℕ) [Field 𝔽] (A : Matrix (Fin n) (Fin n) 𝔽),
    ∃ P : Matrix (Fin n) (Fin n) 𝔽, IsUnit P.det ∧ A = P * Matrix.transpose A * P⁻¹ := by
  sorry

end OMA.S_mo_122345