import Mathlib

/-!
# arXiv:2306.15300, Conjectures 4.1 and 4.2 (Brugidou)

Source: https://arxiv.org/abs/2306.15300 (On a particular specialization of monomial symmetric functions).

Abstract: we conjecture that the coefficients of each J_lambda are strictly positive and log-concave.
Conjecture 4.1: For any partition lambda the coefficients of J_lambda are strictly positive.
Conjecture 4.2: For any partition lambda, J_lambda is log-concave.
(Numbered Conjecture 1 and Conjecture 2 in the first arXiv version.)

Definitions of the paper. lambda is a partition of an integer n >= 1, of length l(lambda), with
n(lambda) = sum_i (i-1) lambda_i = sum_i binomial(lambda'_i, 2) (lambda' the conjugate partition, equation
(2.1)) and m(lambda)! = r_1! r_2! ... where r_i is the number of parts equal to i. The specialization is the
homomorphism on symmetric functions given by e_k -> q^binomial(k,2) / k! (equation (1.2)). Under it,
equation (3.16) reads

  m_lambda = (1-q)^(|lambda| - l(lambda)) * q^n(lambda) / ((|lambda|-1)! * m(lambda)!) * J_lambda(q),

and Corollary 3.5 proves that J_lambda is a polynomial with integer coefficients and nonzero constant term.
A polynomial a_0 + a_1 q + ... + a_N q^N is log-concave if a_j^2 >= a_(j-1) a_(j+1) for all 1 <= j <= N-1.

Formalized:
* A symmetric function of degree n is a polynomial in e_1, ..., e_n, and this polynomial is the same in
  n variables as in infinitely many. So the specialization of m_lambda is computed in n = |lambda| variables:
  m_lambda(x_1..x_n) is pulled back along the isomorphism Q[y_1..y_n] = symmetric polynomials (y_k -> e_k)
  and then y_k is sent to q^binomial(k,2) / k!. In Mathlib the variable `X i` with `i : Fin n` stands for
  e_(i+1).
* J_lambda is characterised by equation (3.16) cleared of denominators (`IsJ`); `main` asserts that such a
  polynomial exists (this part is Corollary 3.5 of the paper, a theorem) and that every such polynomial
  (there is exactly one) has strictly positive coefficients a_0, ..., a_N, N its degree, and satisfies
  a_(j+1)^2 >= a_j a_(j+2) for all j with j + 2 <= N. Coefficients are compared in the rationals.
* n(lambda) is written in its second form, with lambda'_i = the number of parts that are at least i.
-/

namespace OMA.S_arxiv_2306_15300

open Polynomial

/-- The image of the elementary symmetric function `e_k` under the specialization (1.2):
`q ^ (k choose 2) / k!`. -/
noncomputable def eSpec (k : ℕ) : ℚ[X] :=
  C (1 / (k.factorial : ℚ)) * X ^ (k.choose 2)

/-- The image of the monomial symmetric function `m_μ` under the specialization: write `m_μ`, in
`n = |μ|` variables, as a polynomial in `e_1, ..., e_n` and substitute `e_k ↦ eSpec k`. -/
noncomputable def mSpec {n : ℕ} (μ : n.Partition) : ℚ[X] :=
  MvPolynomial.aeval (fun i : Fin n => eSpec ((i : ℕ) + 1))
    ((MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm
      ⟨MvPolynomial.msymm (Fin n) ℚ μ, MvPolynomial.msymm_isSymmetric (Fin n) ℚ μ⟩)

/-- `n(μ) = ∑_{i ≥ 1} binomial(μ'_i, 2)`, where `μ'_i` is the number of parts of `μ` that are `≥ i`
(equation (2.1)). -/
def nStat {n : ℕ} (μ : n.Partition) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, ((μ.parts.filter (fun p => i ≤ p)).card).choose 2

/-- `m(μ)! = r_1! r_2! ⋯`, where `r_i` is the number of parts of `μ` equal to `i`. -/
def multFact {n : ℕ} (μ : n.Partition) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, (μ.parts.count i).factorial

/-- `J` is the polynomial `J_μ(q)` of the paper: equation (3.16) cleared of denominators,
`(|μ|-1)! * m(μ)! * m_μ = (1-q)^(|μ|-l(μ)) * q^n(μ) * J_μ(q)`. -/
def IsJ {n : ℕ} (μ : n.Partition) (J : ℚ[X]) : Prop :=
  C ((((n - 1).factorial * multFact μ : ℕ) : ℚ)) * mSpec μ
    = (1 - X) ^ (n - μ.parts.card) * X ^ nStat μ * J

/-- Conjectures 4.1 and 4.2 of arXiv:2306.15300: for every partition `μ` of every `n ≥ 1`, the polynomial
`J_μ` (which exists) has strictly positive coefficients and its coefficient sequence is log-concave. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ μ : n.Partition,
    (∃ J : ℚ[X], IsJ μ J) ∧
    ∀ J : ℚ[X], IsJ μ J →
      (∀ k : ℕ, k ≤ J.natDegree → 0 < J.coeff k) ∧
      (∀ j : ℕ, j + 2 ≤ J.natDegree → J.coeff j * J.coeff (j + 2) ≤ J.coeff (j + 1) ^ 2) := by sorry

end OMA.S_arxiv_2306_15300
