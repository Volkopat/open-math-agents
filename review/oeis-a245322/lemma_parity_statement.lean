import Mathlib

namespace OMA.S_oeis_a245322

/-- OEIS A245322 (https://oeis.org/A245322), offset 0: expansion of e.g.f. `Sum_{n>=0} sin(n*x)^n`.

`egfCoeff n` is the coefficient of `x^n` in the formal power series `Sum_{m>=0} sin(m*x)^m` over `ℚ`.
Here `sin(m*x)` is `PowerSeries.rescale m (PowerSeries.sin ℚ)`. For `m >= 1` the series `sin(m*x)^m` starts at
`x^m`, so only the terms with `m <= n` contribute to the coefficient of `x^n`; the term `m = 0` is the constant `1`. -/
noncomputable def egfCoeff (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1),
    PowerSeries.coeff n ((PowerSeries.rescale (m : ℚ) (PowerSeries.sin ℚ)) ^ m)

/-- `a` is the sequence A245322: `a(n) = n! * [x^n] Sum_{m>=0} sin(m*x)^m`
(the integer sequence `1, 1, 8, 161, 6016, 360421, ...`). -/
def IsA245322 (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (a n : ℚ) = (n.factorial : ℚ) * egfCoeff n

/-- `T` is a period of the sequence `a(n) mod p`, `n >= 1`: `T >= 1` and `a(n + T) == a(n) (mod p)` for all `n >= 1`.
The sequence `a(n) mod p`, `n >= 1`, is purely periodic exactly when such a `T` exists. -/
def IsPeriodMod (a : ℕ → ℤ) (p T : ℕ) : Prop :=
  0 < T ∧ ∀ n : ℕ, 1 ≤ n → a (n + T) ≡ a n [ZMOD p]

/-- LEMMA (a part of the corrected statement, not the whole claim).
(1) An integer sequence with the e.g.f. `Sum_{n>=0} sin(n*x)^n` exists, so the hypothesis `IsA245322 a` of the
corrected statement is satisfiable.
(2) Its first terms are those of the OEIS entry: `1, 1, 8, 161, 6016, 360421`.
(3) The first sentence of the comment of Peter Bala (May 31 2022) in OEIS A245322:
for `n >= 1`, `a(2*n)` is even and `a(2*n-1)` is odd.
(4) The case `p = 2` of the second sentence: `a(n) mod 2`, `n >= 1`, is purely periodic.
Nothing is asserted here about the odd primes. -/
theorem main :
    (∃ a : ℕ → ℤ, IsA245322 a) ∧
    ∀ a : ℕ → ℤ, IsA245322 a →
      (a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 8 ∧ a 3 = 161 ∧ a 4 = 6016 ∧ a 5 = 360421) ∧
      (∀ n : ℕ, 1 ≤ n → Even (a (2 * n)) ∧ Odd (a (2 * n - 1))) ∧
      (∃ T : ℕ, IsPeriodMod a 2 T) := by sorry

end OMA.S_oeis_a245322
