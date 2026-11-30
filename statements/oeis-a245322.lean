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

/-- Comment of Peter Bala (May 31 2022) in OEIS A245322:
It appears that for `n >= 1`, `a(2*n)` is even and `a(2*n-1)` is odd. Conjecture: Let `p` be prime. The sequence
obtained by reducing `a(n)` modulo `p` for `n >= 1` is purely periodic. If `p = 4*m + 1` the period appears to be
`p - 1`, while if `p = 4*m + 3` the period appears to be `2*(p - 1)`.

Formalization: `the period` is the least period, so the last two clauses say that `p - 1`, respectively
`2*(p - 1)`, is the least element of the set of periods. Pure periodicity is asserted for every prime `p`,
including `p = 2`; the two clauses on the value of the period concern the odd primes only, as printed. -/
theorem main :
    ∀ a : ℕ → ℤ, IsA245322 a →
      (∀ n : ℕ, 1 ≤ n → Even (a (2 * n)) ∧ Odd (a (2 * n - 1))) ∧
      (∀ p : ℕ, p.Prime →
        (∃ T : ℕ, IsPeriodMod a p T) ∧
        (p % 4 = 1 → IsLeast {T : ℕ | IsPeriodMod a p T} (p - 1)) ∧
        (p % 4 = 3 → IsLeast {T : ℕ | IsPeriodMod a p T} (2 * (p - 1)))) := by sorry

end OMA.S_oeis_a245322
