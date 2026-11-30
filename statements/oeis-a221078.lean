import Mathlib

namespace OMA.S_oeis_a221078

/-- The formal power series `tan(x) = sin(x) / cos(x)` over `ℚ` (`cos` has constant term `1`, so it is invertible). -/
noncomputable def tanSeries : PowerSeries ℚ :=
  PowerSeries.sin ℚ * (PowerSeries.cos ℚ)⁻¹

/-- OEIS A221078 (https://oeis.org/A221078), offset 0: e.g.f. `Sum_{n>=0} tan(n*x)^n`.

`egfCoeff n` is the coefficient of `x^n` in the formal power series `Sum_{m>=0} tan(m*x)^m` over `ℚ`.
Here `tan(m*x)` is `PowerSeries.rescale m tanSeries`. For `m >= 1` the series `tan(m*x)^m` starts at `x^m`, so only
the terms with `m <= n` contribute to the coefficient of `x^n`; the term `m = 0` is the constant `1`. -/
noncomputable def egfCoeff (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1),
    PowerSeries.coeff n ((PowerSeries.rescale (m : ℚ) tanSeries) ^ m)

/-- `a` is the sequence A221078: `a(n) = n! * [x^n] Sum_{m>=0} tan(m*x)^m`
(the integer sequence `1, 1, 8, 164, 6400, 404176, ...`). -/
def IsA221078 (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (a n : ℚ) = (n.factorial : ℚ) * egfCoeff n

/-- `T` is a period of the sequence `a(n) mod p`, `n >= 1`: `T >= 1` and `a(n + T) == a(n) (mod p)` for all `n >= 1`.
The sequence `a(n) mod p`, `n >= 1`, is purely periodic exactly when such a `T` exists. -/
def IsPeriodMod (a : ℕ → ℤ) (p T : ℕ) : Prop :=
  0 < T ∧ ∀ n : ℕ, 1 ≤ n → a (n + T) ≡ a n [ZMOD p]

/-- Corrected form of the comment of Peter Bala (Jun 01 2022) in OEIS A221078, which reads:
Conjecture: Let `p` be prime. The sequence obtained by reducing `a(n)` modulo `p` for `n >= 1` is purely periodic.
If `p = 4*m + 1` the period appears to be `p - 1`, while if `p = 4*m + 3` the period appears to be `2*(p - 1)`.

Correction: the printed claim fails for `p = 2` (`a(1) = 1` and `a(n)` is even for all `n >= 2`, so `a(n) mod 2` is
not purely periodic). This statement is the printed claim restricted to the odd primes `p`, every one of which is
of the form `4*m + 1` or `4*m + 3`.
`The period` is the least period, so the last two clauses say that `p - 1`, respectively `2*(p - 1)`, is the least
element of the set of periods. -/
theorem main :
    ∀ a : ℕ → ℤ, IsA221078 a →
      ∀ p : ℕ, p.Prime → p ≠ 2 →
        (∃ T : ℕ, IsPeriodMod a p T) ∧
        (p % 4 = 1 → IsLeast {T : ℕ | IsPeriodMod a p T} (p - 1)) ∧
        (p % 4 = 3 → IsLeast {T : ℕ | IsPeriodMod a p T} (2 * (p - 1))) := by sorry

end OMA.S_oeis_a221078
