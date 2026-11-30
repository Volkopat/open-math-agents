import Mathlib

namespace OMA.S_oeis_a361047

/-!
# OEIS A361047: the conjecture exactly as printed, in the entry's own indexing

Source: https://oeis.org/A361047 (Paul D. Hanna, Mar 03 2023).

Name: Expansion of g.f. A(x) satisfying A(x) = Series_Reversion(x - x^3*A'(x)^2).
Offset: 1.  Formula line: G.f. A(x) = Sum_{n>=1} a(n)*x^(2*n-1).
Data: a(1), a(2), ... = 1, 1, 9, 159, 4051, 131688, ...

Printed conjecture (comment line of the entry):
  a(n) == 1 (mod 3) iff n = (3^k - 1)/2 for k >= 0, otherwise a(n) == 0 (mod 3).

This file states that sentence literally, with `a(n) = [x^(2*n-1)] A(x)` for `n ≥ 1` as the entry
defines it.  Read this way the sentence is false (a(2) = 1 is 1 mod 3, and 2 is not of the form
(3^k - 1)/2), and the accompanying file proves the negation.  The evidently intended claim, with the
terms counted from 0, is the separate index-corrected statement.
-/

/-- Formal derivative of a power series: the coefficient of `x^m` in `A'(x)` is
`(m + 1) * [x^(m+1)] A(x)`. -/
noncomputable def derivPS (A : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => ((m + 1 : ℕ) : ℤ) * A.coeff (m + 1)

/-- Formal substitution `F(G(x))`, used only for `G` with zero constant term, where
`[x^n] F(G(x)) = ∑_{m=0}^{n} ([x^m] F) * [x^n] G^m` (the terms with `m > n` vanish). -/
noncomputable def compPS (F G : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), F.coeff m * (G ^ m).coeff n

/-- The defining equation of the entry, `A(x) = Series_Reversion(x - x^3*A'(x)^2)`, that is
`A(x - x^3*A'(x)^2) = x` with `A(x) = x + ...`. -/
def SatisfiesA361047 (A : PowerSeries ℤ) : Prop :=
  A.coeff 0 = 0 ∧
  A.coeff 1 = 1 ∧
  compPS A (PowerSeries.X - PowerSeries.X ^ 3 * (derivPS A) ^ 2) = PowerSeries.X

/-- The term `a(n)` of the entry in the entry's own indexing (offset 1):
`a(n) = [x^(2*n-1)] A(x)` for `n ≥ 1`.  (The value at `n = 0` is not a term of the sequence and
is never used below.) -/
noncomputable def a361047 (A : PowerSeries ℤ) (n : ℕ) : ℤ := A.coeff (2 * n - 1)

/-- OEIS A361047, the conjecture as printed, read with the entry's offset 1: for every series `A`
with `A(x - x^3*A'(x)^2) = x` and every `n ≥ 1`, `a(n) ≡ 1 (mod 3)` iff `n = (3^k - 1)/2` for some
`k ≥ 0`, and otherwise `a(n) ≡ 0 (mod 3)`.  FALSE as printed (it fails at `n = 2`); a series `A`
satisfying the equation does exist, so the failure is not a vacuous one. -/
theorem main :
    ∀ A : PowerSeries ℤ, SatisfiesA361047 A →
      ∀ n : ℕ, 1 ≤ n →
        (a361047 A n % 3 = 1 ↔ ∃ k : ℕ, n = (3 ^ k - 1) / 2) ∧
        ((¬ ∃ k : ℕ, n = (3 ^ k - 1) / 2) → a361047 A n % 3 = 0) := by sorry

end OMA.S_oeis_a361047
