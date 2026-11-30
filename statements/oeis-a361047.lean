import Mathlib

namespace OMA.S_oeis_a361047

/-!
# OEIS A361047 (index-corrected form of the conjecture)

Source: https://oeis.org/A361047 (Paul D. Hanna, Mar 03 2023).

Name: Expansion of g.f. A(x) satisfying A(x) = Series_Reversion(x - x^3*A'(x)^2).
Offset: 1.  Formula line: G.f. A(x) = Sum_{n>=1} a(n)*x^(2*n-1).
Data: a(1), a(2), ... = 1, 1, 9, 159, 4051, 131688, ...

Printed conjecture (comment line of the entry):
  a(n) == 1 (mod 3) iff n = (3^k - 1)/2 for k >= 0, otherwise a(n) == 0 (mod 3).

INDEX CONVENTION, DISCLOSED.  The entry indexes the terms from n = 1, with a(n) the coefficient of
x^(2*n-1).  Read with that indexing, the printed conjecture is FALSE: a(2) = 1 == 1 (mod 3) although
2 is not of the form (3^k - 1)/2, and a(4) = 159 == 0 (mod 3) although 4 = (3^2 - 1)/2.
The printed formula (3^k - 1)/2, k >= 0, whose first value is 0, fits the terms indexed from 0,
that is b(m) = a(m + 1) = coefficient of x^(2*m+1).  The statement below is that reading:
  b(m) == 1 (mod 3) iff m = (3^k - 1)/2 for some k >= 0, otherwise b(m) == 0 (mod 3).
In the entry's own indexing this says: a(n) == 1 (mod 3) iff n = (3^k + 1)/2 for some k >= 0
(n = 1, 2, 5, 14, 41, ...), otherwise a(n) == 0 (mod 3); equivalently, the coefficient of x^j in
A(x), j odd, is 1 mod 3 when j is a power of 3 and 0 mod 3 otherwise.
This is therefore a correction of the printed text, not the printed text itself.  The printed text,
read literally with offset 1, is stated and disproved separately.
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

/-- OEIS A361047, conjecture of Paul D. Hanna, with the index corrected (see the header).
A series `A` with `A(x - x^3*A'(x)^2) = x` exists, and for every such `A` and every `m ≥ 0`
the term `a(m + 1) = [x^(2*m+1)] A(x)` (the entry's terms counted from 0) satisfies:
`a(m + 1) ≡ 1 (mod 3)` iff `m = (3^k - 1)/2` for some `k ≥ 0`, and otherwise
`a(m + 1) ≡ 0 (mod 3)`.
The printed conjecture has `a(n)` and `n` where this has `a(m + 1)` and `m`. -/
theorem main :
    (∃ A : PowerSeries ℤ, SatisfiesA361047 A) ∧
    (∀ A : PowerSeries ℤ, SatisfiesA361047 A →
      ∀ m : ℕ,
        (a361047 A (m + 1) % 3 = 1 ↔ ∃ k : ℕ, m = (3 ^ k - 1) / 2) ∧
        ((¬ ∃ k : ℕ, m = (3 ^ k - 1) / 2) → a361047 A (m + 1) % 3 = 0)) := by sorry

end OMA.S_oeis_a361047
