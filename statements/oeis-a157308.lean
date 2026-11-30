import Mathlib

namespace OMA.S_oeis_a157308

/-!
# OEIS A157308: the parity conjecture, with the entry's hypotheses

Source: https://oeis.org/A157308 (Paul D. Hanna, Mar 11 2009).

Name: G.f. A(x) satisfies the condition that both A(x) and F(x) = A(x*F(x)) = g.f. of A155585 have
zeros for every other coefficient after initial terms; g.f. of dual sequence A157309 satisfies the
same condition.
Offset: 0.   Data: 1, 1, -1, 0, 3, 0, -38, 0, 947, 0, -37394, 0, 2120190, 0, ...
Formula lines: Let F(x) = o.g.f. of A155585, then o.g.f. A(x) satisfies: A(x) = x/serreverse(x*F(x));
A(x) = F(x/A(x)); F(x) = A(x*F(x)); where A155585 is defined by e.g.f. exp(x)/cosh(x).
Example line: A155585 = [1,1,0,-2,0,16,0,-272,0,7936,0,-353792,0,...].

Conjecture (comment line, Paul D. Hanna, Mar 17 2009):
  a(m) == 1 (mod 2) iff m is a power of 2 or m=0.

Which series vanishes where.  Both A(x) and F(x) are ORDINARY generating functions (A155585 is
defined through an exponential g.f., but F is the ordinary g.f. of that sequence).  After the
initial terms 1, 1:
  A(x) = 1 + x - x^2 + 3*x^4 - 38*x^6 + ...   has zero coefficients at the ODD exponents 3, 5, 7, ...;
  F(x) = 1 + x - 2*x^3 + 16*x^5 - 272*x^7 + ... has zero coefficients at the EVEN exponents 2, 4, 6, ....
This is also what the program in the entry does: it builds F = [1, 1, 0, t, 0, t, ...] and chooses
each t so that the coefficient of the same odd exponent in A(x) = x/serreverse(x*F(x)) vanishes.

Formalized.  `IsA157308Pair A F` lists exactly these conditions, for integer power series, with
`A.subst (X * F)` the series A(x*F(x)) (a legitimate substitution, x*F(x) having zero constant term).
The conditions form a triangular system: comparing coefficients of x^n in F(x) = A(x*F(x)) gives
f(n) = a(n) + (a polynomial in a(1..n-1), f(0..n-1)), so each even n >= 2 determines a(n) and each
odd n >= 3 determines f(n): a(2) = -1, f(3) = -2, a(4) = 3, f(5) = 16, a(6) = -38, ...  Hence the
pair is unique (a remark; uniqueness is not part of the formal statement, which speaks about every
pair), it has integer coefficients, and it agrees with the data above (28 terms) and with A155585
(30 terms) as far as computed.  The statement asserts that a pair exists (so nothing here is
vacuous) and that for every pair the conjectured parity pattern holds.
The identification F = o.g.f. of A155585 is not used as a hypothesis: the other conditions already
determine the pair.
-/

/-- The defining conditions of OEIS A157308 for the pair of ordinary generating functions
`A(x) = ∑ a(n) x^n` and `F(x)`:
initial terms `a(0) = a(1) = 1` and `f(0) = f(1) = 1`;
`a(2k+1) = 0` for `k ≥ 1` (odd exponents `3, 5, 7, ...` of `A`);
`f(2k) = 0` for `k ≥ 1` (even exponents `2, 4, 6, ...` of `F`);
and `F(x) = A(x*F(x))`. -/
def IsA157308Pair (A F : PowerSeries ℤ) : Prop :=
  PowerSeries.coeff 0 A = 1 ∧
  PowerSeries.coeff 1 A = 1 ∧
  PowerSeries.coeff 0 F = 1 ∧
  PowerSeries.coeff 1 F = 1 ∧
  (∀ k : ℕ, 1 ≤ k → PowerSeries.coeff (2 * k + 1) A = 0) ∧
  (∀ k : ℕ, 1 ≤ k → PowerSeries.coeff (2 * k) F = 0) ∧
  F = A.subst (PowerSeries.X * F)

/-- OEIS A157308, conjecture of Paul D. Hanna (Mar 17 2009): `a(m) ≡ 1 (mod 2)` iff `m` is a power
of 2 or `m = 0`.  Here `a(m) = [x^m] A(x)` for the series `A` of the entry: a pair `(A, F)` with the
defining conditions exists, and for every such pair `a(m)` is odd exactly when `m = 0` or
`m = 2^k` for some `k ≥ 0`. -/
theorem main :
    (∃ A F : PowerSeries ℤ, IsA157308Pair A F) ∧
    (∀ A F : PowerSeries ℤ, IsA157308Pair A F →
      ∀ m : ℕ, PowerSeries.coeff m A % 2 = 1 ↔ (m = 0 ∨ ∃ k : ℕ, m = 2 ^ k)) := by sorry

end OMA.S_oeis_a157308
