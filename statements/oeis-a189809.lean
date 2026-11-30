import Mathlib

namespace OMA.S_oeis_a189809

/-!
# OEIS A189809: the generating-function half of Colin Barker's conjectures

Source: https://oeis.org/A189809 (R. H. Hardin, Apr 28 2011).

Name: Number of right triangles on an (n+1) X 5 grid.   Offset: 1.
Data: a(1), a(2), ... = 46, 158, 342, 596, 926, 1308, 1754, 2250, 2794, 3390, 4026, 4702, 5426, ...

Formula lines of the entry:
  Conjectures from Colin Barker, May 03 2018: (Start)
  G.f.: 2*x*(23 + 10*x + 3*x^2 - x^3 + 3*x^4 - 12*x^5 + 6*x^6 - 7*x^7 - x^8 + 2*x^9 - 6*x^10
        + 4*x^12 - 4*x^13 + 2*x^16 - 2*x^17) / (1 - x)^3.
  a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n>11.
  (End)

THIS FILE STATES ONLY THE FIRST OF THE TWO CONJECTURES (the g.f.), which is true.  The second one
(the recurrence for n > 11) is false as printed: it fails at n = 13, 14, 17, 18.  The whole block and
the recurrence are stated separately.

Formalized: the grid is the set of points (i, j) with 0 <= i <= 4 and 0 <= j <= n; a right triangle
is a set of three grid points, not on a line, with a right angle at one of them (legs in any
direction, not only along the grid lines).  The g.f. of a sequence of offset 1 is
sum_{n>=1} a(n) x^n; the quotient by (1 - x)^3 is cleared by multiplying.
-/

/-- Three lattice points form a nondegenerate right triangle: they are not collinear and the
angle at one of them is right (zero dot product of the two sides at that vertex). -/
def IsRightTriple (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) ≠ (q.2 - p.2) * (r.1 - p.1) ∧
  ((q.1 - p.1) * (r.1 - p.1) + (q.2 - p.2) * (r.2 - p.2) = 0 ∨
   (p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2) = 0 ∨
   (p.1 - r.1) * (q.1 - r.1) + (p.2 - r.2) * (q.2 - r.2) = 0)

/-- A set `S` of points of the `5 × (n + 1)` grid is the vertex set of a right triangle. -/
def IsRightSet {n : ℕ} (S : Finset (Fin 5 × Fin (n + 1))) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
    S = {p, q, r} ∧
    IsRightTriple (p.1.1, p.2.1) (q.1.1, q.2.1) (r.1.1, r.2.1)

open Classical in
/-- OEIS A189809: `a(n)` = number of right triangles on an `(n + 1) × 5` grid, counted as
3-element sets of grid points.  (`a(1) = 46`, `a(2) = 158`; the value at `n = 0`, a single row of
5 points, is `0` and is not a term of the sequence.) -/
noncomputable def A189809 (n : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin 5 × Fin (n + 1))).powersetCard 3).filter IsRightSet).card

/-- OEIS A189809, first conjecture of Colin Barker (May 03 2018), the g.f. alone:
`∑_{n≥1} a(n) x^n = 2*x*(23 + 10*x + 3*x^2 - x^3 + 3*x^4 - 12*x^5 + 6*x^6 - 7*x^7 - x^8 + 2*x^9
- 6*x^10 + 4*x^12 - 4*x^13 + 2*x^16 - 2*x^17) / (1 - x)^3`, written with the denominator cleared.
The second conjecture of the same block (the recurrence for `n > 11`) is NOT part of this
statement; it is false as printed. -/
theorem main :
    (1 - PowerSeries.X) ^ 3 *
      PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (A189809 n : ℤ)) =
      2 * PowerSeries.X *
        (23 + 10 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 +
          3 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 5 + 6 * PowerSeries.X ^ 6 -
          7 * PowerSeries.X ^ 7 - PowerSeries.X ^ 8 + 2 * PowerSeries.X ^ 9 -
          6 * PowerSeries.X ^ 10 + 4 * PowerSeries.X ^ 12 - 4 * PowerSeries.X ^ 13 +
          2 * PowerSeries.X ^ 16 - 2 * PowerSeries.X ^ 17) := by sorry

end OMA.S_oeis_a189809
