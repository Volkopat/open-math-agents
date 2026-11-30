import Mathlib

namespace OMA.S_oeis_a189809

/-!
# OEIS A189809: the recurrence half of Colin Barker's conjectures, as printed

Source: https://oeis.org/A189809 (R. H. Hardin, Apr 28 2011).

Name: Number of right triangles on an (n+1) X 5 grid.   Offset: 1.
Data: a(1), a(2), ... = 46, 158, 342, 596, 926, 1308, 1754, 2250, 2794, 3390, 4026, 4702, 5426, ...

Formula lines of the entry:
  Conjectures from Colin Barker, May 03 2018: (Start)
  G.f.: 2*x*(23 + 10*x + 3*x^2 - x^3 + 3*x^4 - 12*x^5 + 6*x^6 - 7*x^7 - x^8 + 2*x^9 - 6*x^10
        + 4*x^12 - 4*x^13 + 2*x^16 - 2*x^17) / (1 - x)^3.
  a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n>11.
  (End)

THIS FILE STATES ONLY THE SECOND OF THE TWO CONJECTURES (the recurrence), with the printed range
n > 11.  It is FALSE as printed: a(13) = 5426, while 3*a(12) - 3*a(11) + a(10)
= 3*4702 - 3*4026 + 3390 = 5418.  (Within n > 11 the recurrence fails exactly at n = 13, 14, 17, 18;
it holds for all n > 18, which is also what the conjectured g.f., whose numerator has degree 18,
implies.)  The accompanying file proves the negation.

Formalized: the grid is the set of points (i, j) with 0 <= i <= 4 and 0 <= j <= n; a right triangle
is a set of three grid points, not on a line, with a right angle at one of them (legs in any
direction, not only along the grid lines).  The recurrence is written in the integers, so the
subtraction is the ordinary one; for n > 11 the indices n-1, n-2, n-3 are at least 9.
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

/-- OEIS A189809, second conjecture of Colin Barker (May 03 2018), as printed:
`a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3)` for `n > 11`.  FALSE as printed (it fails at `n = 13`). -/
theorem main :
    ∀ n : ℕ, 11 < n →
      (A189809 n : ℤ) =
        3 * (A189809 (n - 1) : ℤ) - 3 * (A189809 (n - 2) : ℤ) + (A189809 (n - 3) : ℤ) := by sorry

end OMA.S_oeis_a189809
