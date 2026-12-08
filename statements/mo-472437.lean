import Mathlib

/-!
# Lower bound for the sigmoid fit of a poset preference matrix
Source: https://mathoverflow.net/questions/472437

The asker has a finite poset `X` and a preference matrix `P` (`P i j = 1 - P j i`, `P i i = 1/2`,
`P i j < 1/2` exactly when `i ≤ j` for `i ≠ j`, and `P i j = 1/2` exactly for incomparable pairs). With the
sigmoid `f x = 1/(1+exp(-x))` he considers `g a = ∑ i j, |f (a i - a j) - P i j|` and asks for a good
lower bound on `g`, believing it is positive.

Claim proved: whenever the poset has a pair `i < j` and a third element `k` incomparable with both (so
incomparability is not transitive), and every strict relation has a gap `P i j ≤ 1/2 - δ` (`δ > 0`), then
`g a ≥ δ / 16` for every real vector `a`. The bound is uniform in `a` and linear in the gap `δ`.
(For posets without such a pattern, e.g. a two-element chain with a sigmoid-consistent `P`, the infimum
of `g` is `0`, so some hypothesis of this kind is needed.)
-/

namespace OMA.S_mo_472437

theorem main : ∀ (X : Type) [Fintype X] [PartialOrder X] (P : X → X → ℝ),
    (∀ i j, P i j = 1 - P j i) →
    (∀ i, P i i = 1 / 2) →
    (∀ i j, i ≠ j → (i ≤ j ↔ P i j < 1 / 2)) →
    (∀ i j, i ≠ j → ((¬ i ≤ j ∧ ¬ j ≤ i) ↔ P i j = 1 / 2)) →
    (∃ i j k : X, i < j ∧ (¬ i ≤ k ∧ ¬ k ≤ i) ∧ (¬ j ≤ k ∧ ¬ k ≤ j)) →
    ∀ δ : ℝ, 0 < δ → (∀ i j : X, i < j → P i j ≤ 1 / 2 - δ) →
    ∀ a : X → ℝ,
      δ / 16 ≤ ∑ i, ∑ j, |1 / (1 + Real.exp (-(a i - a j))) - P i j| := by
  sorry

end OMA.S_mo_472437
