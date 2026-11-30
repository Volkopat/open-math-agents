import Mathlib

/-!
# OEIS A365847, conjecture: the generating function is `B^4`, `B` the generating function of A260332

Source: https://oeis.org/A365847 and https://oeis.org/A260332 (OEIS Foundation, CC BY-SA 4.0).

A365847 (offset 0), name: Expansion of `(1/x) * Series_Reversion( x*(1-x)^4/(1+x)^4 )`.
Formula line of A365847: Conjecture: g.f.: `B^4`, where `B` is the g.f. of A260332.

A260332 (offset 0, `a(0) = 1`), name: Labelings of `n` diamond-shaped posets with 4 vertices per diamond
where the labels follow the poset relations whose associated reading permutation avoids 231 in the
classical sense. Comment of A260332: a diamond-shaped poset with 4 vertices is a poset on four elements
with `e_1 < e_2`, `e_1 < e_3`, `e_2 < e_4`, `e_3 < e_4` and no order relation between `e_2` and `e_3`; the
associated permutation is obtained by reading the labels of each poset by levels left to right, starting
with the least element. In the reference of A260332 (Paukner, Pepin, Riehl, Wieser, Pattern Avoidance in
Task-Precedence Posets, arXiv:1511.00080) the `4n` vertices receive the labels `1, ..., 4n`, each once, and
the diamonds are read one after the other.

Formalized:
* A260332 is defined by its combinatorial definition, not by any formula or functional equation.
  Vertex `(k, i) : Fin n × Fin 4` is vertex `e_(i+1)` of diamond number `k`. A labelling is a bijection
  from the vertices to `Fin (4 * n)`, that is, labels `0, ..., 4n - 1` instead of `1, ..., 4n` (only the
  order of the labels matters). The reading order is diamond by diamond and `e_1, e_2, e_3, e_4` inside a
  diamond. For `n = 0` there is exactly one (empty) labelling, in agreement with `a(0) = 1`.
* The generating function `A` of A365847 is described by the equation that defines the series reversion:
  `x * A` is the reversion of `f(x) = x*(1-x)^4/(1+x)^4` when `f(x * A) = x`, which, the series
  `1 + x * A` being invertible, is `(x*A) * (1 - x*A)^4 = x * (1 + x*A)^4`. Exactly one power series
  over the rationals satisfies this equation, so the statement is about that series.
-/

namespace OMA.S_oeis_a365847

/-- Reading order of the vertices of `n` diamonds: diamond by diamond, and inside a diamond the least
element `0`, then the two middle elements `1`, `2`, then the greatest element `3`. -/
def Before {n : ℕ} (p q : Fin n × Fin 4) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- The labels follow the poset relations of every diamond:
`e_1 < e_2`, `e_1 < e_3`, `e_2 < e_4`, `e_3 < e_4`. -/
def FollowsDiamonds {n : ℕ} (f : Fin n × Fin 4 ≃ Fin (4 * n)) : Prop :=
  ∀ k : Fin n, f (k, 0) < f (k, 1) ∧ f (k, 0) < f (k, 2) ∧ f (k, 1) < f (k, 3) ∧ f (k, 2) < f (k, 3)

/-- The associated reading permutation avoids the classical pattern 231: there are no three vertices
`p`, `q`, `r`, read in this order, whose labels satisfy `f r < f p < f q`. -/
def Avoids231 {n : ℕ} (f : Fin n × Fin 4 ≃ Fin (4 * n)) : Prop :=
  ∀ p q r : Fin n × Fin 4, Before p q → Before q r → ¬ (f r < f p ∧ f p < f q)

/-- OEIS A260332: the number of labelings of `n` diamond-shaped posets with 4 vertices per diamond where
the labels follow the poset relations and the associated reading permutation avoids 231. -/
noncomputable def A260332 (n : ℕ) : ℕ :=
  Nat.card {f : Fin n × Fin 4 ≃ Fin (4 * n) // FollowsDiamonds f ∧ Avoids231 f}

/-- Conjecture in OEIS A365847: the generating function `A` of A365847, that is, `(1/x)` times the series
reversion of `x*(1-x)^4/(1+x)^4`, equals `B^4`, where `B` is the generating function of A260332. -/
theorem main :
    ∀ A : PowerSeries ℚ,
      (PowerSeries.X * A) * (1 - PowerSeries.X * A) ^ 4 =
        PowerSeries.X * (1 + PowerSeries.X * A) ^ 4 →
      A = (PowerSeries.mk fun n => (A260332 n : ℚ)) ^ 4 := by sorry

end OMA.S_oeis_a365847
