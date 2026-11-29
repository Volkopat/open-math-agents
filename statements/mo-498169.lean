import Mathlib

/-!
MathOverflow 498169: is there a smooth complex projective curve of genus `g ≥ 2` carrying
more than `g - 1` automorphisms whose graphs are pairwise disjoint (that is, no point `P`
of the curve has `f(P) = f'(P)` for two distinct automorphisms `f, f'` of the set)?

Mathlib has no genus of an abstract curve, so the curve is sought among smooth plane curves
`C = {F = 0} ⊆ ℙ²(ℂ)`, whose genus is `(d - 1)(d - 2)/2` for degree `d` (genus–degree
formula), and the automorphisms among those induced by invertible linear maps of `ℂ³`
preserving `C`. An example of this kind answers the question in the affirmative.
-/

namespace OMA.S_mo_498169

open MvPolynomial

/-- `F` is a ternary form of degree `d` whose zero locus `C = {F = 0} ⊆ ℙ²(ℂ)` is a smooth
plane curve: the partial derivatives of `F` have no common zero `v ≠ 0` in `ℂ³` (by Euler's
identity such a common zero is exactly a singular point of `C`). -/
def IsSmoothPlaneCurve (F : MvPolynomial (Fin 3) ℂ) (d : ℕ) : Prop :=
  F.IsHomogeneous d ∧ ∀ v : Fin 3 → ℂ, v ≠ 0 → ∃ i : Fin 3, eval v (pderiv i F) ≠ 0

/-- The invertible matrix `A` induces an automorphism `[v] ↦ [A v]` of the curve `{F = 0}`. -/
def IsCurveAutomorphism (F : MvPolynomial (Fin 3) ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  IsUnit A.det ∧ ∀ v : Fin 3 → ℂ, eval (A.mulVec v) F = 0 ↔ eval v F = 0

/-- The graphs of the automorphisms induced by `A` and `B` are disjoint: no point `[v]` of the
curve `{F = 0}` satisfies `[A v] = [B v]` in `ℙ²(ℂ)`. (Two distinct matrices inducing the same
automorphism never satisfy this, so a set of such matrices counts distinct automorphisms.) -/
def DisjointGraphs (F : MvPolynomial (Fin 3) ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ v : Fin 3 → ℂ, v ≠ 0 → eval v F = 0 → ∀ c : ℂ, A.mulVec v ≠ c • B.mulVec v

/-- Yes: some smooth curve of genus `g ≥ 2` (a smooth plane curve of degree `d`, so
`2g = (d - 1)(d - 2)`) has a set of more than `g - 1` automorphisms with pairwise disjoint
graphs. -/
theorem main :
    ∃ (g d : ℕ) (F : MvPolynomial (Fin 3) ℂ) (S : Finset (Matrix (Fin 3) (Fin 3) ℂ)),
      2 ≤ g ∧ IsSmoothPlaneCurve F d ∧ (d - 1) * (d - 2) = 2 * g ∧
      (∀ A ∈ S, IsCurveAutomorphism F A) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → DisjointGraphs F A B) ∧
      g - 1 < S.card := by
  sorry

end OMA.S_mo_498169
