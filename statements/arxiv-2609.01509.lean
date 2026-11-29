import Mathlib

namespace OMA.S_arxiv_2609_01509

/-- The open `ν`-neighborhood of a set, expressed as a union of open balls. -/
def openNeighborhood {X : Type*} [PseudoMetricSpace X] (ν : ℝ) (S : Set X) : Set X :=
  {x | ∃ y ∈ S, dist x y < ν}

/-- A compact set whose image is contained in its interior. -/
def IsAttractingBlock {X : Type*} [TopologicalSpace X] (f : X → X) (N : Set X) : Prop :=
  IsCompact N ∧ f '' N ⊆ interior N

/-- The tolerance of a set, as an extended nonnegative supremum of admissible radii. -/
noncomputable def tolerance {Z : Type*} [PseudoMetricSpace Z] (g : Z → Z) (N : Set Z) : ENNReal :=
  sSup (ENNReal.ofReal '' {ν : ℝ | 0 < ν ∧ openNeighborhood ν (g '' N) ⊆ N})

/-- The local semiconjugacy residual over the preimage of `N`. -/
noncomputable def residual {X Z : Type*} [PseudoMetricSpace Z]
    (f : X → X) (g : Z → Z) (E : X → Z) (N : Set Z) : ENNReal :=
  ⨆ x : E ⁻¹' N, ENNReal.ofReal (dist (g (E x.1)) (E (f x.1)))

theorem main :
    ∀ {X Z : Type*} [MetricSpace X] [MetricSpace Z]
      [CompactSpace X] [CompactSpace Z]
      (f : X → X) (g : Z → Z) (E : X → Z)
      (hf : Continuous f) (hg : Continuous g) (hE : Continuous E)
      (N : Set Z) (hN : IsAttractingBlock g N)
      (hres : residual f g E N < tolerance g N),
      IsAttractingBlock f (E ⁻¹' N) := by sorry

end OMA.S_arxiv_2609_01509
