import Mathlib

namespace OMA.S_mo_184230

universe u v w

/-- A locally finite simple graph, represented by its vertex type and adjacency relation. -/
structure LocallyFiniteGraph where
  V : Type u
  G : SimpleGraph V
  locallyFinite : ∀ v : V, Set.Finite {w : V | G.Adj v w}

/-- Connectedness of a simple graph, expressed via reachability in the adjacency relation. -/
def GraphConnected {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ v w : V, Relation.ReflTransGen G.Adj v w

/-- The topological 1-complex of a locally finite graph. -/
structure OneComplex (Γ : LocallyFiniteGraph.{u}) where
  X : Type v
  topX : TopologicalSpace X
  connected_of_graph_connected : GraphConnected Γ.G → @ConnectedSpace X topX

/-- A Freudenthal compactification of the 1-complex of a locally finite graph. -/
structure FreudenthalCompactification (Γ : LocallyFiniteGraph.{u}) where
  oneComplex : OneComplex Γ
  Y : Type w
  topY : TopologicalSpace Y
  embed : oneComplex.X → Y
  continuous_embed : @Continuous oneComplex.X Y oneComplex.topX topY embed
  dense_embed : @Dense Y topY (Set.range embed)
  compact_space : @CompactSpace Y topY

/-- If a locally finite graph is connected as a graph, then its Freudenthal
compactification is a connected topological space. -/
theorem main :
    ∀ (Γ : LocallyFiniteGraph.{u}) (_hΓ : GraphConnected Γ.G)
      (F : FreudenthalCompactification Γ),
      @ConnectedSpace F.Y F.topY := by
  sorry

end OMA.S_mo_184230
