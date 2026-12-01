import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Planarity by edge arcs in the real plane. -/

namespace FractionalPlanar.Recursion

open Set

/-- An arc presentation of a planar topological graph embedding. The interval
for each edge is embedded by a continuous injective map, with precisely the
prescribed vertex incidences and common endpoints. This uses the arc-based
definition of a drawing of a graph in the plane. The equivalence with an
embedding of a quotient-space realization is not proved here. -/
structure PlanarArcDrawing {V E : Type*} (ends : E → V × V) where
  vertex : V → (ℝ × ℝ)
  edge : E → Set.Icc (0 : ℝ) 1 → (ℝ × ℝ)
  vertex_injective : Function.Injective vertex
  edge_embedding : ∀ e, Topology.IsEmbedding (edge e)
  at_zero : ∀ e, edge e ⟨0, by simp⟩ = vertex (ends e).1
  at_one : ∀ e, edge e ⟨1, by simp⟩ = vertex (ends e).2
  vertex_incidence : ∀ e v, vertex v ∈ range (edge e) ↔
    v = (ends e).1 ∨ v = (ends e).2
  edge_intersection : ∀ e d, e ≠ d → range (edge e) ∩ range (edge d) =
    ({vertex (ends e).1, vertex (ends e).2} : Set (ℝ × ℝ)) ∩
      {vertex (ends d).1, vertex (ends d).2}

/-- Planarity in the arc-based sense. The endpoint relation is precisely graph
adjacency. If several arcs represent the same unordered pair, choosing one per
pair gives a drawing of the simple graph. Equivalence with planarity defined
using a quotient-space realization is not proved here. -/
def HasPlanarArcDrawing {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (E : Type) (ends : E → V × V) (_D : PlanarArcDrawing ends),
    ∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ e, ends e = (u, v) ∨ ends e = (v, u)

end FractionalPlanar.Recursion
