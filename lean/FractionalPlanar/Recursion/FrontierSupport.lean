import FractionalPlanar.ComponentFrontier
import FractionalPlanar.Recursion.IsolatedFrontier
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace FractionalPlanar.Recursion
open Set

/-- “Exact frontier coverage ... and incident isolated vertices”, support step.
Every frontier point belongs to an edge or is an isolated vertex assigned
uniquely to this component. This does not select a dart of an incident edge. -/
theorem frontier_edge_or_assigned_isolate {V E : Type*} [Finite V] [Finite E]
    {ends : E → V × V} (D : PlanarArcDrawing ends) {x : ℝ × ℝ} (hx : x ∈ (arcTrace D)ᶜ)
    {y : ℝ × ℝ} (hy : y ∈ frontier (connectedComponentIn (arcTrace D)ᶜ x)) :
    (∃ e, y ∈ range (D.edge e)) ∨ ∃ v, D.vertex v = y ∧
      (∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2) ∧
      ∀ z ∈ (arcTrace D)ᶜ, y ∈ frontier (connectedComponentIn (arcTrace D)ᶜ z) →
        connectedComponentIn (arcTrace D)ᶜ z = connectedComponentIn (arcTrace D)ᶜ x := by
  classical
  have closed : IsClosed (arcTrace D) :=
    (finite_range D.vertex).isClosed.union (isClosed_iUnion_of_finite fun e =>
      (isCompact_range (D.edge_embedding e).continuous).isClosed)
  by_cases edge : ∃ e, y ∈ range (D.edge e)
  · exact Or.inl edge
  obtain hv | he := frontier_component_subset_closed closed x hy
  · obtain ⟨v, rfl⟩ := hv
    have iso : ∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2 := fun e =>
      ⟨fun h => edge ⟨e, (D.vertex_incidence e v).2 (Or.inl h)⟩,
       fun h => edge ⟨e, (D.vertex_incidence e v).2 (Or.inr h)⟩⟩
    refine Or.inr ⟨v, rfl, iso, fun z hz h => ?_⟩
    exact (isolated_vertex_unique_frontier D v iso).unique ⟨⟨z,hz,rfl⟩,h⟩ ⟨⟨x,hx,rfl⟩,hy⟩
  · exact Or.inl (mem_iUnion.mp he)

end FractionalPlanar.Recursion
