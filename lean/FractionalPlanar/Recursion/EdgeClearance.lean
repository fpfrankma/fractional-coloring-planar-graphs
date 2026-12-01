import FractionalPlanar.Recursion.PerimeterTrace
import Mathlib.Topology.MetricSpace.Thickening

namespace FractionalPlanar.Recursion
open Set Metric

/-- “Compatible side transport along retained arcs.” Clearance step: around
a compact part of one edge avoiding the vertices, the full trace coincides
with that edge throughout a uniformly thick closed neighborhood. -/
theorem compact_edge_clearance {V E : Type*} [Finite V] [Finite E] {ends : E → V × V}
    (D : PlanarArcDrawing ends) (e : E) {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (sub : K ⊆ range (D.edge e)) (avoid : Disjoint K (range D.vertex)) :
    ∃ δ > 0, ∀ x ∈ cthickening δ K, x ∈ arcTrace D ↔ x ∈ range (D.edge e) := by
  let obstacles := range D.vertex ∪ ⋃ f : {f : E // e ≠ f}, range (D.edge f.val)
  have closed : IsClosed obstacles :=
    (Set.finite_range D.vertex).isClosed.union (isClosed_iUnion_of_finite fun f =>
      (isCompact_range (D.edge_embedding f.val).continuous).isClosed)
  have free : K ⊆ obstaclesᶜ := by
    intro x hx bad
    rcases bad with hv | he
    · exact disjoint_left.mp avoid hx hv
    · obtain ⟨f,hf⟩ := mem_iUnion.mp he
      have both := D.edge_intersection e f.val f.property
      have hit := both ▸ (show x ∈ range (D.edge e) ∩ range (D.edge f.val) from ⟨sub hx,hf⟩)
      rcases hit.1 with h | h
      · exact disjoint_left.mp avoid hx ⟨_,h.symm⟩
      · exact disjoint_left.mp avoid hx ⟨_,(mem_singleton_iff.mp h).symm⟩
  obtain ⟨δ,pos,hδ⟩ := hc.exists_cthickening_subset_open closed.isOpen_compl free
  refine ⟨δ,pos,fun x hx => ⟨?_,fun he => Or.inr (mem_iUnion.mpr ⟨e,he⟩)⟩⟩
  rintro (hv | he)
  · exact (hδ hx (Or.inl hv)).elim
  · obtain ⟨f,hf⟩ := mem_iUnion.mp he
    by_cases eq : e = f
    · exact eq ▸ hf
    · exact (hδ hx (Or.inr (mem_iUnion.mpr ⟨⟨f,eq⟩,hf⟩))).elim

end FractionalPlanar.Recursion
