import FractionalPlanar.PlanarArcDrawing
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace FractionalPlanar.Recursion

open Set

/-- "Choose all squares small enough to miss every nonincident arc":
at each vertex one positive radius excludes every such arc in the drawing. -/
theorem PlanarArcDrawing.exists_ball_avoiding_nonincident
    {V E : Type*} [Finite E] {ends : E → V × V} (D : PlanarArcDrawing ends) (v : V) :
    ∃ r : ℝ, 0 < r ∧ ∀ e, v ≠ (ends e).1 → v ≠ (ends e).2 →
      Disjoint (Metric.ball (D.vertex v) r) (range (D.edge e)) := by
  classical
  let I := {e : E // v ≠ (ends e).1 ∧ v ≠ (ends e).2}
  let K := ⋃ e : I, range (D.edge e.val)
  have hclosed : IsClosed K := isClosed_iUnion_of_finite fun e : I =>
    (isCompact_range (D.edge_embedding e.val).continuous).isClosed
  have hv : D.vertex v ∈ Kᶜ := by
    intro h
    obtain ⟨e, he⟩ := mem_iUnion.mp h
    exact ((D.vertex_incidence e.val v).mp he).elim e.property.1 e.property.2
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hv)
  refine ⟨r, hr, fun e h₁ h₂ => Set.disjoint_left.mpr fun x hx he => ?_⟩
  exact hsub hx (mem_iUnion.mpr ⟨(⟨e, h₁, h₂⟩ : I), he⟩)

end FractionalPlanar.Recursion
