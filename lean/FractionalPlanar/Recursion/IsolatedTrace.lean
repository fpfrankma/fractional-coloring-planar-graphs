import FractionalPlanar.Recursion.PerimeterTrace
import FractionalPlanar.Recursion.VertexBalls

namespace FractionalPlanar.Recursion
open Set Metric

/-- “Treat ... isolated vertices explicitly.” At a vertex incident to no edge,
some closed square meets the full drawing exactly at the vertex. -/
theorem isolated_vertex_trace {V E : Type*} [Finite V] [Finite E] {ends : E → V × V}
    (D : PlanarArcDrawing ends) (v : V)
    (iso : ∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2) :
    ∃ r > 0, arcTrace D ∩ closedBall (D.vertex v) r = {D.vertex v} := by
  obtain ⟨r,pos,sep,avoid⟩ := D.exists_vertex_balls
  refine ⟨r v,pos v,Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx,hb⟩
    rcases hx with ⟨w,rfl⟩ | he
    · by_cases eq : v = w
      · simp [eq]
      · exact (disjoint_left.mp (sep v w eq) hb (mem_closedBall_self (pos w).le)).elim
    · obtain ⟨e,he⟩ := mem_iUnion.mp he
      exact (disjoint_left.mp (avoid v e (iso e).1 (iso e).2) hb he).elim
  · rintro x (rfl : x = D.vertex v)
    exact ⟨Or.inl ⟨v,rfl⟩,mem_closedBall_self (pos v).le⟩

end FractionalPlanar.Recursion
