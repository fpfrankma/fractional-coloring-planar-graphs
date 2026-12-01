import FractionalPlanar.Recursion.IsolatedTrace
import FractionalPlanar.PuncturedPlaneBall

namespace FractionalPlanar.Recursion
open Set Metric

/-- “Treat ... isolated vertices explicitly.” An isolated vertex lies on the
frontier of exactly one complementary component, even in a disconnected drawing. -/
theorem isolated_vertex_unique_frontier {V E : Type*} [Finite V] [Finite E]
    {ends : E → V × V} (D : PlanarArcDrawing ends) (v : V)
    (iso : ∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2) :
    ∃! U : Set (ℝ × ℝ), (∃ x ∈ (arcTrace D)ᶜ, U = connectedComponentIn (arcTrace D)ᶜ x) ∧
      D.vertex v ∈ frontier U := by
  obtain ⟨r, hr, cut⟩ := isolated_vertex_trace D v iso
  let c := D.vertex v
  let P := ball c r ∩ ({c}ᶜ : Set (ℝ × ℝ))
  let F := (arcTrace D)ᶜ
  have sub : P ⊆ F := by
    intro y hy h
    exact hy.2 (cut ▸ (show y ∈ arcTrace D ∩ closedBall c r from ⟨h, ball_subset_closedBall hy.1⟩))
  have conn : IsConnected P := punctured_plane_ball_connected c hr
  obtain ⟨x,hx⟩ := conn.nonempty
  have pin := conn.isPreconnected.subset_connectedComponentIn hx sub
  have hc : c ∈ closure P := isOpen_ball.inter_closure
    ⟨mem_ball_self hr, (dense_compl_singleton c) c⟩
  have out : c ∉ F := fun h => h (Or.inl ⟨v,rfl⟩)
  refine ⟨connectedComponentIn F x, ⟨⟨x,sub hx,rfl⟩,closure_mono pin hc,?_⟩,?_⟩
  · exact fun h => out (connectedComponentIn_subset _ _ (interior_subset h))
  · rintro U ⟨⟨y,hy,rfl⟩,hf⟩
    obtain ⟨z,hz,distz⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hf) r hr
    have hzF := connectedComponentIn_subset _ _ hz
    have hzP : z ∈ P := ⟨by simpa [mem_ball,dist_comm] using distz,
      fun eq => out ((show z = c from eq) ▸ hzF)⟩
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq (pin hzP)).symm

end FractionalPlanar.Recursion
