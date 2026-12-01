import FractionalPlanar.Recursion.ArcNeighborhood
import Mathlib.Tactic.Linarith

namespace FractionalPlanar.Recursion
open Set Metric

/-- "Choose disjoint vertex balls avoiding nonincident arcs." The closed balls
are disjoint, including their boundaries. -/
theorem PlanarArcDrawing.exists_vertex_balls
    {V E : Type*} [Finite V] [Finite E] {ends : E → V × V} (D : PlanarArcDrawing ends) :
    ∃ r : V → ℝ, (∀ v, 0 < r v) ∧
      (∀ v w, v ≠ w → Disjoint (closedBall (D.vertex v) (r v)) (closedBall (D.vertex w) (r w))) ∧
      ∀ v e, v ≠ (ends e).1 → v ≠ (ends e).2 →
        Disjoint (closedBall (D.vertex v) (r v)) (range (D.edge e)) := by
  classical
  choose s hs havoid using D.exists_ball_avoiding_nonincident
  have sep (v : V) : ∃ d : ℝ, 0 < d ∧ ∀ w, v ≠ w → d ≤ dist (D.vertex w) (D.vertex v) := by
    let K := D.vertex '' ({v}ᶜ : Set V)
    have hc : IsClosed K := ((Set.toFinite ({v}ᶜ : Set V)).image D.vertex).isClosed
    have hv : D.vertex v ∈ Kᶜ := by
      rintro ⟨w, hw, he⟩
      exact hw (D.vertex_injective he)
    obtain ⟨d, hd, h⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hv)
    exact ⟨d, hd, fun w hne => le_of_not_gt fun hlt =>
      h (show D.vertex w ∈ ball (D.vertex v) d from hlt) ⟨w, hne.symm, rfl⟩⟩
  choose d hd hdist using sep
  let r := fun v => min (s v) (d v) / 3
  have small (v : V) : r v < s v ∧ 3 * r v ≤ d v := by
    dsimp [r]
    constructor <;> linarith [min_le_left (s v) (d v), min_le_right (s v) (d v), hs v]
  refine ⟨r, fun v => div_pos (lt_min (hs v) (hd v)) (by norm_num), ?_, ?_⟩
  · intro v w hne
    apply closedBall_disjoint_closedBall
    have h := hdist v w hne
    rw [dist_comm] at h
    linarith [(small v).2, (small w).2, hdist w v hne.symm, hd v]
  · intro v e h₁ h₂
    exact (havoid v e h₁ h₂).mono_left (closedBall_subset_ball (small v).1)

end FractionalPlanar.Recursion
