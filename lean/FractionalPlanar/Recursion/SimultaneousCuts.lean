import FractionalPlanar.Recursion.ArcTrim
import FractionalPlanar.Recursion.VertexBalls
import FractionalPlanar.Recursion.TrimDisjoint

namespace FractionalPlanar.Recursion
open Set Metric

/-- Simultaneous last exits and first subsequent entries for the closed
vertex squares, including separation of the surviving closed subarcs. -/
structure SquareCuts {V E : Type*} {ends : E → V × V} (D : PlanarArcDrawing ends)
    (r : V → ℝ) (a b : E → unitInterval) : Prop where
  positive : ∀ v, 0 < r v
  separated : ∀ v w, v ≠ w → Disjoint (closedBall (D.vertex v) (r v))
    (closedBall (D.vertex w) (r w))
  nonincident : ∀ v e, v ≠ (ends e).1 → v ≠ (ends e).2 →
    Disjoint (closedBall (D.vertex v) (r v)) (range (D.edge e))
  internal : ∀ e, 0 < a e ∧ a e < b e ∧ b e < 1
  source : ∀ e, dist (D.edge e (a e)) (D.vertex (ends e).1) = r (ends e).1
  target : ∀ e, dist (D.edge e (b e)) (D.vertex (ends e).2) = r (ends e).2
  lastExit : ∀ e, IsGreatest {t | D.edge e t ∈ closedBall (D.vertex (ends e).1)
    (r (ends e).1)} (a e)
  firstEntry : ∀ e, IsLeast {t | a e ≤ t ∧ D.edge e t ∈ closedBall
    (D.vertex (ends e).2) (r (ends e).2)} (b e)
  outside : ∀ e v t, t ∈ Ioo (a e) (b e) → D.edge e t ∉ closedBall (D.vertex v) (r v)
  disjoint : ∀ e f, e ≠ f → Disjoint (D.edge e '' Icc (a e) (b e))
    (D.edge f '' Icc (a f) (b f))

/-- “Trim each arc at its last source exit and first subsequent target entry.”
One radius per vertex and one pair of cuts per edge work simultaneously. -/
theorem PlanarArcDrawing.exists_squareCuts {V E : Type*} [Finite V] [Finite E]
    {ends : E → V × V} (D : PlanarArcDrawing ends) : ∃ r a b, SquareCuts D r a b := by
  classical
  obtain ⟨r, hr, sep, avoid⟩ := D.exists_vertex_balls
  have ne (e : E) : (ends e).1 ≠ (ends e).2 := by
    intro h
    have eq := (D.at_zero e).trans ((congrArg D.vertex h).trans (D.at_one e).symm)
    exact (zero_ne_one : (0 : ℝ) ≠ 1)
      (congrArg Subtype.val ((D.edge_embedding e).injective eq))
  choose a b ha hab hb src tgt last first using fun e =>
    D.exists_trim e (hr _) (hr _) (sep _ _ (ne e))
  refine ⟨r, a, b, hr, sep, avoid, fun e => ⟨ha e, hab e, hb e⟩, src, tgt, last,
    first, ?_, fun e f h => D.trimmed_images_disjoint h (ha e) (hb e)⟩
  intro e v t ht hx
  by_cases hs : v = (ends e).1
  · subst v
    exact ht.1.not_ge ((last e).2 hx)
  by_cases hd : v = (ends e).2
  · subst v
    exact ht.2.not_ge ((first e).2 ⟨ht.1.le, hx⟩)
  exact Set.disjoint_left.mp (avoid v e hs hd) hx ⟨t, rfl⟩

end FractionalPlanar.Recursion
