import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

/-! Within the port-dependent escape radius, an exterior point escapes a square
through a side that contains the port. -/

namespace FractionalPlanar.Recursion

/-- Blueprint A3′ (`port_escape_side`): “Under the same hypotheses, the exterior
point escapes through a side that contains `p`.” The radius depends on the port
and is the guard step of `exists_port_escape_radius`, exposed as a lemma. -/
theorem port_escape_side (c p : ℝ × ℝ) (r : ℝ) (hp : p ∈ Metric.sphere c r) :
    ∃ ε > 0, ∀ q ∉ Metric.closedBall c r, dist q p < ε →
      (p.1 = c.1 + r ∧ c.1 + r < q.1) ∨ (p.1 = c.1 - r ∧ q.1 < c.1 - r) ∨
      (p.2 = c.2 + r ∧ c.2 + r < q.2) ∨ (p.2 = c.2 - r ∧ q.2 < c.2 - r) := by
  have guard (x u : ℝ) : ∃ δ > 0, ∀ y : ℝ, y - x < δ → u < y → u ≤ x := by
    by_cases h : u ≤ x
    · exact ⟨1, zero_lt_one, fun _ _ _ => h⟩
    · exact ⟨u-x, by linarith, fun _ _ _ => by linarith⟩
  obtain ⟨e, he, E⟩ := guard p.1 (c.1+r)
  obtain ⟨f, hf, F⟩ := guard (-p.1) (-c.1+r)
  obtain ⟨g, hg, G⟩ := guard p.2 (c.2+r)
  obtain ⟨k, hk, K⟩ := guard (-p.2) (-c.2+r)
  refine ⟨min (min e f) (min g k), by positivity, fun q hq hd => ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, lt_min_iff, abs_lt] at hd
  have hp' : max |p.1 - c.1| |p.2 - c.2| = r := by
    change dist p c = r at hp
    rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
  have b₁ : |p.1 - c.1| ≤ r := hp' ▸ le_max_left _ _
  have b₂ : |p.2 - c.2| ≤ r := hp' ▸ le_max_right _ _
  rw [abs_le] at b₁ b₂
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] at hq
  by_cases h₁ : c.1+r < q.1
  · exact Or.inl ⟨by linarith [E q.1 (by linarith) h₁], h₁⟩
  by_cases h₂ : q.1 < c.1 - r
  · exact Or.inr (Or.inl ⟨by linarith [F (-q.1) (by linarith) (by linarith)], h₂⟩)
  by_cases h₃ : c.2+r < q.2
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith [G q.2 (by linarith) h₃], h₃⟩))
  have h₄ : q.2 < c.2 - r := by
    by_contra h₄
    exact hq ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact Or.inr (Or.inr (Or.inr ⟨by linarith [K (-q.2) (by linarith) (by linarith)], h₄⟩))

end FractionalPlanar.Recursion
