import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

/-! Every port has a positive port-dependent escape radius. Within it the segment to any exterior point meets the closed square only at the port. -/

namespace FractionalPlanar.Recursion

/-- A port has a neighborhood in which an exterior endpoint escapes through
a supporting side containing the port. The neighborhood depends on the port. -/
theorem exists_port_escape_radius (c p : ℝ × ℝ) (r : ℝ)
    (hp : p ∈ Metric.sphere c r) :
    ∃ ε > 0, ∀ q ∉ Metric.closedBall c r, dist q p < ε →
      segment ℝ p q ∩ Metric.closedBall c r = {p} := by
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
  have escape (x y u a b : ℝ) (h : u ≤ x) (h' : u < y) (ha : 0 ≤ a)
      (hb : 0 < b) (hab : a+b=1) : u < a*x+b*y := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h), mul_pos hb (sub_pos.mpr h'),
      congrArg (· * u) hab]
  apply Set.Subset.antisymm
  · rintro z ⟨⟨a,b,ha,hb,hab,rfl⟩, hz⟩
    rcases hb.eq_or_lt with h | h
    · simp [← h, show a = 1 by linarith]
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff,
      abs_le, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hz hq
    push Not at hq
    exfalso
    by_cases h₁ : c.1+r < q.1
    · have := escape _ _ _ a b (E _ (by grind) h₁) h₁ ha h hab
      linarith
    by_cases h₂ : -c.1+r < -q.1
    · have := escape _ _ _ a b (F _ (by grind) h₂) h₂ ha h hab
      linarith
    by_cases h₃ : c.2+r < q.2
    · have := escape _ _ _ a b (G _ (by grind) h₃) h₃ ha h hab
      linarith
    have h₄ : -c.2+r < -q.2 := by grind
    have := escape _ _ _ a b (K _ (by grind) h₄) h₄ ha h hab
    linarith
  · exact Set.singleton_subset_iff.mpr ⟨left_mem_segment ℝ p q, Metric.sphere_subset_closedBall hp⟩

end FractionalPlanar.Recursion
