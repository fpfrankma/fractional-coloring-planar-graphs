import FractionalPlanar.GraphFractionalColoring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Ordinary coloring bounds for the fractional chromatic number. -/

namespace FractionalPlanar.FractionalColoring

/-- A proper coloring is a multicoloring of demand one. -/
theorem graphNumber_le_of_colorable {V : Type} {G : SimpleGraph V} {k : ℕ}
    (h : G.Colorable k) : graphNumber G ≤ (k : ℝ) := by
  obtain ⟨c⟩ := h
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨a, b, _, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  · refine ⟨k, 1, Nat.one_pos, ⟨fun v => {c v}, by simp, ?_⟩, by simp⟩
    intro u v huv
    simpa using c.valid huv

end FractionalPlanar.FractionalColoring
