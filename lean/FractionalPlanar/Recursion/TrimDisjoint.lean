import FractionalPlanar.PlanarArcDrawing
import Mathlib.Topology.UnitInterval

namespace FractionalPlanar.Recursion
open Set

/-- "Distinct ports and disjoint retained interiors." Entire trimmed closed
intervals on distinct arcs are disjoint whenever both cuts are internal. -/
theorem PlanarArcDrawing.trimmed_images_disjoint
    {V E : Type*} {ends : E → V × V} (D : PlanarArcDrawing ends) {e d : E} (hne : e ≠ d)
    {a b c k : unitInterval} (ha : 0 < a) (hb : b < 1) :
    Disjoint (D.edge e '' Icc a b) (D.edge d '' Icc c k) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t, ht, rfl⟩ ⟨u, _, hu⟩
  have h : D.edge e t ∈ range (D.edge e) ∩ range (D.edge d) :=
    ⟨⟨t, rfl⟩, ⟨u, hu⟩⟩
  rw [D.edge_intersection e d hne] at h
  have hend : D.edge e t = D.vertex (ends e).1 ∨ D.edge e t = D.vertex (ends e).2 := h.1
  rcases hend with h₀ | h₁
  · have he := (D.edge_embedding e).injective (h₀.trans (D.at_zero e).symm)
    exact (ha.trans_le ht.1).ne' he
  · have he := (D.edge_embedding e).injective (h₁.trans (D.at_one e).symm)
    exact (ht.2.trans_lt hb).ne he

end FractionalPlanar.Recursion
