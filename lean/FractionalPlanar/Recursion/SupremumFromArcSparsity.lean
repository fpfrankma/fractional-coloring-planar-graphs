import FractionalPlanar.GreedyColoring
import FractionalPlanar.PlanarArcInduce
import FractionalPlanar.Recursion.SupremumFromColoring

/-! Reduction of the real supremum bounds to planar arc sparsity. -/

namespace FractionalPlanar.Recursion

/-- The strict average-degree bound needed from planar topology.
A universal proof for the arc predicate is needed to discharge this premise. -/
def PlanarArcSparsity : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    HasPlanarArcDrawing G → 2 * G.edgeSet.ncard < 6 * Fintype.card V

/-- Given the planar sparsity bound, greedy deletion colors every finite graph
admitting a planar arc drawing with six colors. -/
theorem planar_arc_colorable_six_of_sparsity (sparse : PlanarArcSparsity)
    {V : Type} [Finite V] {G : SimpleGraph V} (h : HasPlanarArcDrawing G) :
    G.Colorable 6 := by
  classical
  apply FractionalPlanar.colorable_of_induced_low_degree G 6
  intro s hs
  have : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  exact FractionalPlanar.exists_low_degree_of_edge_bound _ 6
    (sparse s (G.induce (s : Set V)) (h.induce (s : Set V)))

/-- C4 and C5: “The full class thus has supremum at least 33/10.”
Conditional on the planar arc sparsity inequality. -/
theorem full_class_real_supremum_of_arc_sparsity (sparse : PlanarArcSparsity) :
    (6 : ℝ) ∈ upperBounds planarFourCycleFreeValues ∧
      (33 / 10 : ℝ) ≤ sSup planarFourCycleFreeValues :=
  full_class_real_supremum_from_coloring 6 fun _ _ finite planar _ =>
    letI := finite
    planar_arc_colorable_six_of_sparsity sparse planar

/-- The real supremum with an outerplanar vertex deletion is at least 33/10,
conditional on the planar arc sparsity inequality. -/
theorem manuscript_real_supremum_of_arc_sparsity (sparse : PlanarArcSparsity) :
    (6 : ℝ) ∈ upperBounds manuscriptValues ∧
      (33 / 10 : ℝ) ≤ sSup manuscriptValues :=
  manuscript_real_supremum_from_coloring 6 fun _ _ h =>
    letI := h.1
    planar_arc_colorable_six_of_sparsity sparse h.2.1

end FractionalPlanar.Recursion
