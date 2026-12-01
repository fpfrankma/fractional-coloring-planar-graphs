import FractionalPlanar.Recursion.ManuscriptClass
import FractionalPlanar.Recursion.ReleasedSupport
import FractionalPlanar.Recursion.EdgeCount
import FractionalPlanar.Recursion.PolygonalFaceCount

/-! # Claims C4 and C5

With `full_class_real_supremum` proved without hypothesis, the sentences of C4
and C5 are stated here as single theorems about the recursive graphs
`recursiveGraph j` (the graphs `B_j`).

Encodings, none of which is changed here:
* planar: `HasPlanarArcDrawing` (drawing by edge arcs);
* outerplanar vertex deletion: `HasOuterplaneDrawing` of the graph induced on
  the complement of one vertex (a straight-line outerplane drawing);
* no four-cycle: `FourCycleFree`;
* `χ_f`: `FractionalColoring.graphNumber`;
* the full class: `planarFourCycleFreeValues`, the set of values of `χ_f` over
  finite simple graphs with a planar arc drawing and no four-cycle. The
  supremum is the real `sSup`, stated together with the upper bound six that
  makes it meaningful.

How these predicates relate to other definitions of planarity and
outerplanarity is not proved in this project. -/

namespace FractionalPlanar.Recursion
open FractionalColoring

/-- C4: “The simple planar four-cycle-free graphs `B_j` in the outerplanar
recursion have an outerplanar vertex deletion and
`χ_f(B_j) = (33·4^j − 27·3^j)/(10·4^j − 8·3^j)` for integers `j ≥ 0`. The full
class thus has supremum at least `33/10`.” -/
theorem claim_C4 :
    (∀ j : ℕ, InManuscriptClass (recursiveGraph j) ∧
      graphNumber (recursiveGraph j) =
        (33 * 4 ^ j - 27 * 3 ^ j : ℝ) / (10 * 4 ^ j - 8 * 3 ^ j)) ∧
    ((6 : ℝ) ∈ upperBounds planarFourCycleFreeValues ∧
      (33 / 10 : ℝ) ≤ sSup planarFourCycleFreeValues) :=
  ⟨fun j => recursive_in_class_exact j, full_class_real_supremum⟩

/-- The recursive graph of depth two has 411 edges. -/
theorem recursive_depth_two_edge_count : (recursiveGraph 2).edgeSet.ncard = 411 := by
  obtain ⟨e, -⟩ := released_depth_two_matches_recursion
  have h1 : Nat.card (recursiveGraph 2).edgeSet = Nat.card B2.edgeSet :=
    (Nat.card_congr e.mapEdgeSet).symm
  have h2 : Nat.card B2.edgeSet = B2.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  rw [← Nat.card_coe_set_eq, h1, h2, released_edge_count]

/-- C5: “For every integer `j ≥ 0`, there is a finite simple planar graph `B_j`
with no four-cycle and an outerplanar vertex deletion such that
`χ_f(B_j) ≥ (33·4^j − 27·3^j)/(10·4^j − 8·3^j)`. The full class has supremum at
least `33/10`. In this construction the depth-two graph has 218 vertices and 411
edges and satisfies `χ_f(B_2) = 285/88`.” -/
theorem claim_C5 :
    (∀ j : ℕ, InManuscriptClass (recursiveGraph j) ∧
      (33 * 4 ^ j - 27 * 3 ^ j : ℝ) / (10 * 4 ^ j - 8 * 3 ^ j) ≤
        graphNumber (recursiveGraph j)) ∧
    ((6 : ℝ) ∈ upperBounds planarFourCycleFreeValues ∧
      (33 / 10 : ℝ) ≤ sSup planarFourCycleFreeValues) ∧
    (Fintype.card (vertexSupport 2) = 218 ∧ (recursiveGraph 2).edgeSet.ncard = 411 ∧
      graphNumber (recursiveGraph 2) = (285 / 88 : ℝ)) := by
  refine ⟨fun j => ⟨(recursive_in_class_exact j).1, (recursive_in_class_exact j).2.ge⟩,
    full_class_real_supremum, recursive_depth_two_vertex_count,
    recursive_depth_two_edge_count, ?_⟩
  rw [(recursive_in_class_exact 2).2]
  norm_num [ratio]

end FractionalPlanar.Recursion
