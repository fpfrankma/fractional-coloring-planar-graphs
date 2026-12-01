import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import FractionalPlanar.Recursion.FaceMarks
import FractionalPlanar.Recursion.SupremumFromArcSparsity

/-! # Planar arc sparsity from a lower bound on the number of faces

`PlanarArcSparsity` (`2 |E| < 6 |V|` for every finite graph with a planar arc
drawing) is reduced to one inequality about the polygonal drawings produced by
`HasPlanarArcDrawing.exact_polygonal_frontier`: the Euler lower bound
`|E| + 2 ≤ |V| + (number of faces)`, stated as the existence of that many points
in pairwise distinct components of the complement of the trace.

`PolygonalFaceBound` is a hypothesis of the reduction. It is not proved in this
module; it is proved in `FractionalPlanar/Recursion/PolygonalFaceCount` (`polygonalFaceBound`) by a
winding-angle separation argument. The reduction itself (every face carries a mark, every face is
bounded by at least three darts when the minimum degree is at least three, and
deletion of a vertex of degree at most two) is proved. -/

namespace FractionalPlanar.Recursion
open Set
open Classical

/-- The Euler lower bound on the number of faces, for polygonal drawings with
their perimeter rotation and marks: whenever a finite simple graph on a nonempty
vertex set has a drawing of its edges that is polygonal (`IsPolygonalDrawing`),
with a perimeter rotation and a perimeter marking for the ports of that
drawing, there are `k` points off the trace in pairwise distinct components of
its complement with `|E| + 2 ≤ |V| + k`.

For a plane graph with `c ≥ 1` components and `F` faces Euler's formula gives
`F = |E| - |V| + 1 + c`, so the bound is the true inequality `F ≥ |E| - |V| + 2`.
This proposition is used as a hypothesis in this module; it is proved as
`polygonalFaceBound` in `FractionalPlanar/Recursion/PolygonalFaceCount`. -/
def PolygonalFaceBound : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (ends : G.edgeSet → V × V)
    (D : PlanarArcDrawing ends) (r : V → ℝ) (pa pb : G.edgeSet → ℝ × ℝ)
    (L : G.edgeSet → List (ℝ × ℝ)) (rot : ∀ v, Equiv.Perm (Based G v))
    (mark : G.Dart → ℝ × ℝ),
    (∀ e, s((ends e).1, (ends e).2) = e.val) →
    IsPolygonalDrawing D r pa pb L →
    IsPerimeterRotation D r (dartPort ends pa pb) rot →
    IsPerimeterMarking D r (dartPort ends pa pb) rot mark →
    ∃ (k : ℕ) (f : Fin k → ℝ × ℝ),
      G.edgeSet.ncard + 2 ≤ Fintype.card V + k ∧
      (∀ i, f i ∉ arcTrace D) ∧
      ∀ i j, i ≠ j → f j ∉ connectedComponentIn (arcTrace D)ᶜ (f i)

/-- With the face bound, a finite graph with a planar arc drawing and minimum
degree at least three has `|E| + 6 ≤ 3 |V|`. -/
theorem edge_bound_of_polygonalFaceBound (faces : PolygonalFaceBound) {V : Type} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (h : HasPlanarArcDrawing G)
    (hdeg : ∀ v, 2 < G.degree v) : G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  obtain ⟨ends, D, r, pa, pb, L, rot, mark, norm, poly, hrot, hmark, -⟩ :=
    h.exact_polygonal_frontier
  obtain ⟨k, f, bound, hf, sep⟩ := faces V G ends D r pa pb L rot mark norm poly hrot hmark
  have two : ∀ v : V, ∃ d d' : G.Dart, d.fst = v ∧ d'.fst = v ∧ d ≠ d' := by
    intro v
    have hv : 1 < (G.neighborFinset v).card := by
      have := hdeg v
      rw [← G.card_neighborFinset_eq_degree] at this
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hv
    rw [SimpleGraph.mem_neighborFinset] at ha hb
    exact ⟨⟨(v, a), ha⟩, ⟨(v, b), hb⟩, rfl, rfl, fun heq => hab (congrArg (·.snd) heq)⟩
  have three := three_mul_separated_le hrot hmark two k f hf sep
  omega

/-- Planar arc sparsity follows from the face bound: delete vertices of degree
at most two, and apply the face count to a graph of minimum degree three. -/
theorem planarArcSparsity_of_polygonalFaceBound (faces : PolygonalFaceBound) :
    PlanarArcSparsity := by
  have edges : ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
      H.edgeSet.ncard = H.edgeFinset.card := fun H => Set.ncard_eq_toFinset_card' _
  have main : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      0 < n → HasPlanarArcDrawing G → 2 * G.edgeSet.ncard < 6 * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ G hn hpos h
      have : Nonempty V := Fintype.card_pos_iff.mp (hn ▸ hpos)
      by_cases low : ∃ v, G.degree v ≤ 2
      · obtain ⟨v, hv⟩ := low
        have e1 := G.card_edgeFinset_induce_compl_singleton v
        have e2 := G.card_edgeFinset_deleteIncidenceSet v
        have hcard : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
          rw [Fintype.card_compl_set, hn]
          simp
        have hsub : 2 * (G.induce ({v}ᶜ : Set V)).edgeSet.ncard < 6 * (n - 1) ∨ n = 1 := by
          by_cases h1 : n = 1
          · exact Or.inr h1
          · exact Or.inl (ih (n - 1) (by omega) _ (G.induce ({v}ᶜ : Set V)) hcard (by omega)
              (h.induce _))
        rcases hsub with hsub | h1
        · have e : (G.induce ({v}ᶜ : Set V)).edgeSet.ncard = G.edgeFinset.card - G.degree v := by
            rw [← e2, ← e1]
            exact Set.ncard_eq_toFinset_card' _
          rw [e] at hsub
          rw [edges]
          omega
        · have hd : ∀ w, G.degree w = 0 := by
            intro w
            have := G.degree_lt_card_verts w
            omega
          have hsum := G.sum_degrees_eq_twice_card_edges
          rw [Finset.sum_eq_zero fun w _ => hd w] at hsum
          rw [edges]
          omega
      · push_neg at low
        have := edge_bound_of_polygonalFaceBound faces h low
        omega
  intro V _ _ G h
  exact main _ V G rfl Fintype.card_pos h

/-- C4 and C5: “The full class thus has supremum at least 33/10.” The values of
the fractional chromatic number over the full class are bounded above by six and
their real supremum is at least 33/10, conditional on the face bound
`PolygonalFaceBound` (a hypothesis here; see `full_class_real_supremum` in
`FractionalPlanar/Recursion/PolygonalFaceCount` for the statement without it). -/
theorem full_class_real_supremum_of_polygonalFaceBound (faces : PolygonalFaceBound) :
    (6 : ℝ) ∈ upperBounds planarFourCycleFreeValues ∧
      (33 / 10 : ℝ) ≤ sSup planarFourCycleFreeValues :=
  full_class_real_supremum_of_arc_sparsity (planarArcSparsity_of_polygonalFaceBound faces)

end FractionalPlanar.Recursion
