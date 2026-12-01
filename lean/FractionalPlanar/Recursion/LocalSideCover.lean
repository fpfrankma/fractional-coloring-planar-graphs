import FractionalPlanar.Recursion.WalkSideFrontier

/-! # The pointwise local side-cover premise -/

namespace FractionalPlanar.Recursion
open Set
open Classical

/-- The local premise of `walk_frontier_of_local_sides` at one point `y` of the
drawing: an open neighbourhood whose intersection with the complement of the
trace is covered by preconnected sides, one for each dart whose edge passes
through `y`, each side inside the complement, accumulating at `y`, and reaching
the complement component of the dart's mark. -/
def LocalSideCover {V : Type} {G : SimpleGraph V} {ends : G.edgeSet → V × V}
    (D : PlanarArcDrawing ends) (mark : G.Dart → ℝ × ℝ) (y : ℝ × ℝ) : Prop :=
  ∃ N : Set (ℝ × ℝ), IsOpen N ∧ y ∈ N ∧
    ∃ side : {d : G.Dart // y ∈ range (D.edge ⟨d.edge, d.edge_mem⟩)} → Set (ℝ × ℝ),
      N ∩ (arcTrace D)ᶜ ⊆ ⋃ i, side i ∧
        ∀ i, IsPreconnected (side i) ∧ side i ⊆ (arcTrace D)ᶜ ∧ y ∈ closure (side i) ∧
          ∃ p ∈ side i, p ∈ connectedComponentIn (arcTrace D)ᶜ (mark i.val)

/-- `walk_frontier_of_local_sides` restated with the pointwise predicate. -/
theorem walk_frontier_of_localSideCover {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} (D : PlanarArcDrawing ends)
    (rot : ∀ v, Equiv.Perm (Based G v)) (mark : G.Dart → ℝ × ℝ)
    (transport : ∀ d e, (dartSuccessor rot).SameCycle d e →
      mark e ∈ connectedComponentIn (arcTrace D)ᶜ (mark d))
    (sides : ∀ y, (∃ e, y ∈ range (D.edge e)) → LocalSideCover D mark y) :
    ∀ x ∈ (arcTrace D)ᶜ,
      ∃ walks : Set (Quotient (Equiv.Perm.SameCycle.setoid (dartSuccessor rot))),
      (∀ q ∈ walks, ∃ L : List G.Dart, L.Nodup ∧ (∀ e, e ∈ L ↔ Quotient.mk _ e = q) ∧
        ∀ e (he : e ∈ L), L.next e he = dartSuccessor rot e ∧ (L.next e he).fst = e.snd) ∧
      ∀ y, y ∈ frontier (connectedComponentIn (arcTrace D)ᶜ x) ↔
        (∃ d, Quotient.mk _ d ∈ walks ∧ y ∈ range (D.edge ⟨d.edge, d.edge_mem⟩)) ∨
        ∃ v, D.vertex v = y ∧ (∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2) ∧
          y ∈ closure (connectedComponentIn (arcTrace D)ᶜ x) :=
  walk_frontier_of_local_sides D rot mark transport sides

end FractionalPlanar.Recursion
