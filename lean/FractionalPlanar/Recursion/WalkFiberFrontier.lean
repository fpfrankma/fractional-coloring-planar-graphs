import FractionalPlanar.Recursion.LocalSideCover

/-! # The exact frontier with the walk set identified by the marks

`walk_frontier_of_local_sides` chooses, for every complementary component, a set
of successor walks whose edge images make up the frontier, but its statement
does not say which walks are chosen. Here the same conclusion is proved with the
walk set pinned down: a successor orbit is selected exactly when the marks of
its darts lie in the component. -/

namespace FractionalPlanar.Recursion
open Set
open Classical

/-- `walk_frontier_of_localSideCover` with the selected walks identified: under
orbit transport of the marks and the local side cover at every edge point, the
frontier of the complementary component of `x` is the union of the edge images
of the darts whose mark lies in that component, together with the isolated
vertices in its closure; and the set of those darts is a union of complete
successor orbits, each listed by a duplicate-free cyclic list. -/
theorem walk_frontier_of_localSideCover_fiber {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} (D : PlanarArcDrawing ends)
    (rot : ∀ v, Equiv.Perm (Based G v)) (mark : G.Dart → ℝ × ℝ)
    (transport : ∀ d e, (dartSuccessor rot).SameCycle d e →
      mark e ∈ connectedComponentIn (arcTrace D)ᶜ (mark d))
    (sides : ∀ y, (∃ e, y ∈ range (D.edge e)) → LocalSideCover D mark y) :
    ∀ x ∈ (arcTrace D)ᶜ,
      ∃ walks : Set (Quotient (Equiv.Perm.SameCycle.setoid (dartSuccessor rot))),
      (∀ d, Quotient.mk _ d ∈ walks ↔ mark d ∈ connectedComponentIn (arcTrace D)ᶜ x) ∧
      (∀ q ∈ walks, ∃ L : List G.Dart, L.Nodup ∧ (∀ e, e ∈ L ↔ Quotient.mk _ e = q) ∧
        ∀ e (he : e ∈ L), L.next e he = dartSuccessor rot e ∧ (L.next e he).fst = e.snd) ∧
      ∀ y, y ∈ frontier (connectedComponentIn (arcTrace D)ᶜ x) ↔
        (∃ d, Quotient.mk _ d ∈ walks ∧ y ∈ range (D.edge ⟨d.edge, d.edge_mem⟩)) ∨
        ∃ v, D.vertex v = y ∧ (∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2) ∧
          y ∈ closure (connectedComponentIn (arcTrace D)ᶜ x) := by
  intro x hx
  set F := (arcTrace D)ᶜ with hF
  obtain ⟨walks, fiber, lists⟩ := component_walk_fiber rot F mark transport x
  refine ⟨walks, fiber, lists, fun y => ?_⟩
  have onEdge (h : ∃ e, y ∈ range (D.edge e)) :
      y ∈ frontier (connectedComponentIn F x) ↔
        ∃ d, Quotient.mk _ d ∈ walks ∧ y ∈ range (D.edge ⟨d.edge, d.edge_mem⟩) := by
    obtain ⟨N, op, hy, side, cover, data⟩ := sides y h
    choose p hp reach using fun i => (data i).2.2.2
    have out : y ∉ F := fun hit => hit (Or.inr (mem_iUnion.mpr h))
    rw [frontier_iff_local_side_mark out op hy side p cover (fun i => (data i).2.1)
      (fun i => (data i).1) hp (fun i => (data i).2.2.1)]
    constructor
    · rintro ⟨i, hi⟩
      have eq := (connectedComponentIn_eq hi).trans (connectedComponentIn_eq (reach i)).symm
      have hm := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_, reach i⟩)
      exact ⟨i.val, (fiber _).2 (eq.symm ▸ hm), i.property⟩
    · rintro ⟨d, hd, hy'⟩
      exact ⟨⟨d, hy'⟩, (connectedComponentIn_eq ((fiber d).1 hd)).symm ▸ reach ⟨d,hy'⟩⟩
  constructor
  · intro h
    rcases frontier_edge_or_assigned_isolate D hx h with edge | ⟨v,hv,iso,_⟩
    · exact Or.inl ((onEdge edge).1 h)
    · exact Or.inr ⟨v,hv,iso,frontier_subset_closure h⟩
  · rintro (⟨d,hd,he⟩ | ⟨v,rfl,_,hc⟩)
    · exact (onEdge ⟨_,he⟩).2 ⟨d,hd,he⟩
    · exact ⟨hc, fun hi => connectedComponentIn_subset F x (interior_subset hi) (Or.inl ⟨v,rfl⟩)⟩

end FractionalPlanar.Recursion
