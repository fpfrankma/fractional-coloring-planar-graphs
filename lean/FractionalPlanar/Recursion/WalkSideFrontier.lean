import FractionalPlanar.Recursion.ComponentWalks
import FractionalPlanar.Recursion.FrontierSupport
import FractionalPlanar.LocalSideFrontier

/-! # From a local dart-side cover to the exact frontier of a face -/

namespace FractionalPlanar.Recursion
open Set
open Classical

/-- “Exact frontier coverage by successor walks and incident isolated
vertices.” Reduction to local geometry: for each edge point, the sides
indexed by its incident darts cover a neighborhood in the complement,
accumulate at the point, and connect to the corresponding global marks.
Orbit transport may identify any number of walks in one component. -/
theorem walk_frontier_of_local_sides {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} (D : PlanarArcDrawing ends)
    (rot : ∀ v, Equiv.Perm (Based G v)) (mark : G.Dart → ℝ × ℝ) :
    let F := (arcTrace D)ᶜ
    let edgeTrace := fun d : G.Dart => range (D.edge ⟨d.edge, d.edge_mem⟩)
    (∀ d e, (dartSuccessor rot).SameCycle d e → mark e ∈ connectedComponentIn F (mark d)) →
    (∀ y, (∃ e, y ∈ range (D.edge e)) →
      ∃ N : Set (ℝ × ℝ), IsOpen N ∧ y ∈ N ∧
        ∃ side : {d : G.Dart // y ∈ edgeTrace d} → Set (ℝ × ℝ),
          N ∩ F ⊆ ⋃ i, side i ∧ ∀ i, IsPreconnected (side i) ∧ side i ⊆ F ∧
            y ∈ closure (side i) ∧ ∃ p ∈ side i, p ∈ connectedComponentIn F (mark i.val)) →
    ∀ x ∈ F, ∃ walks : Set (Quotient (Equiv.Perm.SameCycle.setoid (dartSuccessor rot))),
      (∀ q ∈ walks, ∃ L : List G.Dart, L.Nodup ∧ (∀ e, e ∈ L ↔ Quotient.mk _ e = q) ∧
        ∀ e (he : e ∈ L), L.next e he = dartSuccessor rot e ∧ (L.next e he).fst = e.snd) ∧
      ∀ y, y ∈ frontier (connectedComponentIn F x) ↔
        (∃ d, Quotient.mk _ d ∈ walks ∧ y ∈ edgeTrace d) ∨
        ∃ v, D.vertex v = y ∧ (∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2) ∧
          y ∈ closure (connectedComponentIn F x) := by
  intro F edgeTrace transport sides x hx
  obtain ⟨walks, fiber, lists⟩ := component_walk_fiber rot F mark transport x
  refine ⟨walks, lists, fun y => ?_⟩
  have onEdge (h : ∃ e, y ∈ range (D.edge e)) :
      y ∈ frontier (connectedComponentIn F x) ↔ ∃ d, Quotient.mk _ d ∈ walks ∧ y ∈ edgeTrace d := by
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
