import FractionalPlanar.PlanarArcDrawing

/-! Reindexing a planar arc drawing by the simple graph's edge set. -/

namespace FractionalPlanar.Recursion

/-- The construction's normalization step: "Select exactly one arc for each unordered edge
of the simple graph," retaining
the original vertex positions and the selected arcs with their orientations. -/
theorem HasPlanarArcDrawing.onEdgeSet {V : Type} {G : SimpleGraph V}
    (h : HasPlanarArcDrawing G) :
    ∃ (ends : G.edgeSet → V × V) (_D : PlanarArcDrawing ends),
      ∀ e, s((ends e).1, (ends e).2) = e.val := by
  classical
  obtain ⟨E, ends, D, hAdj⟩ := h
  have exists_arc (p : Sym2 V) (hp : p ∈ G.edgeSet) :
      ∃ a : E, s((ends a).1, (ends a).2) = p := by
    revert hp
    refine p.inductionOn fun u v hp => ?_
    obtain ⟨_, a, ha | ha⟩ := (hAdj u v).mp (G.mem_edgeSet.mp hp)
    · exact ⟨a, by rw [ha]⟩
    · exact ⟨a, by simpa only [ha] using (Sym2.eq_swap (a := v) (b := u))⟩
  choose arc harc using fun e : G.edgeSet => exists_arc e.val e.property
  have injective_arc : Function.Injective arc := by
    intro e f hef
    apply Subtype.ext
    rw [← harc e, ← harc f, hef]
  refine ⟨ends ∘ arc, ?_, harc⟩
  exact
    { vertex := D.vertex
      edge := D.edge ∘ arc
      vertex_injective := D.vertex_injective
      edge_embedding := fun e => D.edge_embedding (arc e)
      at_zero := fun e => D.at_zero (arc e)
      at_one := fun e => D.at_one (arc e)
      vertex_incidence := fun e v => D.vertex_incidence (arc e) v
      edge_intersection := fun e f hne =>
        D.edge_intersection (arc e) (arc f) (fun he => hne (injective_arc he)) }

end FractionalPlanar.Recursion
