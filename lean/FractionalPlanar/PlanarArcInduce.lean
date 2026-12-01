import FractionalPlanar.PlanarArcDrawing
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Restriction of planar arc drawings to induced subgraphs. -/

namespace FractionalPlanar.Recursion

/-- Restricting a planar arc drawing to an induced subgraph preserves planarity. -/
theorem HasPlanarArcDrawing.induce {V : Type} {G : SimpleGraph V}
    (h : HasPlanarArcDrawing G) (s : Set V) : HasPlanarArcDrawing (G.induce s) := by
  obtain ⟨E, ends, D, hAdj⟩ := h
  let E' := {e : E // (ends e).1 ∈ s ∧ (ends e).2 ∈ s}
  let ends' : E' → s × s := fun e =>
    (⟨(ends e).1, e.property.1⟩, ⟨(ends e).2, e.property.2⟩)
  let D' : PlanarArcDrawing ends' :=
    { vertex := D.vertex ∘ Subtype.val
      edge := fun e => D.edge e.val
      vertex_injective := D.vertex_injective.comp Subtype.val_injective
      edge_embedding := fun e => D.edge_embedding e.val
      at_zero := fun e => D.at_zero e.val
      at_one := fun e => D.at_one e.val
      vertex_incidence := fun e v => by
        simpa only [Function.comp_apply, ends', Subtype.ext_iff] using
          D.vertex_incidence e.val v.val
      edge_intersection := fun e d hne =>
        D.edge_intersection e.val d.val (fun he => hne (Subtype.ext he)) }
  refine ⟨E', ends', D', fun u v => ?_⟩
  change G.Adj u.val v.val ↔ u ≠ v ∧ ∃ e, ends' e = (u, v) ∨ ends' e = (v, u)
  rw [hAdj]
  constructor
  · rintro ⟨hne, e, he | he⟩
    · refine ⟨fun h => hne (congrArg Subtype.val h), ⟨e, ?_⟩, Or.inl ?_⟩
      · rw [he]
        exact ⟨u.property, v.property⟩
      · exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
          (Subtype.ext (congrArg Prod.snd he))
    · refine ⟨fun h => hne (congrArg Subtype.val h), ⟨e, ?_⟩, Or.inr ?_⟩
      · rw [he]
        exact ⟨v.property, u.property⟩
      · exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
          (Subtype.ext (congrArg Prod.snd he))
  · rintro ⟨hne, e, he | he⟩
    · exact ⟨fun h => hne (Subtype.ext h), e.val,
        Or.inl (congrArg (fun p : s × s => (p.1.val, p.2.val)) he)⟩
    · exact ⟨fun h => hne (Subtype.ext h), e.val,
        Or.inr (congrArg (fun p : s × s => (p.1.val, p.2.val)) he)⟩

end FractionalPlanar.Recursion
