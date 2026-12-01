import FractionalPlanar.PlanarArcEdges
import FractionalPlanar.Recursion.SimultaneousCuts
import FractionalPlanar.Recursion.OutgoingArcDarts

namespace FractionalPlanar.Recursion

/-- Transport a circular order along an equivalence, comparing the images
even for types with fewer than three elements. -/
@[instance_reducible] def pullbackCircularOrder {α β : Type*} (i : α ≃ β) (O : CircularOrder β) :
    CircularOrder α where
  btw x y z := O.btw (i x) (i y) (i z)
  sbtw x y z := O.sbtw (i x) (i y) (i z)
  btw_refl x := O.btw_refl (i x)
  btw_cyclic_left := O.btw_cyclic_left
  sbtw_iff_btw_not_btw := O.sbtw_iff_btw_not_btw
  sbtw_trans_left := O.sbtw_trans_left
  btw_antisymm h k := by
    rcases O.btw_antisymm h k with e | e | e
    · exact Or.inl (i.injective e)
    · exact Or.inr (Or.inl (i.injective e))
    · exact Or.inr (Or.inr (i.injective e))
  btw_total x y z := O.btw_total (i x) (i y) (i z)

open Classical in
/-- “Derive local cyclic orders” on the actual graph darts. One edge-indexed
drawing and one system of square cuts work at every vertex. The port of a
dart lies on its own edge at the cut facing its source. -/
theorem HasPlanarArcDrawing.exists_dart_port_orders {V : Type} [Finite V]
    {G : SimpleGraph V} (hG : HasPlanarArcDrawing G) :
    ∃ (ends : G.edgeSet → V × V) (D : PlanarArcDrawing ends) (r : V → ℝ)
      (a b : G.edgeSet → unitInterval),
      (∀ e, s((ends e).1, (ends e).2) = e.val) ∧ SquareCuts D r a b ∧
      ∀ v, ∃ (f : {d : G.Dart // d.fst = v} ≃ ↥(cutPorts D a b v))
        (O : CircularOrder {d : G.Dart // d.fst = v}),
        (∀ d, let e : G.edgeSet := ⟨d.val.edge, d.val.edge_mem⟩
              (f d).val = if (ends e).1 = v then D.edge e (a e) else D.edge e (b e)) ∧
        (∀ d, dist (f d).val (D.vertex v) = r v) ∧
        ∀ x y z, let k := fun d => squareKey (D.vertex v) (r v) (f d).val
                 O.sbtw x y z ↔ k x < k y ∧ k y < k z ∨
                   k y < k z ∧ k z < k x ∨ k z < k x ∧ k x < k y := by
  classical
  obtain ⟨ends, D, norm⟩ := hG.onEdgeSet
  obtain ⟨r, a, b, cuts⟩ := D.exists_squareCuts
  refine ⟨ends, D, r, a, b, norm, cuts, ?_⟩
  intro v
  have ne (e : G.edgeSet) : (ends e).1 ≠ (ends e).2 := by
    have adj : G.Adj (ends e).1 (ends e).2 := G.mem_edgeSet.mp (norm e ▸ e.property)
    exact adj.ne
  obtain ⟨i, hi⟩ := outgoingDart_equiv_incidence G ends norm v
  obtain ⟨p, hp, radius, O, order⟩ :=
    D.local_port_order ne a b r cuts.internal cuts.source cuts.target v
  let f := i.trans p
  refine ⟨f, pullbackCircularOrder i O, ?_, fun d => radius (i d), ?_⟩
  · intro d
    have he : (i d).val = (⟨d.val.edge, d.val.edge_mem⟩ : G.edgeSet) := Subtype.ext (hi d)
    by_cases hs : (ends (⟨d.val.edge, d.val.edge_mem⟩ : G.edgeSet)).1 = v <;>
      simpa [f, he, hs] using hp (i d)
  · intro x y z
    exact order (i x) (i y) (i z)

end FractionalPlanar.Recursion
