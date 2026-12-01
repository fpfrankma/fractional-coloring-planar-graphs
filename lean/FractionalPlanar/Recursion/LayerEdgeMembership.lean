import FractionalPlanar.Recursion.SuccessiveEarJoins

/-! Relate the order used for palette gluing to the recursive edge list. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

/-- The four lower spoke patches, before adding the recursive children. -/
def layerSpokeEdges (p : String) : List (String × String) :=
  lowerSpokeEdges p false false ++ lowerSpokeEdges p false true ++
  lowerSpokeEdges p true false ++ lowerSpokeEdges p true true

-- “Add a fresh triangular ear on each path edge. In path order connect the
-- first and third tips directly to x and insert a D_j between x and each second
-- and fourth tip.” The assembled pieces and recursive copies give the layer's edges.
theorem assembled_layer_membership (p : String) (child : String → List (String × String))
    (e : String × String) :
    e ∈ layer p child ↔
      e ∈ rimEarEdges p layerEarOrder ∨ e ∈ layerSpokeEdges p ∨
        ∃ c : Copy, e ∈ child (p ++ c.prefix) := by
  rw [mem_layer]
  have hs : e ∈ skeleton p ↔
      e ∈ rimEarEdges p layerEarOrder ∨ e ∈ layerSpokeEdges p := by
    have rimB : rimEdges p false =
        [orderedEdge (p ++ "b") (p ++ "Bv1"),
          orderedEdge (p ++ "Bv1") (p ++ "Bv2"),
          orderedEdge (p ++ "Bv2") (p ++ "Bv3"),
          orderedEdge (p ++ "Bv3") (p ++ "a"),
          orderedEdge (p ++ "a") (p ++ "b")] := rfl
    have earB1 : earEdges p false 0 =
        triangle (p ++ "b") (p ++ "Bv1") (p ++ "By1") ++ [orderedEdge "x" (p ++ "By1")] := rfl
    have earB2 : earEdges p false 1 =
        triangle (p ++ "Bv1") (p ++ "Bv2") (p ++ "By2") := rfl
    have spokeB2 : lowerSpokeEdges p false false =
        triangle (p ++ "By2") ((p ++ "BD2") ++ "_a") ((p ++ "BD2") ++ "w") ++
        [orderedEdge "x" ((p ++ "BD2") ++ "w")] := rfl
    have earB3 : earEdges p false 2 =
        triangle (p ++ "Bv2") (p ++ "Bv3") (p ++ "By3") ++ [orderedEdge "x" (p ++ "By3")] := rfl
    have earB4 : earEdges p false 3 =
        triangle (p ++ "Bv3") (p ++ "a") (p ++ "By4") := rfl
    have spokeB4 : lowerSpokeEdges p false true =
        triangle (p ++ "By4") ((p ++ "BD4") ++ "_a") ((p ++ "BD4") ++ "w") ++
        [orderedEdge "x" ((p ++ "BD4") ++ "w")] := rfl
    have rimC : rimEdges p true =
        [orderedEdge (p ++ "c") (p ++ "Cv1"),
          orderedEdge (p ++ "Cv1") (p ++ "Cv2"),
          orderedEdge (p ++ "Cv2") (p ++ "Cv3"),
          orderedEdge (p ++ "Cv3") (p ++ "a"),
          orderedEdge (p ++ "a") (p ++ "c")] := rfl
    have earC1 : earEdges p true 0 =
        triangle (p ++ "c") (p ++ "Cv1") (p ++ "Cy1") ++ [orderedEdge "x" (p ++ "Cy1")] := rfl
    have earC2 : earEdges p true 1 =
        triangle (p ++ "Cv1") (p ++ "Cv2") (p ++ "Cy2") := rfl
    have spokeC2 : lowerSpokeEdges p true false =
        triangle (p ++ "Cy2") ((p ++ "CD2") ++ "_a") ((p ++ "CD2") ++ "w") ++
        [orderedEdge "x" ((p ++ "CD2") ++ "w")] := rfl
    have earC3 : earEdges p true 2 =
        triangle (p ++ "Cv2") (p ++ "Cv3") (p ++ "Cy3") ++ [orderedEdge "x" (p ++ "Cy3")] := rfl
    have earC4 : earEdges p true 3 =
        triangle (p ++ "Cv3") (p ++ "a") (p ++ "Cy4") := rfl
    have spokeC4 : lowerSpokeEdges p true true =
        triangle (p ++ "Cy4") ((p ++ "CD4") ++ "_a") ((p ++ "CD4") ++ "w") ++
        [orderedEdge "x" ((p ++ "CD4") ++ "w")] := rfl
    have ordered_symm (v w : String) : orderedEdge v w = orderedEdge w v := by
      by_cases hv : v ≤ w
      · by_cases hw : w ≤ v
        · rw [Std.le_antisymm hv hw]
        · simp [orderedEdge, hv, hw]
      · have ht : v ≤ w ∨ w ≤ v := Std.le_total
        have hw := ht.resolve_left hv
        simp [orderedEdge, hv, hw]
    have regroup :
        (e ∈ rimEarEdges p layerEarOrder ∨ e ∈ layerSpokeEdges p) =
          ((e ∈ rimEdges p false ∨ e ∈ rimEdges p true) ∨ e ∈ skeleton p) := by
      simp only [rimEarEdges, layerEarOrder, twoRimEdges, layerSpokeEdges,
        earB1, earB2, spokeB2, earB3, earB4, spokeB4,
        earC1, earC2, spokeC2, earC3, earC4, spokeC4,
        skeleton, layer_expanded, List.append_nil, List.mem_append, String.append_assoc,
        show "BD2" ++ "w" = "BD2w" from rfl, show "BD4" ++ "w" = "BD4w" from rfl,
        show "CD2" ++ "w" = "CD2w" from rfl, show "CD4" ++ "w" = "CD4w" from rfl]
      ac_rfl
    have rimSub : (e ∈ rimEdges p false ∨ e ∈ rimEdges p true) → e ∈ skeleton p := by
      simp only [rimB, rimC, skeleton, layer_expanded, triangle, List.append_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        ordered_symm (p ++ "a") (p ++ "c")]
      rintro ((h | h | h | h | h) | (h | h | h | h | h)) <;>
        simp only [h, eq_self, true_or, or_true]
    rw [regroup]
    exact ⟨Or.inr, fun h => h.elim rimSub id⟩
  rw [hs, or_assoc]

-- “Along each shared edge.” Edge membership determines adjacency, so a
-- palette survives a change of edge-list order or multiplicity.
theorem LayerPool.of_edge_membership {E F : List (String × String)} {m : ℝ} {b : Bool}
    (pool : LayerPool E m b) (he : ∀ e, e ∈ E ↔ e ∈ F) :
    ∃ out : LayerPool F m b, out.colors = pool.colors := by
  have adj (u v : String) : paletteAdj F u v = paletteAdj E u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [paletteAdj, decide_eq_true_eq, ← he]
  exact ⟨⟨pool.colors, pool.cost, fun c hc =>
    ⟨(pool.valid c hc).1, fun u v h => (pool.valid c hc).2 u v ((adj u v).symm.trans h)⟩,
    pool.apex_mem⟩, rfl⟩

end FractionalPlanar.Recursion
