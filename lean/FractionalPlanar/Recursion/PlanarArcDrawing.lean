import FractionalPlanar.PlanarArcDrawing
import FractionalPlanar.Recursion.RecipeDrawing

/-! # Planar embeddings by parametrized arcs -/

namespace FractionalPlanar.Recursion

open Set

private noncomputable def straightArc (p q : Point) (t : Set.Icc (0 : ℝ) 1) :
    Point := (1 - (t : ℝ)) • p + (t : ℝ) • q

private theorem straightArc_range (p q : Point) :
    range (straightArc p q) = segment ℝ p q := by
  rw [segment_eq_image]
  ext z
  exact ⟨fun ⟨t, h⟩ => ⟨t, t.property, h⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩⟩

private theorem straightArc_injective {p q : Point} (hpq : p ≠ q) :
    Function.Injective (straightArc p q) := by
  intro s t h
  apply Subtype.ext
  have hs (r : Set.Icc (0 : ℝ) 1) : straightArc p q r = p + (r : ℝ) • (q - p) := by
    simp only [straightArc, sub_smul, one_smul, smul_sub]
    abel
  rw [hs, hs] at h
  have he := add_left_cancel h
  have hz : ((s : ℝ) - (t : ℝ)) • (q - p) = 0 := by
    rw [sub_smul, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hpq.symm))

/-- “Draw the eight spokes from x to the tips” and replace the specified
segments by the recursively inserted drawings. A segment drawing gives
continuous injective edge arcs with exact intersections. -/
noncomputable def SegmentDrawing.toPlanarArcDrawing {V E : Type*} {P : V → Point}
    {ends : E → V × V} (h : SegmentDrawing P ends) : PlanarArcDrawing ends where
  vertex := P
  edge e := straightArc (P (ends e).1) (P (ends e).2)
  vertex_injective := h.injective
  edge_embedding e := by
    have hc : Continuous (straightArc (P (ends e).1) (P (ends e).2)) := by
      unfold straightArc
      exact (continuous_const.sub continuous_subtypeVal).smul continuous_const |>.add
        (continuous_subtypeVal.smul continuous_const)
    exact (hc.isClosedEmbedding (straightArc_injective
      (fun he => h.distinct e (h.injective he)))).isEmbedding
  at_zero e := by simp [straightArc]
  at_one e := by simp [straightArc]
  vertex_incidence e v := by
    rw [straightArc_range]
    constructor
    · intro hv
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, h.injective.eq_iff]
        using point_mem_ends h hv
    · rintro (rfl | rfl)
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
  edge_intersection e d hed := by
    rw [straightArc_range, straightArc_range]
    refine Subset.antisymm (h.edges e d hed) ?_
    have hend (p q : Point) : ({p, q} : Set Point) ⊆ segment ℝ p q := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    exact fun _ hz => ⟨hend _ _ hz.1, hend _ _ hz.2⟩

-- “Place ... the skeleton” and insert the recursive gadgets in its spoke
-- triangles. At every depth the recipe has a planar embedding by arcs.
theorem DrawingRecipe.bRecipe_planarArcs (j : ℕ) :
    Nonempty (PlanarArcDrawing (DrawingRecipe.bRecipe j).ends) := by
  obtain ⟨_, P, h, _⟩ := DrawingRecipe.bRecipe_supported j
  exact ⟨h.toPlanarArcDrawing⟩

end FractionalPlanar.Recursion
