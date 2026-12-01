import FractionalPlanar.Recursion.CentralRimJoin

/-! Attachment of the second labelled pentagon along its closing edge. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

/-- The central triangle and the two labelled rims, before attaching any ears. -/
def twoRimEdges (p : String) : List (String × String) :=
  (triangle (p ++ "a") (p ++ "b") (p ++ "c") ++ rimEdges p false) ++ rimEdges p true

-- “Glue the resulting pentagon colorings to the central triangle ... along each shared edge.”
-- The second rim shares precisely its closing edge with the first accumulated piece.
theorem second_rim_intersection (p v : String) :
    (Incident (triangle (p ++ "a") (p ++ "b") (p ++ "c") ++ rimEdges p false) v ∧
      Incident (rimEdges p true) v) ↔ v = p ++ "a" ∨ v = p ++ "c" := by
  rw [incident_append]
  constructor
  · rintro ⟨hc | hl, hr⟩
    · exact (central_rim_intersection p v true).mp ⟨hc, hr⟩
    · rw [incident_palette_rim] at hl hr
      rcases hl with h | h | h | h | h
      all_goals
        first
        | exact Or.inl h
        | rcases hr with k | k | k | k | k
          all_goals exact False.elim (prefixed_ne (by decide) (h.symm.trans k))
  · intro h
    have hc := (central_rim_intersection p v true).mpr h
    exact ⟨Or.inl hc.1, hc.2⟩

-- “Along each shared edge.” An ordered edge with distinct endpoints gives adjacency.
theorem paletteAdj_of_ordered_mem {E : List (String × String)} {a d : String}
    (hne : a ≠ d) (he : orderedEdge a d ∈ E) : paletteAdj E a d = true := by
  apply decide_eq_true
  refine ⟨hne, ?_⟩
  unfold orderedEdge at he
  split at he
  · exact Or.inl he
  · exact Or.inr he

private theorem paletteAdj_append_left {E F : List (String × String)} {a d : String}
    (h : paletteAdj E a d = true) : paletteAdj (E ++ F) a d = true := by
  obtain ⟨hne, he⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨hne, he.imp (List.mem_append_left _) (List.mem_append_left _)⟩

-- “Add a path v_0=d,v_1,v_2,v_3,v_4=a.” Every labelled path vertex belongs to the rim.
theorem rim_incident (p : String) (side : Bool) (i : Fin 5) :
    Incident (rimEdges p side) (p ++ rimSuffix side i) := by
  rw [incident_palette_rim]
  fin_cases i <;> tauto

-- “Glue the resulting pentagon colorings to the central triangle by separate
-- permutations within the pools along each shared edge.”
-- Both rims carry their prescribed covers in the fixed-apex pools.
theorem two_rim_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (r u H : ℝ) (hr₃ : 3 ≤ r) (hr₄ : r ≤ 33 / 10)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 2*r-6) (hH₀ : 0 ≤ H) (hH₁ : H ≤ 2*r-6)
    (hrec : 3*H = 8*r-27+4*u) :
    ∃ (first : LayerPool (twoRimEdges p) 1 true)
      (second : LayerPool (twoRimEdges p) (r-1) false),
      ∀ side i, vertexCover first.colors (p ++ rimSuffix side i) = rimOverlap r u H i ∧
        vertexCover second.colors (p ++ rimSuffix side i) = 1 - rimOverlap r u H i := by
  obtain ⟨l, l', lc, ld, ld'⟩ :=
    central_rim_palettes p hp false r u H hr₃ hr₄ hu₀ hu₁ hH₀ hH₁ hrec
  obtain ⟨q, q', qc⟩ :=
    labelled_rim_palettes p hp true r u H hr₃ hr₄ hu₀ hu₁ hH₀ hH₁ hrec
  let a := p ++ "a"
  let d := p ++ "c"
  have shared (v : String)
      (hl : Incident (triangle a (p ++ "b") d ++ rimEdges p false) v)
      (hr : Incident (rimEdges p true) v) : v ∈ ["x", a, d] := by
    rcases (second_rim_intersection p v).mp ⟨hl, hr⟩ with e | e <;> simp [e, a, d]
  have adjL : paletteAdj (triangle a (p ++ "b") d ++ rimEdges p false) a d = true := by
    apply paletteAdj_append_left
    have h : paletteAdj (triangle a (p ++ "b") d) d a = true :=
      paletteAdj_of_ordered_mem (prefixed_ne (by decide)) (by simp [triangle])
    obtain ⟨hne, he⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨Ne.symm hne, he.symm⟩
  have adjR : paletteAdj (rimEdges p true) a d = true := by
    apply paletteAdj_of_ordered_mem (prefixed_ne (by decide))
    change orderedEdge a d ∈ [_, _, _, _, orderedEdge a d]
    simp
  obtain ⟨f, fL, fR⟩ := l.joinEdge q a d shared adjL adjR
    ((lc 4).1.trans (qc 4).1.symm) (ld.trans (qc 0).1.symm)
  obtain ⟨s, sL, sR⟩ := l'.joinEdge q' a d shared adjL adjR
    ((lc 4).2.trans (qc 4).2.symm) (ld'.trans (qc 0).2.symm)
  refine ⟨f, s, ?_⟩
  intro side i
  cases side
  · have hi : Incident (triangle a (p ++ "b") d ++ rimEdges p false)
        (p ++ rimSuffix false i) := incident_append.mpr (Or.inr (rim_incident p false i))
    exact ⟨(fL _ (Or.inr hi)).trans (lc i).1, (sL _ (Or.inr hi)).trans (lc i).2⟩
  · have hi := rim_incident p true i
    exact ⟨(fR _ (Or.inr hi)).trans (qc i).1, (sR _ (Or.inr hi)).trans (qc i).2⟩

end FractionalPlanar.Recursion
