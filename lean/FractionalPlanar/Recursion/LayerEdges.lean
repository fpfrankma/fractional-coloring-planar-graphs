import FractionalPlanar.Recursion.LabelledRimPalette
import FractionalPlanar.Recursion.RecursiveIntersections

namespace FractionalPlanar.Recursion

-- “All other vertices of each patch are fresh.” The support of each labelled
-- ear is its edge endpoints and tip, with the apex included for direct ears.
theorem incident_palette_ear (p v : String) (right : Bool) (i : Fin 4) :
    Incident (earEdges p right i) v ↔
      v = p ++ rimSuffix right i.castSucc ∨ v = p ++ rimSuffix right i.succ ∨
      v = p ++ earSuffix right i ∨ (i.val % 2 = 0 ∧ v = "x") := by
  unfold earEdges
  by_cases hi : i.val % 2 = 0 <;>
    simp only [hi, ite_true, ite_false, List.append_nil, incident_append,
      incident_triangle, incident_edge, true_and, false_and, or_false] <;> tauto

-- “All other vertices of each patch are fresh.” The lower spoke has the apex,
-- its ear tip, the child terminal, and the apex's neighbor.
theorem incident_palette_spoke (p v : String) (right fourth : Bool) :
    Incident (lowerSpokeEdges p right fourth) v ↔
      v = "x" ∨ v = spokeTip p right fourth ∨
      v = spokeStem p right fourth ++ "_a" ∨ v = spokeStem p right fourth ++ "w" := by
  simp only [lowerSpokeEdges, incident_append, incident_triangle, incident_edge]
  tauto

-- “Glue the resulting pentagon colorings to the central triangle ... along
-- each shared edge.” These are the vertices on either actual labelled rim.
theorem incident_palette_rim (p v : String) (right : Bool) :
    Incident (rimEdges p right) v ↔
      v = p ++ rimSuffix right 0 ∨ v = p ++ rimSuffix right 1 ∨
      v = p ++ rimSuffix right 2 ∨ v = p ++ rimSuffix right 3 ∨
      v = p ++ rimSuffix right 4 := by
  let a := p ++ rimSuffix right 0
  let b := p ++ rimSuffix right 1
  let c := p ++ rimSuffix right 2
  let d := p ++ rimSuffix right 3
  let e := p ++ rimSuffix right 4
  change Incident ([orderedEdge a b] ++ [orderedEdge b c] ++ [orderedEdge c d] ++
    [orderedEdge d e] ++ [orderedEdge e a]) v ↔ _
  simp only [incident_append, incident_edge]
  tauto

-- “Glue the resulting pentagon colorings to the central triangle ... along each shared edge.”
-- When using the rim and central triangle first, the shared incident vertices
-- of the central triangle and a rim are exactly the closing edge endpoints.
theorem central_rim_intersection (p v : String) (right : Bool) :
    (Incident (triangle (p ++ "a") (p ++ "b") (p ++ "c")) v ∧
      Incident (rimEdges p right) v) ↔
      v = p ++ "a" ∨ v = p ++ rimSuffix right 0 := by
  rw [incident_triangle, incident_palette_rim]
  cases right
  all_goals
    have disjoint (s t : String) (h : s ≠ t) : p ++ s ≠ p ++ t :=
      fun he => h (cancel_prefix he)
    constructor
    · rintro ⟨rfl | rfl | rfl, hr⟩
      all_goals
        first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | rcases hr with h | h | h | h | h
          all_goals exact False.elim (disjoint _ _ (by decide) h)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
      · first
        | exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        | exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩

end FractionalPlanar.Recursion
