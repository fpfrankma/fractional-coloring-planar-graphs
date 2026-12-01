import FractionalPlanar.Recursion.RecursiveIntersections

/-! Attachment intersections after removal of the apex. -/

namespace FractionalPlanar.Recursion

/-- C4/C5 construction: “Removing x leaves outerplanar pieces attached at
single vertices to the outerplane core.” This establishes the single-vertex
intersection on the surviving labels at any stage of the induction. -/
theorem surviving_child_previous_intersection (j : Nat) (p v : String) (c : Copy)
    (prior : Copy → Prop) (hc : ¬ prior c) (hv : v ≠ "x") :
    (Incident (recursion j (p ++ c.prefix)) v ∧
      (Incident (skeleton p) v ∨ ∃ d, prior d ∧ Incident (recursion j (p ++ d.prefix)) v)) ↔
      v = (p ++ c.prefix) ++ "a" := by
  rw [child_previous_intersection j p v c prior hc, or_iff_right hv]

end FractionalPlanar.Recursion
