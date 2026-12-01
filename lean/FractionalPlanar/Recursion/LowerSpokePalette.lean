import FractionalPlanar.Recursion.LayerTrianglePalettes

/-! The labelled lower-spoke triangle and its apex edge. -/

namespace FractionalPlanar.Recursion

/-- The suffix marking one of the two pentagonal rims. -/
def rimSide (right : Bool) : String := if right then "C" else "B"

/-- The numeral in the label of an indirect ear and its spoke. -/
def indirectDigit (fourth : Bool) : String := if fourth then "4" else "2"

/-- Label of the ear tip at the outer terminal of the lower spoke. -/
def spokeTip (p : String) (right fourth : Bool) : String :=
  p ++ (rimSide right ++ "y" ++ indirectDigit fourth)

/-- Label prefix shared by the attached child root and the neighbor of the apex. -/
def spokeStem (p : String) (right fourth : Bool) : String :=
  p ++ (rimSide right ++ "D" ++ indirectDigit fourth)

/-- The lower-spoke triangle and apex edge, before gluing the recursive child. -/
def lowerSpokeEdges (p : String) (right fourth : Bool) : List (String × String) :=
  let s := spokeStem p right fourth
  triangle (spokeTip p right fourth) (s ++ "_a") (s ++ "w") ++ [orderedEdge "x" (s ++ "w")]

-- “In D_k use overlaps u_k,0,A−u_k at z,w,t. They are in [0,1],
-- their sum A fits the first pool, and the complementary demands sum to 3−A=r−1.”
theorem labelled_lower_spoke_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (right fourth : Bool) (r u : ℝ) (hr : 3 ≤ r)
    (hu : 0 ≤ u) (hL : 0 ≤ 4-r-u) :
    Nonempty (TrianglePalettes (lowerSpokeEdges p right fourth) r
      [(spokeTip p right fourth, 4-r-u), (spokeStem p right fourth ++ "_a", u),
       (spokeStem p right fourth ++ "w", 0)]) := by
  let t := spokeTip p right fourth
  let z := spokeStem p right fourth ++ "_a"
  let w := spokeStem p right fourth ++ "w"
  have ht : t ≠ "x" := prefixed_ne_apex hp (by cases right <;> cases fourth <;> decide)
  have hz : z ≠ "x" := by
    dsimp [z, spokeStem]
    simp only [String.append_assoc]
    exact prefixed_ne_apex hp (by cases right <;> cases fourth <;> decide)
  have hw : w ≠ "x" := by
    dsimp [w, spokeStem]
    simp only [String.append_assoc]
    exact prefixed_ne_apex hp (by cases right <;> cases fourth <;> decide)
  have htz : t ≠ z := by
    dsimp [t, z, spokeTip, spokeStem]
    simp only [String.append_assoc]
    exact prefixed_ne (by cases right <;> cases fourth <;> decide)
  have htw : t ≠ w := by
    dsimp [t, w, spokeTip, spokeStem]
    simp only [String.append_assoc]
    exact prefixed_ne (by cases right <;> cases fourth <;> decide)
  have hzw : z ≠ w := prefixed_ne (by decide)
  have blocked (v : String)
      (h : (paletteAdj (lowerSpokeEdges p right fourth) "x" v ||
        paletteAdj (lowerSpokeEdges p right fourth) v "x") = true) : v = w := by
    have he := apex_triangle_edge t z w v [orderedEdge "x" w] ht hz hw h
    simp only [List.mem_singleton, ordered_mem, true_and, Ne.symm hw, false_and, or_false] at he
    exact he
  exact ⟨trianglePools _ r t z w _ u 0 ht hz hw htz htw hzw
    hL hu (by linarith) (by linarith) (by linarith)
    (fun h => (htw (blocked t h)).elim) (fun h => (hzw (blocked z h)).elim) (fun _ => rfl)⟩

end FractionalPlanar.Recursion
