import FractionalPlanar.Recursion.LayerTrianglePalettes

/-! The central triangle in the matching-palette recipe. -/

namespace FractionalPlanar.Recursion

-- “In B_{k+1} put H=u_{k+1}, B=(1−H)/2, and assign overlaps H,B,B at a,b,c.”
theorem labelled_central_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (r H : ℝ) (hr : 3 ≤ r) (hH : 0 ≤ H) (hH' : H ≤ 1) :
    Nonempty (TrianglePalettes (triangle (p ++ "a") (p ++ "b") (p ++ "c")) r
      [(p ++ "a", H), (p ++ "b", (1-H)/2), (p ++ "c", (1-H)/2)]) := by
  have ha : p ++ "a" ≠ "x" := prefixed_ne_apex hp (by decide)
  have hb : p ++ "b" ≠ "x" := prefixed_ne_apex hp (by decide)
  have hc : p ++ "c" ≠ "x" := prefixed_ne_apex hp (by decide)
  have noedge (v : String) (h : (paletteAdj (triangle (p ++ "a") (p ++ "b") (p ++ "c")) "x" v ||
      paletteAdj (triangle (p ++ "a") (p ++ "b") (p ++ "c")) v "x") = true) : False := by
    have he := apex_triangle_edge _ _ _ v [] ha hb hc (by simpa using h)
    simp at he
  exact ⟨trianglePools _ r _ _ _ H _ _ ha hb hc
    (prefixed_ne (by decide)) (prefixed_ne (by decide)) (prefixed_ne (by decide))
    hH (by linarith) (by linarith) (by linarith) (by linarith)
    (fun h => (noedge _ h).elim) (fun h => (noedge _ h).elim) (fun h => (noedge _ h).elim)⟩

end FractionalPlanar.Recursion
