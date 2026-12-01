import FractionalPlanar.Recursion.LowerSpokePalette
import FractionalPlanar.Recursion.RecursiveRimPalette

/-! The eight labelled ear triangles and the four direct apex edges. -/

namespace FractionalPlanar.Recursion

/-- Vertex suffixes along either four-edge rim path. -/
def rimSuffix (right : Bool) (i : Fin 5) : String :=
  ![if right then "c" else "b", rimSide right ++ "v1",
    rimSide right ++ "v2", rimSide right ++ "v3", "a"] i

/-- Suffix of the tip on a path edge, in order from the nonterminal corner. -/
def earSuffix (right : Bool) (i : Fin 4) : String :=
  rimSide right ++ "y" ++ toString (i.val + 1)

/-- The triangle and, for the first and third tips, the direct edge to x. -/
def earEdges (p : String) (right : Bool) (i : Fin 4) : List (String × String) :=
  let y := p ++ earSuffix right i
  triangle (p ++ rimSuffix right i.castSucc) (p ++ rimSuffix right i.succ) y ++
    (if i.val % 2 = 0 then [orderedEdge "x" y] else [])

/-- The overlap assigned to an ear tip. -/
noncomputable def earOverlap (r u : ℝ) (i : Fin 4) : ℝ :=
  if i.val % 2 = 0 then 0 else 4-r-u

-- “For a direct ear tip use overlap zero, and for an indirect tip use L_k.
-- Each ear triangle has first-pool total A or 1, respectively.”
theorem labelled_ear_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (right : Bool) (i : Fin 4) (r u H : ℝ)
    (hr₃ : 3 ≤ r) (hr₄ : r ≤ 33 / 10)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 2*r-6) (hH₀ : 0 ≤ H) (hH₁ : H ≤ 2*r-6)
    (hrec : 3*H = 8*r-27+4*u) :
    Nonempty (TrianglePalettes (earEdges p right i) r
      [(p ++ rimSuffix right i.castSucc, rimOverlap r u H i.castSucc),
       (p ++ rimSuffix right i.succ, rimOverlap r u H i.succ),
       (p ++ earSuffix right i, earOverlap r u i)]) := by
  let a := p ++ rimSuffix right i.castSucc
  let d := p ++ rimSuffix right i.succ
  let y := p ++ earSuffix right i
  have ha : a ≠ "x" := prefixed_ne_apex hp (by fin_cases i <;> cases right <;> decide)
  have hd : d ≠ "x" := prefixed_ne_apex hp (by fin_cases i <;> cases right <;> decide)
  have hy : y ≠ "x" := prefixed_ne_apex hp (by fin_cases i <;> cases right <;> decide)
  have had : a ≠ d := prefixed_ne (by fin_cases i <;> cases right <;> decide)
  have hay : a ≠ y := prefixed_ne (by fin_cases i <;> cases right <;> decide)
  have hdy : d ≠ y := prefixed_ne (by fin_cases i <;> cases right <;> decide)
  have blocked (v : String)
      (h : (paletteAdj (earEdges p right i) "x" v ||
        paletteAdj (earEdges p right i) v "x") = true) :
      v = y ∧ i.val % 2 = 0 := by
    have hm := apex_triangle_edge a d y v
      (if i.val % 2 = 0 then [orderedEdge "x" y] else []) ha hd hy h
    by_cases hi : i.val % 2 = 0
    · simp only [hi, if_true, List.mem_singleton, ordered_mem, true_and, Ne.symm hy,
        false_and, or_false] at hm
      exact ⟨hm, hi⟩
    · simp [hi] at hm
  refine ⟨trianglePools _ r a d y _ _ _ ha hd hy had hay hdy ?_ ?_ ?_ ?_ ?_
    (fun h => (hay (blocked a h).1).elim) (fun h => (hdy (blocked d h).1).elim)
    (fun h => if_pos (blocked y h).2)⟩
  all_goals fin_cases i <;> norm_num [rimOverlap, earOverlap] <;> linarith

end FractionalPlanar.Recursion
