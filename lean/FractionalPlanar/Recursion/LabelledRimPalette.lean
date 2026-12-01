import FractionalPlanar.Recursion.EarPalette

/-! Transfer the five-vertex palettes to the two named rims of a recursion layer. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

private def rimIndexEdges : List (Fin 5 × Fin 5) :=
  [(0,1), (1,2), (2,3), (3,4), (4,0)]

/-- The four path edges and the closing central-triangle edge of a labelled rim. -/
def rimEdges (p : String) (right : Bool) : List (String × String) :=
  rimIndexEdges.map fun (i,j) => orderedEdge (p ++ rimSuffix right i) (p ++ rimSuffix right j)

private theorem rim_index_adj (i j : Fin 5) :
    (i,j) ∈ rimIndexEdges ∨ (j,i) ∈ rimIndexEdges → pentagonAdj i j = true := by
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def rimColor (label : Fin 5 → String) (b : Bool)
    (c : Color (Fin 5)) : Color String := by
  classical
  exact (c.1, fun v => if v = "x" then b else decide (∃ i, label i = v ∧ c.2 i = true))

private theorem rim_color_at (label : Fin 5 → String) (hinj : Function.Injective label)
    (hx : ∀ i, label i ≠ "x") (b : Bool) (c : Color (Fin 5)) (i : Fin 5) :
    (rimColor label b c).2 (label i) = c.2 i := by
  simp only [rimColor, if_neg (hx i)]
  have he : (∃ j, label j = label i ∧ c.2 j = true) ↔ c.2 i = true :=
    ⟨fun ⟨j, hj, hc⟩ => hinj hj ▸ hc, fun hc => ⟨i, rfl, hc⟩⟩
  cases hi : c.2 i <;> simp [he, hi]

private theorem rim_color_cover (label : Fin 5 → String) (hinj : Function.Injective label)
    (hx : ∀ i, label i ≠ "x") (b : Bool) (cs : List (Color (Fin 5))) (i : Fin 5) :
    vertexCover (cs.map (rimColor label b)) (label i) = vertexCover cs i := by
  simp only [vertexCover, List.map_map, Function.comp_def, rim_color_at label hinj hx]
  rfl

-- “Hence both pools satisfy the odd-cycle demand lemma in the companion
-- manuscript.” These are the palettes on the actual rim labels, with
-- fixed apex membership supplied in each pool.
theorem labelled_rim_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (right : Bool) (r u H : ℝ)
    (hr₃ : 3 ≤ r) (hr₄ : r ≤ 33 / 10)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 2 * r - 6)
    (hH₀ : 0 ≤ H) (hH₁ : H ≤ 2 * r - 6)
    (hrec : 3 * H = 8 * r - 27 + 4 * u) :
    ∃ (first : LayerPool (rimEdges p right) 1 true)
      (second : LayerPool (rimEdges p right) (r - 1) false),
      ∀ i : Fin 5, vertexCover first.colors (p ++ rimSuffix right i) = rimOverlap r u H i ∧
        vertexCover second.colors (p ++ rimSuffix right i) = 1 - rimOverlap r u H i := by
  let label (i : Fin 5) := p ++ rimSuffix right i
  have hinj : Function.Injective label := by
    intro i j h
    by_contra hn
    have hd : rimSuffix right i ≠ rimSuffix right j := by
      fin_cases i <;> fin_cases j <;> cases right <;> first | contradiction | decide
    exact prefixed_ne hd h
  have hx (i : Fin 5) : label i ≠ "x" :=
    prefixed_ne_apex hp (by fin_cases i <;> cases right <;> decide)
  have lifted (cs : List (Color (Fin 5))) (m : ℝ) (b : Bool) (hm : paletteCost cs = m)
      (hv : ∀ c ∈ cs, 0 ≤ c.1 ∧ WeightedIndependence.Independent pentagonAdj c.2) :
      ∃ pool : LayerPool (rimEdges p right) m b,
        ∀ i, vertexCover pool.colors (label i) = vertexCover cs i := by
    refine ⟨⟨cs.map (rimColor label b), ?_, ?_, ?_⟩, rim_color_cover label hinj hx b cs⟩
    · simpa [paletteCost, List.map_map, Function.comp_def, rimColor] using hm
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      refine ⟨(hv c hc).1, ?_⟩
      intro v w he hmem
      have he' := (of_decide_eq_true he).2
      have liftEdge {v w : String} (h : (v,w) ∈ rimEdges p right) :
          ∃ i j, v = label i ∧ w = label j ∧ pentagonAdj i j = true := by
        obtain ⟨⟨i,j⟩, hij, hmapped⟩ := List.mem_map.mp h
        change orderedEdge (label i) (label j) = (v,w) at hmapped
        rcases (ordered_mem (label i) (label j) v w).mp
          (Or.inl hmapped.symm) with hs | hs
        · exact ⟨i,j,hs.1,hs.2,rim_index_adj i j (Or.inl hij)⟩
        · exact ⟨j,i,hs.1,hs.2,rim_index_adj j i (Or.inr hij)⟩
      have hmatch : ∃ i j, v = label i ∧ w = label j ∧ pentagonAdj i j = true := by
        rcases he' with he' | he'
        · exact liftEdge he'
        · obtain ⟨i,j,hi,hj,hij⟩ := liftEdge he'
          exact ⟨j,i,hj,hi,by simpa [pentagonAdj, or_comm] using hij⟩
      obtain ⟨i,j,rfl,rfl,hij⟩ := hmatch
      rw [rim_color_at label hinj hx] at hmem ⊢
      exact (hv c hc).2 i j hij hmem
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      simp [rimColor]
  obtain ⟨cs, ds, hc, hd, hvc, hvd, covers⟩ :=
    recursive_rim_palettes r u H hr₃ hr₄ hu₀ hu₁ hH₀ hH₁ hrec
  obtain ⟨first, hf⟩ := lifted cs 1 true hc hvc
  obtain ⟨second, hs⟩ := lifted ds (r - 1) false hd hvd
  exact ⟨first, second, fun i => ⟨(hf i).trans (covers i).1, (hs i).trans (covers i).2⟩⟩

end FractionalPlanar.Recursion
