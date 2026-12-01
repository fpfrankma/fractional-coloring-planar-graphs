import FractionalPlanar.Recursion.CentralPalette
import FractionalPlanar.Recursion.LayerEdges
import FractionalPlanar.Recursion.LayerJoin

/-! The first rim attachment to the central triangle of the recursive layer. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

-- “Glue the resulting pentagon colorings to the central triangle by separate
-- permutations within the pools along each shared edge.”
-- This joins the actual central triangle and either labelled rim, preserving
-- all five rim demands, including the terminal, and the other central corner.
theorem central_rim_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (right : Bool) (r u H : ℝ)
    (hr₃ : 3 ≤ r) (hr₄ : r ≤ 33 / 10)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 2 * r - 6)
    (hH₀ : 0 ≤ H) (hH₁ : H ≤ 2 * r - 6)
    (hrec : 3 * H = 8 * r - 27 + 4 * u) :
    let es := triangle (p ++ "a") (p ++ "b") (p ++ "c") ++ rimEdges p right
    ∃ (first : LayerPool es 1 true) (second : LayerPool es (r - 1) false),
      (∀ i : Fin 5, vertexCover first.colors (p ++ rimSuffix right i) = rimOverlap r u H i ∧
        vertexCover second.colors (p ++ rimSuffix right i) = 1 - rimOverlap r u H i) ∧
      vertexCover first.colors (p ++ rimSuffix (!right) 0) = (1-H)/2 ∧
      vertexCover second.colors (p ++ rimSuffix (!right) 0) = 1 - (1-H)/2 := by
  dsimp only
  obtain ⟨central⟩ := labelled_central_palettes p hp r H hr₃ hH₀ (by linarith)
  obtain ⟨left, rightPool, rimCover⟩ :=
    labelled_rim_palettes p hp right r u H hr₃ hr₄ hu₀ hu₁ hH₀ hH₁ hrec
  let a := p ++ "a"
  let d := p ++ rimSuffix right 0
  let other := p ++ rimSuffix (!right) 0
  have shared (v : String) (hv : Incident (triangle (p ++ "a") (p ++ "b") (p ++ "c")) v)
      (hw : Incident (rimEdges p right) v) : v ∈ ["x",a,d] := by
    rcases (central_rim_intersection p v right).mp ⟨hv,hw⟩ with h | h
    · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl h))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr h))
  have hne : a ≠ d := prefixed_ne (by cases right <;> decide)
  have fromEdge (es : List (String × String)) (v w : String)
      (h : orderedEdge v w ∈ es) (hvw : (a = v ∧ d = w) ∨ (a = w ∧ d = v)) :
      paletteAdj es a d = true := by
    apply decide_eq_true
    refine ⟨hne, ?_⟩
    rcases (ordered_mem v w a d).mpr hvw with e | e
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
  have adjC : paletteAdj (triangle (p ++ "a") (p ++ "b") (p ++ "c")) a d = true := by
    cases right
    · apply fromEdge _ a d _ (Or.inl ⟨rfl,rfl⟩)
      exact List.mem_cons.mpr (Or.inl rfl)
    · apply fromEdge _ d a _ (Or.inr ⟨rfl,rfl⟩)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  have adjR : paletteAdj (rimEdges p right) a d = true := by
    apply fromEdge _ a d _ (Or.inl ⟨rfl,rfl⟩)
    change orderedEdge a d ∈ [_, _, _, _, orderedEdge a d]
    simp
  have ca := central.cover a H (by simp [a])
  have cd := central.cover d ((1-H)/2) (by cases right <;> simp [d, rimSuffix])
  have co := central.cover other ((1-H)/2) (by cases right <;> simp [other, rimSuffix])
  have r4 : p ++ rimSuffix right 4 = a := by cases right <;> rfl
  have ca' := rimCover 4
  rw [r4] at ca'
  have cd' := rimCover 0
  change vertexCover left.colors a = H ∧ vertexCover rightPool.colors a = 1-H at ca'
  change vertexCover left.colors d = (1-H)/2 ∧
    vertexCover rightPool.colors d = 1-(1-H)/2 at cd'
  obtain ⟨first, fc, fr⟩ := central.first.joinEdge left a d shared adjC adjR
    (ca.1.trans ca'.1.symm) (cd.1.trans cd'.1.symm)
  obtain ⟨second, sc, sr⟩ := central.second.joinEdge rightPool a d shared adjC adjR
    (ca.2.trans ca'.2.symm) (cd.2.trans cd'.2.symm)
  have rimSupport (i : Fin 5) : Incident (rimEdges p right) (p ++ rimSuffix right i) := by
    apply (incident_palette_rim _ _ _).mpr
    fin_cases i <;> tauto
  have otherSupport : Incident (triangle (p ++ "a") (p ++ "b") (p ++ "c")) other := by
    rw [incident_triangle]
    cases right
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  exact ⟨first, second, fun i => ⟨(fr _ (Or.inr (rimSupport i))).trans (rimCover i).1,
    (sr _ (Or.inr (rimSupport i))).trans (rimCover i).2⟩,
    (fc _ (Or.inr otherSupport)).trans co.1, (sc _ (Or.inr otherSupport)).trans co.2⟩

end FractionalPlanar.Recursion
