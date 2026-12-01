import FractionalPlanar.Recursion.LayerTrianglePalettes

/-! Coupling one pool across the apex and the two endpoints of a rim edge. -/

namespace FractionalPlanar.FractionalColoring

private theorem fixed_head_mass {V : Type*} (cs : List (Color V)) (x : V)
    (vs : List V) (b d : Bool) (p : List Bool)
    (fixed : ∀ c ∈ cs, c.2 x = b) :
    patternMass cs (x :: vs) (d :: p) =
      if d = b then patternMass cs vs p else 0 := by
  by_cases he : d = b
  · subst d
    simp only [if_pos rfl, patternMass, patternPalette]
    apply congrArg paletteCost
    apply List.filter_congr
    intro c hc
    simp [fixed c hc]
  · rw [if_neg he]
    have hempty : patternPalette cs (x :: vs) (d :: p) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      simp [fixed c hc, Ne.symm he]
    simp [patternMass, hempty, paletteCost]

-- “In each pool its two endpoint palettes are disjoint and have the required
-- sizes, so the permutations exist.” The common apex has fixed membership.
theorem apex_edge_pattern_masses {V : Type*} (left right : List (Color V))
    (x a d : V) (b : Bool)
    (cost : paletteCost left = paletteCost right)
    (coverA : vertexCover left a = vertexCover right a)
    (coverD : vertexCover left d = vertexCover right d)
    (disjL : ∀ c ∈ left, c.2 a = true → c.2 d = false)
    (disjR : ∀ c ∈ right, c.2 a = true → c.2 d = false)
    (fixedL : ∀ c ∈ left, c.2 x = b) (fixedR : ∀ c ∈ right, c.2 x = b) :
    ∀ p, patternMass left [x,a,d] p = patternMass right [x,a,d] p := by
  rintro (_ | ⟨head, tail⟩)
  · simp [patternMass, patternPalette, paletteCost]
  · rw [fixed_head_mass left x [a,d] b head tail fixedL,
      fixed_head_mass right x [a,d] b head tail fixedR,
      edge_pattern_masses left right a d cost coverA coverD disjL disjR tail]

end FractionalPlanar.FractionalColoring

namespace FractionalPlanar.Recursion

open FractionalColoring

-- “In each pool its two endpoint palettes are disjoint and have the required
-- sizes, so the permutations exist.” Whole-pool gluing with the shared apex
-- included in the boundary.
theorem couple_layer_apex_edge {es : List (String × String)} {m : ℝ} {b : Bool}
    (left : LayerPool es m b) (right : List (Color String))
    (L R : String → Prop) (adjR : String → String → Bool) (a d : String)
    (shared : ∀ v, L v → R v → v ∈ ["x",a,d])
    (mass : paletteCost right = m)
    (coverA : vertexCover left.colors a = vertexCover right a)
    (coverD : vertexCover left.colors d = vertexCover right d)
    (adL : paletteAdj es a d = true) (adR : adjR a d = true)
    (valid : ∀ c ∈ right, 0 ≤ c.1 ∧ WeightedIndependence.Independent adjR c.2)
    (fixed : ∀ c ∈ right, c.2 "x" = b)
    (edgeL : ∀ u v, paletteAdj es u v = true → L u ∧ L v)
    (edgeR : ∀ u v, adjR u v = true → R u ∧ R v) :
    ∃ colors : List (Color String), paletteCost colors = m ∧
      (∀ c ∈ colors, 0 ≤ c.1 ∧ WeightedIndependence.Independent
        (fun u v => paletteAdj es u v || adjR u v) c.2) ∧
      (∀ v, L v → vertexCover colors v = vertexCover left.colors v) ∧
      ∀ v, R v → vertexCover colors v = vertexCover right v := by
  have hm := apex_edge_pattern_masses left.colors right "x" a d b
    (left.cost.trans mass.symm) coverA coverD
    (fun c hc => (left.valid c hc).2 _ _ adL) (fun c hc => (valid c hc).2 _ _ adR)
    left.apex_mem fixed
  simpa only [left.cost] using couple_palette_pool left.colors right L R
    (paletteAdj es) adjR ["x",a,d] shared hm left.valid valid edgeL edgeR

end FractionalPlanar.Recursion
