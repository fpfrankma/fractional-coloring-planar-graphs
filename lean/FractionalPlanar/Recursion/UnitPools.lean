import FractionalPlanar.Recursion.TerminalJoin

/-! Two-pool palettes with unit coverage on the actual incident support. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

/-- Two pools with complementary covers on every incident vertex. -/
structure UnitPools (es : List (String × String)) (r : ℝ) where
  first : LayerPool es 1 true
  second : LayerPool es (r - 1) false
  unit : ∀ v, Incident es v →
    vertexCover first.colors v + vertexCover second.colors v = 1

-- “Identify the palettes at x,z by a permutation in each pool.”
-- Unit total cover makes matching one terminal cover suffice for both pools.
theorem UnitPools.joinTerminal {E F : List (String × String)} {r : ℝ}
    (left : UnitPools E r) (right : UnitPools F r) (a : String)
    (ha : Incident E a) (hb : Incident F a)
    (shared : ∀ v, Incident E v → Incident F v → v = "x" ∨ v = a)
    (cover : vertexCover left.first.colors a = vertexCover right.first.colors a) :
    ∃ out : UnitPools (E ++ F) r,
      (∀ v, Incident E v → vertexCover out.first.colors v = vertexCover left.first.colors v) ∧
      ∀ v, Incident F v → vertexCover out.first.colors v = vertexCover right.first.colors v := by
  obtain ⟨f, fl, fr⟩ := left.first.joinTerminal right.first a shared cover
  obtain ⟨s, sl, sr⟩ := left.second.joinTerminal right.second a shared (by
    linarith [left.unit a ha, right.unit a hb])
  refine ⟨⟨f,s,?_⟩, fun v h => fl v (Or.inr h), fun v h => fr v (Or.inr h)⟩
  intro v hv
  rcases incident_append.mp hv with h | h
  · rw [fl v (Or.inr h), sl v (Or.inr h)]
    exact left.unit v h
  · rw [fr v (Or.inr h), sr v (Or.inr h)]
    exact right.unit v h

end FractionalPlanar.Recursion
