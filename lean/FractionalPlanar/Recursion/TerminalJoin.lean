import FractionalPlanar.Recursion.LayerJoin

/-! Fixed-apex gluing along one additional shared vertex. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

private theorem terminal_masses (cs : List (Color String)) (a : String) (b : Bool)
    (fixed : ∀ c ∈ cs, c.2 "x" = b) (d e : Bool) :
    patternMass cs ["x", a] [d,e] =
      if d = b then (if e then vertexCover cs a else paletteCost cs - vertexCover cs a)
      else 0 := by
  induction cs with
  | nil => simp [patternMass, patternPalette, paletteCost, vertexCover]
  | cons c cs ih =>
    have hx := fixed c List.mem_cons_self
    have ht : ∀ z ∈ cs, z.2 "x" = b := fun z hz => fixed z (List.mem_cons_of_mem _ hz)
    have h := ih ht
    simp only [patternMass, patternPalette] at h ⊢
    cases b <;> cases d <;> cases e <;> cases ha : c.2 a <;>
      simp [hx, ha, paletteCost, vertexCover] at h ⊢ <;> linarith

-- “Identify the palettes at x,z by a permutation in each pool.”
-- The two actual supports may share the apex and the attachment terminal.
theorem LayerPool.joinTerminal {E F : List (String × String)} {m : ℝ} {b : Bool}
    (left : LayerPool E m b) (right : LayerPool F m b) (a : String)
    (shared : ∀ v, Incident E v → Incident F v → v = "x" ∨ v = a)
    (cover : vertexCover left.colors a = vertexCover right.colors a) :
    ∃ out : LayerPool (E ++ F) m b,
      (∀ v, v = "x" ∨ Incident E v → vertexCover out.colors v = vertexCover left.colors v) ∧
      ∀ v, v = "x" ∨ Incident F v → vertexCover out.colors v = vertexCover right.colors v := by
  apply left.joinPatterns right [a]
  · intro v hv hw
    rcases shared v hv hw with rfl | rfl <;> simp
  · intro p
    rcases p with _ | ⟨d, _ | ⟨e, _ | ⟨f, ps⟩⟩⟩
    · simp [patternMass, patternPalette, paletteCost]
    · simp [patternMass, patternPalette, paletteCost]
    · rw [terminal_masses _ _ _ left.apex_mem, terminal_masses _ _ _ right.apex_mem,
        left.cost, right.cost, cover]
    · simp [patternMass, patternPalette, paletteCost]

end FractionalPlanar.Recursion
