import FractionalPlanar.Multicoloring
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Fractional chromatic numbers for finite simple graphs. -/

namespace FractionalPlanar.FractionalColoring

/-- The costs of ordinary multicolorings of a simple graph, given as palette
size divided by the positive common number of colors per vertex. -/
def graphMulticoloringCosts {V : Type} (G : SimpleGraph V) : Set ℝ :=
  {r | ∃ a b : ℕ, 0 < b ∧
    (∃ labels : V → Finset (Fin a), (∀ v, (labels v).card = b) ∧
      ∀ u v, G.Adj u v → Disjoint (labels u) (labels v)) ∧ (a : ℝ) / b = r}

/-- For finite simple graphs this is the usual fractional chromatic number,
the infimum of ratios of ordinary multicolorings of positive demand. -/
noncomputable def graphNumber {V : Type} (G : SimpleGraph V) : ℝ :=
  sInf (graphMulticoloringCosts G)

/-- Changing vertex representation along an adjacency-preserving equivalence
preserves all multicoloring ratios. -/
theorem graphMulticoloringCosts_eq {V W : Type} (G : SimpleGraph V)
    (vertices : List W) (adj : W → W → Bool)
    (e : V ≃ {w // w ∈ vertices})
    (he : ∀ u v, G.Adj u v ↔ adj (e u).val (e v).val = true) :
    graphMulticoloringCosts G = multicoloringCosts vertices adj := by
  ext r
  constructor
  · rintro ⟨a, b, hb, ⟨labels, hcard, hdisj⟩, hr⟩
    refine ⟨a, b, hb, ⟨labels ∘ e.symm, fun v => hcard _, ?_⟩, hr⟩
    intro u v huv
    apply hdisj
    apply (he _ _).mpr
    simpa using huv
  · rintro ⟨a, b, hb, ⟨labels, hcard, hdisj⟩, hr⟩
    exact ⟨a, b, hb, ⟨labels ∘ e, fun v => hcard _, fun u v huv =>
      hdisj _ _ ((he _ _).mp huv)⟩, hr⟩

end FractionalPlanar.FractionalColoring
