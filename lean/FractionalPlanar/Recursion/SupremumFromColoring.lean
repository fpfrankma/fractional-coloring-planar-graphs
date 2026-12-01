import FractionalPlanar.ColoringFractionalBound
import FractionalPlanar.Recursion.ManuscriptSupremum

/-! Transfer uniform ordinary coloring bounds to the real supremum statements. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

/-- C4 and C5: “The full class thus has supremum at least 33/10.”
An ordinary coloring bound for all graphs in the class yields the real
supremum lower bound and gives a common upper bound for its defining set. -/
theorem full_class_real_supremum_from_coloring (k : ℕ)
    (color : ∀ (V : Type) (G : SimpleGraph V), Finite V →
      HasPlanarArcDrawing G → FourCycleFree G → G.Colorable k) :
    (k : ℝ) ∈ upperBounds planarFourCycleFreeValues ∧
      (33 / 10 : ℝ) ≤ sSup planarFourCycleFreeValues := by
  have h : (k : ℝ) ∈ upperBounds planarFourCycleFreeValues := by
    rintro r ⟨V, G, hf, hp, hc, rfl⟩
    exact graphNumber_le_of_colorable (color V G hf hp hc)
  exact ⟨h, full_class_real_supremum_lower ⟨_, h⟩⟩

/-- “The supremum ... with an outerplanar vertex deletion is at least 33/10.”
This is the real formulation conditional on a common ordinary coloring
bound for the outerplanar-deletion class. -/
theorem manuscript_real_supremum_from_coloring (k : ℕ)
    (color : ∀ (V : Type) (G : SimpleGraph V), InManuscriptClass G → G.Colorable k) :
    (k : ℝ) ∈ upperBounds manuscriptValues ∧
      (33 / 10 : ℝ) ≤ sSup manuscriptValues := by
  have h : (k : ℝ) ∈ upperBounds manuscriptValues := by
    rintro r ⟨V, G, hG, rfl⟩
    exact graphNumber_le_of_colorable (color V G hG)
  exact ⟨h, manuscript_real_supremum_lower ⟨_, h⟩⟩

end FractionalPlanar.Recursion
