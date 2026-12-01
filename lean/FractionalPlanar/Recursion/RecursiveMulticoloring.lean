import FractionalPlanar.Multicoloring
import FractionalPlanar.Recursion.RecursivePaletteNumber

/-! The all-depth exact ratio in terms of ordinary multicolorings. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

-- “χ_f(B_j) = (33·4^j−27·3^j)/(10·4^j−8·3^j).”
-- The support and Boolean adjacency present recursiveGraph via recursiveAdj_iff.
theorem recursive_multicoloring_eq (j : ℕ) :
    multicoloringNumber (vertexSupport j).toList (recursiveAdj j) =
      (33 * 4^j - 27 * 3^j : ℝ) / (10 * 4^j - 8 * 3^j) := by
  have loopless (v : String) (_ : v ∈ (vertexSupport j).toList) :
      recursiveAdj j v v = false := by simp [recursiveAdj]
  exact (multicoloringNumber_eq _ _ loopless).trans (recursive_fractional_eq j)

end FractionalPlanar.Recursion
