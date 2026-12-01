import FractionalPlanar.Recursion.ManuscriptClass
import Mathlib.Data.EReal.Basic

/-! The supremum lower bound obtained from the recursive family. -/

namespace FractionalPlanar.Recursion

open FractionalColoring Filter
open scoped Topology

/-- Fractional chromatic numbers in the manuscript's outerplanar-deletion class. -/
def manuscriptValues : Set ℝ :=
  {r | ∃ (V : Type) (G : SimpleGraph V), InManuscriptClass G ∧ graphNumber G = r}

/-- Fractional chromatic numbers of all finite simple planar graphs without
four-cycles. The drawing predicate uses the arc definition of planarity. -/
def planarFourCycleFreeValues : Set ℝ :=
  {r | ∃ (V : Type) (G : SimpleGraph V),
    Finite V ∧ HasPlanarArcDrawing G ∧ FourCycleFree G ∧ graphNumber G = r}

private theorem ratio_mem_manuscriptValues (j : ℕ) : ratio j ∈ manuscriptValues :=
  ⟨_, recursiveGraph j, recursive_in_class_exact j⟩

private theorem manuscriptValues_subset : manuscriptValues ⊆ planarFourCycleFreeValues := by
  rintro r ⟨V, G, ⟨hf, hp, hc, _⟩, hr⟩
  exact ⟨V, G, hf, hp, hc, hr⟩

private theorem ratio_limit_le_extended_sup {values : Set ℝ}
    (h : ∀ j, ratio j ∈ values) :
    ((33 / 10 : ℝ) : EReal) ≤ sSup (Real.toEReal '' values) := by
  have upper (j : ℕ) : ((ratio j : ℝ) : EReal) ≤ sSup (Real.toEReal '' values) :=
    le_sSup ⟨ratio j, h j, rfl⟩
  generalize he : sSup (Real.toEReal '' values) = r
  rw [he] at upper
  induction r using EReal.rec with
  | bot => exact (EReal.coe_ne_bot _ (le_bot_iff.mp (upper 0))).elim
  | coe a =>
    apply EReal.coe_le_coe_iff.mpr
    exact le_of_tendsto ratio_tendsto (Eventually.of_forall fun j =>
      EReal.coe_le_coe_iff.mp (upper j))
  | top => exact le_top

/-- “The supremum ... with an outerplanar vertex deletion is at least 33/10.”
Here the supremum is on the extended real line. -/
theorem manuscript_supremum_lower :
    ((33 / 10 : ℝ) : EReal) ≤ sSup (Real.toEReal '' manuscriptValues) :=
  ratio_limit_le_extended_sup ratio_mem_manuscriptValues

/-- C4 and C5: “The full class thus has supremum at least 33/10.”
Here the supremum is on the extended real line. -/
theorem full_class_supremum_lower :
    ((33 / 10 : ℝ) : EReal) ≤ sSup (Real.toEReal '' planarFourCycleFreeValues) :=
  ratio_limit_le_extended_sup (fun j => manuscriptValues_subset (ratio_mem_manuscriptValues j))

/-- “The supremum ... with an outerplanar vertex deletion is at least 33/10.”
The real supremum formulation requires an upper bound on the class. -/
theorem manuscript_real_supremum_lower (bounded : BddAbove manuscriptValues) :
    (33 / 10 : ℝ) ≤ sSup manuscriptValues :=
  ratio_le_sSup _ bounded (fun j => ⟨_, ratio_mem_manuscriptValues j, le_rfl⟩)

/-- C4 and C5: “The full class thus has supremum at least 33/10.”
The real supremum formulation requires an upper bound on the class. -/
theorem full_class_real_supremum_lower (bounded : BddAbove planarFourCycleFreeValues) :
    (33 / 10 : ℝ) ≤ sSup planarFourCycleFreeValues :=
  ratio_le_sSup _ bounded
    (fun j => ⟨_, manuscriptValues_subset (ratio_mem_manuscriptValues j), le_rfl⟩)

end FractionalPlanar.Recursion
