import FractionalPlanar.GraphFractionalColoring
import FractionalPlanar.Recursion.RecipeMatch
import FractionalPlanar.Recursion.RecursiveDeletionDrawing
import FractionalPlanar.Recursion.RecursiveFourCycles
import FractionalPlanar.Recursion.RecursiveMulticoloring

/-! The recursive family in the manuscript's geometric graph class. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

/-- The class in the manuscript. The outerplane drawing is of the subgraph
induced by the complement of one vertex. -/
def InManuscriptClass {V : Type} (G : SimpleGraph V) : Prop :=
  Finite V ∧ HasPlanarArcDrawing G ∧ FourCycleFree G ∧
    ∃ x : V, HasOuterplaneDrawing (G.comap (Subtype.val : {v : V // v ≠ x} → V))

/-- C4: “The simple planar four-cycle-free graphs B_j ... have an outerplanar
vertex deletion and χ_f(B_j) = (33·4^j−27·3^j)/(10·4^j−8·3^j).” -/
theorem recursive_in_class_exact (j : ℕ) :
    InManuscriptClass (recursiveGraph j) ∧ graphNumber (recursiveGraph j) = ratio j := by
  obtain ⟨ends, drawing, hAdj⟩ := recursiveGraph_planarArcs j
  have hx : "x" ∈ vertexSupport j := by
    simpa only [vertexSupport, List.mem_toFinset, List.mem_flatMap, Prod.exists,
      Incident, List.mem_cons, List.not_mem_nil, or_false] using (recursion_terminals j "").1
  let x : vertexSupport j := ⟨"x", hx⟩
  refine ⟨⟨inferInstance, ⟨_, ends, drawing, hAdj⟩, recursive_no_four_cycle j, x, ?_⟩, ?_⟩
  · have h (v : vertexSupport j) : (v ≠ x) = (v.val ≠ "x") :=
      propext (not_congr Subtype.ext_iff)
    have hfun : (fun v => v ≠ x) = (fun v : vertexSupport j => v.val ≠ "x") := funext h
    exact Eq.mp (congrArg (fun p : vertexSupport j → Prop =>
      HasOuterplaneDrawing ((recursiveGraph j).comap (Subtype.val : Subtype p → vertexSupport j)))
      hfun.symm) (recursive_deletion_outerplane j "")
  · let e : vertexSupport j ≃ {v // v ∈ (vertexSupport j).toList} :=
      { toFun := fun v => ⟨v.val, Finset.mem_toList.mpr v.property⟩
        invFun := fun v => ⟨v.val, Finset.mem_toList.mp v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    unfold graphNumber
    rw [graphMulticoloringCosts_eq _ _ (recursiveAdj j) e
      (fun u v => (recursiveAdj_iff j u v).symm)]
    exact recursive_multicoloring_eq j

end FractionalPlanar.Recursion
