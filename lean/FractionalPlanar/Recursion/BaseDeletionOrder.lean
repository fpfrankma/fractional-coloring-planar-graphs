import FractionalPlanar.Recursion.BaseNumbering
import FractionalPlanar.Recursion.DeletionCyclicOrder

namespace FractionalPlanar.Recursion

private def baseDarts : List (Fin 8 × Fin 8) :=
  baseNumberedEdges.flatMap fun (u, v) =>
    [(Fin.ofNat 8 u, Fin.ofNat 8 v), (Fin.ofNat 8 v, Fin.ofNat 8 u)]

/-- C4/C5 base case. “Deleting x leaves a pentagon with a triangular ear
on each of two edges.” Its numbered exterior gives a nonalternating
cyclic order on the exact labelled base deletion at every prefix. -/
theorem base_deletion_order (p : String) : HasDeletionOrder (recursion 0 p) := by
  refine deletion_order_of_numbered_darts (fun i : Fin 8 => baseLabel p i.val)
    (baseLabel_injective p) _ baseDarts (baseExterior.map (Fin.ofNat 8)) ?_ ?_ rfl ?_
  · exact (base_cofacial_embedding p).2.2.2.2.2
  · decide +kernel
  · decide +kernel

end FractionalPlanar.Recursion
