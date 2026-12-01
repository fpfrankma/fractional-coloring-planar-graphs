import FractionalPlanar.Recursion.SkeletonParent
import FractionalPlanar.Recursion.DeletionCyclicOrder

namespace FractionalPlanar.Recursion

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def skeletonDarts : List (Fin 26 × Fin 26) :=
  numberedEdges.flatMap fun (u, v) =>
    [(Fin.ofNat 26 u, Fin.ofNat 26 v),
     (Fin.ofNat 26 v, Fin.ofNat 26 u)]

/-- C4/C5 recursive layer. “Removing x leaves outerplanar pieces attached at
single vertices to the outerplane core.” First occurrences in the child-free
exterior walk give a nonalternating cyclic order on its exact labelled
deletion at every prefix. -/
theorem skeleton_deletion_order (p : String) : HasDeletionOrder (skeleton p) := by
  refine deletion_order_of_numbered_darts (fun i : Fin 26 => layerLabel p i.val)
    (layerLabel_injective p) _ skeletonDarts (exterior.eraseDups.map (Fin.ofNat 26))
    ?_ ?_ rfl ?_
  · exact (skeleton_dart_transport p).1
  · decide +kernel
  · decide +kernel

end FractionalPlanar.Recursion
