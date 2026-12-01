import FractionalPlanar.Recursion.BaseDeletionOrder
import FractionalPlanar.Recursion.SkeletonDeletionOrder

namespace FractionalPlanar.Recursion

/-- C4/C5. “Removing x leaves outerplanar pieces attached at single vertices
to the outerplane core.” The full recursive deletion has a bounded injective
cyclic rank on every surviving label and no alternating retained edges. -/
theorem recursive_deletion_order (j : Nat) (p : String) :
    HasDeletionOrder (recursion j p) := by
  induction j generalizing p with
  | zero => exact base_deletion_order p
  | succ j ih => exact deletion_order_step j p (skeleton_deletion_order p) (fun c => ih _)

end FractionalPlanar.Recursion
