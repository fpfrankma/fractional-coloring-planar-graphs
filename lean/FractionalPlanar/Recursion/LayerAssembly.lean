import Mathlib.Data.Multiset.AddSub
import FractionalPlanar.Recursion.LayerTransport

/-! The four-child decomposition as a permutation of edge lists, including
multiplicities. This is the edge-side input to the Euler calculation. -/

namespace FractionalPlanar.Recursion

private theorem collect_children {V : Type} (A a B b C c D d : List V) :
    (A ++ a ++ B ++ b ++ C ++ c ++ D ++ d).Perm
      (A ++ B ++ C ++ D ++ a ++ b ++ c ++ d) := by
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  classical
  rw [Multiset.ext]
  intro x
  simp only [Multiset.count_add]
  omega

/-- C4/C5 construction: “Replace each indirect spoke inside its own thin disk
by its cofacial D_j copy, preserving both incident sectors at its terminals.”
The recursive edge list is the union with multiplicities of the child-free
layer and the four full children, each at its designated prefix. -/
theorem recursion_layer_edge_perm (j : Nat) (p : String) :
    (recursion (j + 1) p).Perm
      (skeleton p ++ recursion j (p ++ Copy.prefix .b2) ++
        recursion j (p ++ Copy.prefix .b4) ++ recursion j (p ++ Copy.prefix .c2) ++
        recursion j (p ++ Copy.prefix .c4)) := by
  rw [recursion, layer_expanded p (recursion j), skeleton, layer_expanded p (fun _ => [])]
  simp only [Copy.prefix, List.append_nil]
  simpa only [List.append_assoc] using collect_children
    (triangle (p ++ "a") (p ++ "b") (p ++ "c") ++
      triangle (p ++ "b") (p ++ "Bv1") (p ++ "By1") ++
      [orderedEdge "x" (p ++ "By1")] ++
      triangle (p ++ "Bv1") (p ++ "Bv2") (p ++ "By2") ++
      triangle (p ++ "By2") ((p ++ "BD2") ++ "_a") (p ++ "BD2w") ++
      [orderedEdge "x" (p ++ "BD2w")])
    (recursion j (p ++ "BD2_"))
    (triangle (p ++ "Bv2") (p ++ "Bv3") (p ++ "By3") ++
      [orderedEdge "x" (p ++ "By3")] ++
      triangle (p ++ "Bv3") (p ++ "a") (p ++ "By4") ++
      triangle (p ++ "By4") ((p ++ "BD4") ++ "_a") (p ++ "BD4w") ++
      [orderedEdge "x" (p ++ "BD4w")])
    (recursion j (p ++ "BD4_"))
    (triangle (p ++ "c") (p ++ "Cv1") (p ++ "Cy1") ++
      [orderedEdge "x" (p ++ "Cy1")] ++
      triangle (p ++ "Cv1") (p ++ "Cv2") (p ++ "Cy2") ++
      triangle (p ++ "Cy2") ((p ++ "CD2") ++ "_a") (p ++ "CD2w") ++
      [orderedEdge "x" (p ++ "CD2w")])
    (recursion j (p ++ "CD2_"))
    (triangle (p ++ "Cv2") (p ++ "Cv3") (p ++ "Cy3") ++
      [orderedEdge "x" (p ++ "Cy3")] ++
      triangle (p ++ "Cv3") (p ++ "a") (p ++ "Cy4") ++
      triangle (p ++ "Cy4") ((p ++ "CD4") ++ "_a") (p ++ "CD4w") ++
      [orderedEdge "x" (p ++ "CD4w")])
    (recursion j (p ++ "CD4_"))

/-- C4/C5 construction, Euler edge input: the child-free layer contributes
47 edges beyond the four recursive lists. The count is for list entries. -/
theorem recursion_layer_edge_length (j : Nat) (p : String) :
    (recursion (j + 1) p).length =
      47 + (recursion j (p ++ Copy.prefix .b2)).length +
        (recursion j (p ++ Copy.prefix .b4)).length +
        (recursion j (p ++ Copy.prefix .c2)).length +
        (recursion j (p ++ Copy.prefix .c4)).length := by
  have hs : (skeleton p).length = 47 := by
    rw [skeleton, layer_expanded]
    simp only [triangle, List.length_append, List.length_cons, List.length_nil]
  simpa only [List.length_append, hs] using (recursion_layer_edge_perm j p).length_eq

end FractionalPlanar.Recursion
