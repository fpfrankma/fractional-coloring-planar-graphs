import FractionalPlanar.CombinatorialEmbedding
import FractionalPlanar.Recursion.Recursion

/-! Numbered oriented face certificates for the base graph of the recursion. -/

namespace FractionalPlanar.Recursion

open CombinatorialEmbedding

def baseVertices := List.range 8

def baseNumberedEdges : List Edge :=
  [(2,3), (3,4), (2,4), (5,6), (6,7), (5,7), (4,7), (0,2), (0,5), (1,3), (1,6)]

def baseOrder : List Edge :=
  [(0,0), (2,0), (3,2), (4,2), (5,0), (6,5), (7,5), (1,3)]

def baseTerminalFace : List Nat := [0,5,6,1,3,2]

def baseInnerFaces : List (List Nat) := [[2,3,4], [5,7,6], [3,1,6,7,4]]

def baseOtherFaces := baseInnerFaces ++ [[2,4,7,5,0]]

def baseDeletionOrder : List Edge :=
  [(1,1), (3,1), (2,3), (4,2), (7,4), (5,7), (6,5)]

def baseExterior : List Nat := [2,4,7,5,6,1,3]

def baseLabel (p : String) (n : Nat) : String :=
  if n = 0 then "x" else p ++ (["","a","p1","p2","p3","q1","q2","q3"][n]?.getD "")

private def bidirected {V : Type} (es : List (V × V)) : List (V × V) :=
  es.flatMap fun (u,v) => [(u,v),(v,u)]

private theorem directed_orderedEdge (u v : String) :
    (bidirected [orderedEdge u v]).Perm [(u,v),(v,u)] := by
  unfold orderedEdge
  split
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ []

private theorem bidirected_append {V : Type} (L R : List (V × V)) :
    bidirected (L ++ R) = bidirected L ++ bidirected R := List.flatMap_append

private theorem base_edge_identification (p : String) :
    (bidirected (recursion 0 p)).Perm
      ((bidirected baseNumberedEdges).map fun (u,v) => (baseLabel p u, baseLabel p v)) := by
  rw [recursion, baseEdges, triangle, triangle]
  change (bidirected ([orderedEdge (p ++ "p1") (p ++ "p2")] ++
    [orderedEdge (p ++ "p2") (p ++ "p3")] ++ [orderedEdge (p ++ "p3") (p ++ "p1")] ++
    ([orderedEdge (p ++ "q1") (p ++ "q2")] ++ [orderedEdge (p ++ "q2") (p ++ "q3")] ++
    [orderedEdge (p ++ "q3") (p ++ "q1")]) ++
    ([orderedEdge (p ++ "p3") (p ++ "q3")] ++ [orderedEdge "x" (p ++ "p1")] ++
    [orderedEdge "x" (p ++ "q1")] ++ [orderedEdge (p ++ "a") (p ++ "p2")] ++
    [orderedEdge (p ++ "a") (p ++ "q2")]))).Perm _
  simp only [bidirected_append, List.append_assoc]
  repeat' first
    | apply List.Perm.append (directed_orderedEdge _ _)
    | apply List.Perm.append ((directed_orderedEdge _ _).trans (List.Perm.swap _ _ []))
  rfl

/-- C4/C5 construction, base case: “The rectangular face between those edges
exhibits cofaciality.” The numbered certificate accounts for the darts of the
actual base edge recipe after relabelling. Terminals 0 and 1 are x and a. -/
theorem base_cofacial_embedding (p : String) :
    sphereEmbedding baseVertices baseNumberedEdges baseOrder
      (baseTerminalFace :: baseOtherFaces) ∧
    0 ∈ baseTerminalFace ∧ 1 ∈ baseTerminalFace ∧
    baseLabel p 0 = "x" ∧ baseLabel p 1 = p ++ "a" ∧
    (bidirected (recursion 0 p)).Perm
      ((bidirected baseNumberedEdges).map fun (u,v) => (baseLabel p u, baseLabel p v)) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, ?_, rfl, rfl,
    base_edge_identification p⟩
  · decide +kernel
  · decide +kernel

/-- C4/C5 construction, base case: “Deleting x leaves a pentagon with a
triangular ear on each of two edges.” Here the oriented embedding of the
numbered deletion has a single designated face containing every vertex. -/
theorem base_outer_deletion :
    outerEmbedding (baseVertices.filter (· != 0))
      (baseNumberedEdges.filter fun (u,v) => u != 0 && v != 0)
      baseDeletionOrder baseExterior baseInnerFaces := by
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

end FractionalPlanar.Recursion
