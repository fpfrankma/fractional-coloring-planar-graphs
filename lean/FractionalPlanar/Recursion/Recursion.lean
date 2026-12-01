import Mathlib.Data.List.Sublists
import FractionalPlanar.Recursion.Data

namespace FractionalPlanar.Recursion

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def orderedEdge (u v : String) : String × String :=
  if u ≤ v then (u,v) else (v,u)

def triangle (a b c : String) : List (String × String) :=
  [orderedEdge a b, orderedEdge b c, orderedEdge c a]

def baseEdges (p : String) : List (String × String) :=
    triangle (p ++ "p1") (p ++ "p2") (p ++ "p3") ++
    triangle (p ++ "q1") (p ++ "q2") (p ++ "q3") ++
    [orderedEdge (p ++ "p3") (p ++ "q3"),
      orderedEdge "x" (p ++ "p1"), orderedEdge "x" (p ++ "q1"),
      orderedEdge (p ++ "a") (p ++ "p2"), orderedEdge (p ++ "a") (p ++ "q2")]
def layer (p : String) (child : String → List (String × String)) :
    List (String × String) :=
    let a := p ++ "a"
    triangle a (p ++ "b") (p ++ "c") ++
      [("B", "b"), ("C", "c")].flatMap (fun (side, d) =>
        let q := p ++ side
        let path := [p ++ d, q ++ "v1", q ++ "v2", q ++ "v3", a]
        (List.range 4).flatMap fun i =>
          let y := q ++ "y" ++ toString (i+1)
          let spoke := q ++ "D" ++ toString (i+1)
          triangle path[i]! path[i+1]! y ++
            if i % 2 == 0 then [orderedEdge "x" y]
            else triangle y (spoke ++ "_a") (spoke ++ "w") ++
              [orderedEdge "x" (spoke ++ "w")] ++ child (spoke ++ "_"))

def triangleWith {E : Type} (edge : String → String → E) (a b c : String) : List E :=
  [edge a b, edge b c, edge c a]

def baseWith {E : Type} (edge : String → String → E) : List E :=
    triangleWith edge "p1" "p2" "p3" ++
    triangleWith edge "q1" "q2" "q3" ++
    [edge "p3" "q3", edge "x" "p1", edge "x" "q1", edge "a" "p2", edge "a" "q2"]

/-- Prefix a local name, leaving the shared apex label fixed. -/
def prefixName (p s : String) : String := if s = "x" then "x" else p ++ s

def layerWith {E : Type} (edge : String → String → E)
    (child : String → List E) : List E :=
    triangleWith edge "a" "b" "c" ++
      [("B", "b"), ("C", "c")].flatMap (fun (side, d) =>
        let path := [d, side ++ "v1", side ++ "v2", side ++ "v3", "a"]
        (List.range 4).flatMap fun i =>
          let y := side ++ "y" ++ toString (i+1)
          let spoke := side ++ "D" ++ toString (i+1)
          triangleWith edge path[i]! path[i+1]! y ++
            if i % 2 == 0 then [edge "x" y]
            else triangleWith edge y (spoke ++ "_a") (spoke ++ "w") ++
              [edge "x" (spoke ++ "w")] ++ child (spoke ++ "_"))

/-- The edge recursion from the manuscript, using the release's
names for the two paths, eight ears and four disjoint lower-level copies. -/
def recursion : Nat → String → List (String × String)
  | 0, p => baseEdges p
  | k+1, p => layer p (recursion k)

/-- C4, depth two: “The ... graphs B_j in the outerplanar recursion ...”.
The labelled edge list, with multiplicity, identifies the released graph. -/
theorem released_edges_eq_recursion :
    vertexNames.length = 218 ∧ vertexNames.Nodup ∧
      vertexNames[apex]! = "x" ∧
      (edges.map (fun (u,v) => (vertexNames[u]!, vertexNames[v]!))).Perm (recursion 2 "") := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end FractionalPlanar.Recursion
