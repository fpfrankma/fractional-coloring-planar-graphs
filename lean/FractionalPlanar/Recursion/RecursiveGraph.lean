import FractionalPlanar.Recursion.Recursion
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace FractionalPlanar.Recursion

/-- Vertices of the labelled recursion are precisely the endpoints in its
edge list. In particular the same label x denotes the shared apex. -/
def vertexSupport (j : Nat) (p : String := "") : Finset String :=
  ((recursion j p).flatMap fun (u, v) => [u, v]).toFinset

/-- The finite simple graph of the edge recipe at depth j. -/
def recursiveGraph (j : Nat) (p : String := "") : SimpleGraph (vertexSupport j p) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ recursion j p

/-- The graph left by removing the unique apex label from the recursion. -/
def recursiveDeletion (j : Nat) (p : String := "") :
    SimpleGraph {v : vertexSupport j p // v.val ≠ "x"} :=
  (recursiveGraph j p).comap Subtype.val

end FractionalPlanar.Recursion
