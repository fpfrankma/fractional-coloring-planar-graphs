import Mathlib.Data.List.Sublists

namespace FractionalPlanar.CombinatorialEmbedding

abbrev Edge := Nat × Nat

/-- A face is an oriented closed walk encoded without repeating its initial vertex.
A repeated vertex is permitted, as is required at cut vertices and bridges. -/
def darts (face : List Nat) : List Edge :=
  face.zip (face.drop 1 ++ face.take 1)

def corners (face : List Nat) : List (Nat × Nat × Nat) :=
  (darts face).zipWith (fun (u,v) (_,w) => (v,u,w))
    ((darts face).drop 1 ++ (darts face).take 1)

def linked (edges : List Edge) (u v : Nat) : Bool :=
  edges.contains (min u v, max u v)

def connectedOrderFrom (edges : List Edge) (seen : List Nat) : List Edge → Bool
  | [] => true
  | (v,p) :: rest => (seen.isEmpty || (seen.contains p && linked edges v p)) &&
      connectedOrderFrom edges (v :: seen) rest

def connectedOrder (edges : List Edge) (order : List Edge) : Bool :=
  connectedOrderFrom edges [] order

def traverseRotation (rotation : List Edge) (v : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => v :: ((rotation.lookup v).map (fun w => traverseRotation rotation w k)).getD []

def oneRotation (rotation : List Edge) : Bool :=
  match rotation with
  | [] => false
  | (first, _) :: _ =>
    let walk := traverseRotation rotation first (rotation.length + 1)
    decide (walk.length = rotation.length + 1) &&
      decide (walk.getLast? = some first) && decide (walk.dropLast.Nodup)

/-- A finite connected nontrivial sphere embedding certificate. Faces partition the
oriented darts, each vertex link is a single cycle, and Euler characteristic is two.
This is the oriented cellular-map criterion for a connected graph to embed in the
sphere, for a vertex list without repetitions. The predicate does not ask for
that: a repeated vertex would raise the count in Euler's formula. Every list it
is used with here is a range or an injective image of one. The equivalence with
topological planarity is not proved here. -/
def sphereEmbedding (vertices : List Nat) (edges : List Edge)
    (order : List Edge) (faces : List (List Nat)) : Prop :=
  (order.map Prod.fst).Perm vertices ∧
  connectedOrder edges order = true ∧
  (faces.all fun f => decide (2 ≤ f.length)) = true ∧
  (faces.flatMap darts).Perm (edges.flatMap fun (u,v) => [(u,v),(v,u)]) ∧
  (let links := faces.flatMap corners
   vertices.all fun v => oneRotation ((links.filter fun c => c.1 == v).map Prod.snd)) = true ∧
  vertices.length + faces.length = edges.length + 2

/-- A sphere embedding with a designated face incident with every vertex is the
combinatorial form of an outerplane drawing, with that face taken as the outside.
The equivalence with topological outerplanarity is not proved here. -/
def outerEmbedding (vertices : List Nat) (edges : List Edge)
    (order : List Edge) (outer : List Nat) (otherFaces : List (List Nat)) : Prop :=
  sphereEmbedding vertices edges order (outer :: otherFaces) ∧
  (vertices.all outer.contains) = true

end FractionalPlanar.CombinatorialEmbedding
