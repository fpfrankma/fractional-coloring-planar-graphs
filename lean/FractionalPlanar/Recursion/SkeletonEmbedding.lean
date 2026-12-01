import FractionalPlanar.CombinatorialEmbedding
import FractionalPlanar.Recursion.RecursiveIntersections

/-! Oriented local certificates for the child-free layer at the empty prefix. -/

namespace FractionalPlanar.Recursion

open CombinatorialEmbedding

def labels : List String :=
  ["x","a","b","c","Bv1","Bv2","Bv3","By1","By2","By3","By4",
    "BD2_a","BD2w","BD4_a","BD4w","Cv1","Cv2","Cv3","Cy1","Cy2","Cy3","Cy4",
    "CD2_a","CD2w","CD4_a","CD4w"]

def numberedEdges : List Edge :=
  (skeleton "").map fun (u,v) =>
    let i := labels.idxOf u
    let j := labels.idxOf v
    (min i j, max i j)

private def numberedVertices := List.range labels.length

def innerFaces : List (List Nat) :=
  [[1,3,2], [1,2,4,5,6], [1,17,16,15,3],
    [2,7,4], [4,8,5], [5,9,6], [6,10,1],
    [3,15,18], [15,16,19], [16,17,20], [17,1,21],
    [8,12,11], [10,14,13], [19,23,22], [21,25,24]]

/-- The oriented apex sectors in the child-free layer. -/
def sectors : List (List Nat) :=
  [[0,14,10,6,9], [0,9,5,8,11,12], [0,12,8,4,7], [0,7,2,3,18],
    [0,18,15,19,22,23], [0,23,19,16,20], [0,20,17,21,24,25],
    [0,25,21,1,10,13,14]]

def exterior : List Nat :=
  [1,10,13,14,10,6,9,5,8,11,12,8,4,7,2,3,18,15,19,22,23,19,16,20,17,21,24,25,21]

def exteriorOrder : List Edge :=
  [(1,1),(10,1),(13,10),(14,13),(6,10),(9,6),(5,9),(8,5),(11,8),
    (12,11),(4,8),(7,4),(2,7),(3,2),(18,3),(15,18),(19,15),(22,19),
    (23,22),(16,19),(20,16),(17,20),(21,17),(24,21),(25,24)]

def skeletonOrder : List Edge :=
  [(0,0),(14,0),(13,14),(10,13),(1,10)] ++ exteriorOrder.drop 4

/-- C4/C5 construction: “The sector between consecutive tips whose boundary
arc contains a gives a face incident with x and a.” In the child-free
layer at the empty prefix, the apex is cofacial with a and with each of
the four attachment vertices. The labels give the edge recipe directly. -/
theorem skeleton_cofacial_embedding :
    labels.Nodup ∧
    (skeleton "").all (fun (u,v) => labels.contains u && labels.contains v) = true ∧
    sphereEmbedding numberedVertices numberedEdges skeletonOrder
      (sectors ++ innerFaces) ∧
    ([1,11,13,22,24] : List Nat).all
      (fun v => sectors.any fun f => f.contains 0 && f.contains v) = true := by
  exact ⟨by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- C4/C5 construction: “Removing x leaves outerplanar pieces attached at
single vertices to the outerplane core.” For the child-free layer at the
empty prefix, the apex-deleted embedding has one face meeting every vertex,
including the four attachment vertices. -/
theorem skeleton_outer_deletion :
    outerEmbedding (numberedVertices.filter (· != 0))
      (numberedEdges.filter fun (u,v) => u != 0 && v != 0)
      exteriorOrder exterior innerFaces := by
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

end FractionalPlanar.Recursion
