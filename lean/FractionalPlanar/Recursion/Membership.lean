import FractionalPlanar.FourCycleFree
import FractionalPlanar.CombinatorialEmbedding
import FractionalPlanar.Recursion.Certificates

namespace FractionalPlanar.Recursion

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem edgeListOK :
    (edges.all fun (u,v) => decide (u < v ∧ v < 218)) = true ∧ edges.Nodup := by
  exact ⟨edges_valid, by decide +kernel⟩

def B2 : SimpleGraph (Fin 218) where
  Adj u v := adj u.val v.val = true
  symm := by
    constructor
    intro u v h
    simpa [adj, min_comm, max_comm] using h
  loopless := by
    constructor
    intro u h
    have hm : (u.val,u.val) ∈ edges := by simpa using (adj_iff u.val u.val).mp h
    have hh := List.all_eq_true.mp edgeListOK.1 _ hm
    simp at hh

/-- C4 and C5, depth two: “The ... graph has 218 vertices and 411 edges”.
The edges are distinct canonical pairs of distinct valid vertices. -/
theorem released_size :
    Fintype.card (Fin 218) = 218 ∧ edges.length = 411 ∧
      edges.Nodup ∧ ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < 218 := by
  refine ⟨by simp, by decide +kernel, edgeListOK.2, ?_⟩
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp edgeListOK.1 e he)

def neighbors (u : Nat) : List Nat := neighborsData.toArray[u]?.getD []

private theorem edgeNeighbors :
    (edges.all fun (u,v) => (neighbors u).contains v && (neighbors v).contains u) = true := by
  decide

theorem mem_neighbors {u v : Nat} (h : adj u v = true) : v ∈ neighbors u := by
  have he : (min u v, max u v) ∈ edges := (adj_iff u v).mp h
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edgeNeighbors _ he)
  rcases le_total u v with huv | hvu
  · simpa [min_eq_left huv, max_eq_right huv] using hh.1
  · simpa [min_eq_right hvu, max_eq_left hvu] using hh.2

private def commonMask (u w : Nat) : Nat :=
  indexMask (neighbors u) &&& indexMask (neighbors w)

private def atMostOneBit (m : Nat) : Bool :=
  m == 0 || m == (1 <<< m.log2)

private theorem atMostOneBit_sound (m v z : Nat) (hm : atMostOneBit m = true)
    (hv : m.testBit v = true) (hz : m.testBit z = true) : v = z := by
  rcases Bool.or_eq_true_iff.mp hm with h | h
  · have he : m = 0 := beq_iff_eq.mp h
    simp [he] at hv
  · have he : m = 1 <<< m.log2 := beq_iff_eq.mp h
    rw [he, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hv hz
    exact (of_decide_eq_true hv).symm.trans (of_decide_eq_true hz)

private def noFourAt (u : Nat) : Bool :=
  (List.range u).all fun w => atMostOneBit (commonMask u w)

private theorem noFourChecked : vertices.all noFourAt = true := by decide +kernel

private theorem commonBit {u v w : Nat} (hu : v ∈ neighbors u) (hw : v ∈ neighbors w) :
    (commonMask u w).testBit v = true := by
  simp [commonMask, testBit_indexMask, hu, hw]

/-- C4, depth two: “four-cycle-free”. Only the four cycle edges are required,
so this excludes a four-cycle even when it has a chord. -/
theorem released_no_four_cycle : FourCycleFree B2 := by
  intro u v w z huw hvz euv evw ewz
  intro ezu
  have opposite (i k : Fin 218) (h : k.val < i.val)
      (iv : v.val ∈ neighbors i.val) (kv : v.val ∈ neighbors k.val)
      (iz : z.val ∈ neighbors i.val) (kz : z.val ∈ neighbors k.val) : False := by
    have h₁ := List.all_eq_true.mp noFourChecked i.val (by simp [vertices])
    have h₂ := List.all_eq_true.mp h₁ k.val (List.mem_range.mpr h)
    exact hvz (Fin.ext (atMostOneBit_sound _ _ _ h₂ (commonBit iv kv) (commonBit iz kz)))
  have hne : u.val ≠ w.val := fun h => huw (Fin.ext h)
  have uv := mem_neighbors euv
  have uz := mem_neighbors (ezu.symm)
  have wv := mem_neighbors (evw.symm)
  have wz := mem_neighbors ewz
  rcases lt_or_gt_of_ne hne with h | h
  · exact opposite w u h wv uv wz uz
  · exact opposite u w h uv wv uz wz

def deletedVertices : List Nat := vertices.filter (· != apex)
def deletedEdges : List (Nat × Nat) := edges.filter fun (u,v) => u != apex && v != apex

open CombinatorialEmbedding in
/-- C4, depth two: “planar”. The witness uses oriented face walks and Euler
characteristic two in the combinatorial embedding model. -/
theorem released_sphere_embedding :
    sphereEmbedding vertices edges fullOrder fullFaces := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

open CombinatorialEmbedding in
/-- C4, depth two: “have an outerplanar vertex deletion”.
Deleting the published distinguished vertex x gives the witnessed embedding. -/
theorem released_outer_deletion :
    outerEmbedding deletedVertices deletedEdges deletedOrder
      (deletedFaces.head!) deletedFaces.tail := by
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

end FractionalPlanar.Recursion
