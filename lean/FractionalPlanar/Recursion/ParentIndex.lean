import FractionalPlanar.Recursion.RecursiveNumbering
import FractionalPlanar.Recursion.LayerAssembly
import FractionalPlanar.EmbeddingTransport

namespace FractionalPlanar.Recursion

/-- List both orientations of each numbered edge. -/
def bidirected (edges : List CombinatorialEmbedding.Edge) : List CombinatorialEmbedding.Edge :=
  edges.flatMap fun (u, v) => [(u, v), (v, u)]

/-- Number a child vertex directly in the final parent table. -/
def childParentIndex (j : Nat) (p : String) (c : Copy)
    (i : Fin (recursiveNames j (p ++ c.prefix)).length) : Nat :=
  (recursiveNames (j + 1) p).idxOf (recursiveNames j (p ++ c.prefix))[i.val]

private theorem child_incident_parent (j : Nat) (p : String) (c : Copy) (v : String)
    (hv : Incident (recursion j (p ++ c.prefix)) v) :
    Incident (recursion (j + 1) p) v := by
  obtain ⟨u, w, he, h⟩ := hv
  refine ⟨u, w, (recursion_layer_edge_perm j p).mem_iff.mpr ?_, h⟩
  cases c <;> simp only [List.mem_append] <;> tauto

/-- C4/C5 construction: “a copy B_j(x,z)” in each indirect spoke.
The child numbering maps into the final parent numbering, with every index
in range and decoding to its original label. This map is injective. -/
theorem child_parent_numbering (j : Nat) (p : String) (c : Copy) :
    (∀ i : Fin (recursiveNames j (p ++ c.prefix)).length,
      childParentIndex j p c i < (recursiveNames (j + 1) p).length ∧
      (recursiveNames (j + 1) p)[childParentIndex j p c i]? =
        some (recursiveNames j (p ++ c.prefix))[i.val]) ∧
    Function.Injective (childParentIndex j p c) := by
  have hi (i : Fin (recursiveNames j (p ++ c.prefix)).length) :
      Incident (recursion j (p ++ c.prefix)) (recursiveNames j (p ++ c.prefix))[i.val] :=
    ((recursive_numbering j (p ++ c.prefix)).2.2.2.1 _).mp (List.getElem_mem _)
  have h (i : Fin (recursiveNames j (p ++ c.prefix)).length) :
      childParentIndex j p c i < (recursiveNames (j + 1) p).length ∧
      (recursiveNames (j + 1) p)[childParentIndex j p c i]? =
        some (recursiveNames j (p ++ c.prefix))[i.val] :=
    recursive_endpoint_index (j + 1) p _ (child_incident_parent j p c _ (hi i))
  refine ⟨h, ?_⟩
  intro i k he
  have hd := congrArg (fun n => (recursiveNames (j + 1) p)[n]?) he
  rw [(h i).2, (h k).2] at hd
  have hh := congrArg (fun s => (recursiveNames j (p ++ c.prefix)).idxOf s)
    (Option.some.inj hd)
  apply Fin.ext
  simpa only [(recursive_numbering j (p ++ c.prefix)).1.idxOf_getElem] using hh

/-- Extend the child index map to naturals for the generic embedding transport.
The extra values are outside the parent table. -/
def childRelabel (j : Nat) (p : String) (c : Copy) (i : Nat) : Nat :=
  if h : i < (recursiveNames j (p ++ c.prefix)).length then
    childParentIndex j p c ⟨i, h⟩
  else (recursiveNames (j + 1) p).length + i

/-- Encode a labeled edge list in a given vertex table. -/
def encodeEdges (names : List String) (edges : List (String × String)) :
    List CombinatorialEmbedding.Edge :=
  edges.map fun (u, v) =>
    (min (names.idxOf u) (names.idxOf v), max (names.idxOf u) (names.idxOf v))

private theorem childRelabel_endpoint (j : Nat) (p : String) (c : Copy) (v : String)
    (hv : Incident (recursion j (p ++ c.prefix)) v) :
    childRelabel j p c ((recursiveNames j (p ++ c.prefix)).idxOf v) =
      (recursiveNames (j + 1) p).idxOf v := by
  obtain ⟨hb, hd⟩ := recursive_endpoint_index j (p ++ c.prefix) v hv
  unfold childRelabel
  rw [dite_eq_left hb]
  unfold childParentIndex
  congr 1
  rw [List.getElem?_eq_getElem hb] at hd
  exact Option.some.inj hd

theorem childRelabel_injective (j : Nat) (p : String) (c : Copy) :
    Function.Injective (childRelabel j p c) := by
  obtain ⟨hb, hi⟩ := child_parent_numbering j p c
  intro u v he
  unfold childRelabel at he
  split at he <;> split at he
  · exact congrArg Fin.val (hi he)
  · have h := (hb ⟨u, by assumption⟩).1
    omega
  · have h := (hb ⟨v, by assumption⟩).1
    omega
  · omega

open CombinatorialEmbedding

theorem child_parent_edges_of_subset (j : Nat) (p : String) (c : Copy)
    (edges : List (String × String)) (h : edges ⊆ recursion j (p ++ c.prefix)) :
    (encodeEdges (recursiveNames j (p ++ c.prefix)) edges).map
        (mapEdge (childRelabel j p c)) =
      encodeEdges (recursiveNames (j + 1) p) edges := by
  unfold encodeEdges
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨u, v⟩ he
  have hu := childRelabel_endpoint j p c u ⟨u, v, h he, Or.inl rfl⟩
  have hv := childRelabel_endpoint j p c v ⟨u, v, h he, Or.inr rfl⟩
  dsimp only [Function.comp_apply]
  rcases le_total ((recursiveNames j (p ++ c.prefix)).idxOf u)
      ((recursiveNames j (p ++ c.prefix)).idxOf v) with huv | hvu
  · simp only [min_eq_left huv, max_eq_right huv, mapEdge, hu, hv]
  · simp only [min_eq_right hvu, max_eq_left hvu, mapEdge, hu, hv, min_comm, max_comm]

/-- C4/C5 construction: “a copy B_j(x,z)” in each indirect spoke.
Encoding the actual child edges in the parent table agrees with transporting
their child-numbered undirected edges, retaining multiplicity. -/
theorem child_parent_edges (j : Nat) (p : String) (c : Copy) :
    (encodeEdges (recursiveNames j (p ++ c.prefix)) (recursion j (p ++ c.prefix))).map
        (mapEdge (childRelabel j p c)) =
      encodeEdges (recursiveNames (j + 1) p) (recursion j (p ++ c.prefix)) :=
  child_parent_edges_of_subset j p c _ (fun _ h => h)

/-- The child recipe after deleting the common apex label. -/
def childDeletedEdges (j : Nat) (p : String) (c : Copy) : List (String × String) :=
  (recursion j (p ++ c.prefix)).filter fun (u, v) => u != "x" && v != "x"

/-- C4/C5 construction: “Replace each indirect spoke inside its own thin disk
by its cofacial D_j copy, preserving both incident sectors at its terminals.”
Conditional on a child sphere certificate and marked face, map the certificate
and that face to the common parent numbering. -/
theorem child_parent_marked_embedding (j : Nat) (p : String) (c : Copy)
    (order : List Edge) (faces : List (List Nat)) (face : List Nat) (u v : Nat)
    (h : sphereEmbedding (List.range (recursiveNames j (p ++ c.prefix)).length)
      (encodeEdges (recursiveNames j (p ++ c.prefix)) (recursion j (p ++ c.prefix)))
      order faces)
    (hm : face ∈ faces) (hu : u ∈ face) (hv : v ∈ face) :
    let f := childRelabel j p c
    sphereEmbedding ((List.range (recursiveNames j (p ++ c.prefix)).length).map f)
      (encodeEdges (recursiveNames (j + 1) p) (recursion j (p ++ c.prefix)))
      (order.map (mapPair f))
      (faces.map (List.map f)) ∧
    face.map f ∈ faces.map (List.map f) ∧ f u ∈ face.map f ∧ f v ∈ face.map f := by
  dsimp only
  refine ⟨?_, mapped_face_marks _ _ _ _ _ hm hu hv⟩
  rw [← child_parent_edges j p c]
  exact mapped_sphere_embedding _ (childRelabel_injective j p c) _ _ _ _ h

/-- C4/C5 construction: “Removing x leaves outerplanar pieces attached at
single vertices to the outerplane core.” Conditional on a child exterior
certificate, keep the image of its designated walk in the common numbering. -/
theorem child_parent_outer_embedding (j : Nat) (p : String) (c : Copy)
    (order : List Edge) (outer : List Nat) (faces : List (List Nat))
    (h : outerEmbedding ((List.range (recursiveNames j (p ++ c.prefix)).length).filter (· != 0))
      (encodeEdges (recursiveNames j (p ++ c.prefix)) (childDeletedEdges j p c))
      order outer faces) :
    let f := childRelabel j p c
    outerEmbedding (((List.range (recursiveNames j (p ++ c.prefix)).length).filter (· != 0)).map f)
      (encodeEdges (recursiveNames (j + 1) p) (childDeletedEdges j p c))
      (order.map (mapPair f)) (outer.map f) (faces.map (List.map f)) := by
  dsimp only
  have hs : childDeletedEdges j p c ⊆ recursion j (p ++ c.prefix) :=
    fun _ he => (List.mem_filter.mp he).1
  rw [← child_parent_edges_of_subset j p c (childDeletedEdges j p c) hs]
  exact mapped_outer_embedding _ (childRelabel_injective j p c) _ _ _ _ _ h

end FractionalPlanar.Recursion
