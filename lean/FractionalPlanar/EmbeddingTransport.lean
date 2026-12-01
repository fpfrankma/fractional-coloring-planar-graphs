import FractionalPlanar.CombinatorialEmbedding
import Mathlib.Data.List.Nodup

/-! Transport of oriented combinatorial certificates by vertex relabeling. -/

namespace FractionalPlanar.CombinatorialEmbedding

/-- Map the endpoints of an oriented dart, transition or order entry. -/
def mapPair (f : Nat → Nat) (e : Edge) : Edge := (f e.1, f e.2)

/-- Map an undirected edge and store its endpoints in increasing order. -/
def mapEdge (f : Nat → Nat) (e : Edge) : Edge :=
  (min (f e.1) (f e.2), max (f e.1) (f e.2))

theorem mapEdge_swap (f : Nat → Nat) (e : Edge) : mapEdge f e.swap = mapEdge f e := by
  rcases e with ⟨u, v⟩
  simp only [Prod.swap, mapEdge, min_comm, max_comm]

theorem mapEdge_sort (f : Nat → Nat) (e : Edge) : mapEdge f (mapEdge id e) = mapEdge f e := by
  rcases e with ⟨u, v⟩
  rcases le_total u v with h | h
  · simp only [mapEdge, id_eq, min_eq_left h, max_eq_right h]
  · simpa only [mapEdge, Prod.swap, id_eq, min_eq_right h, max_eq_left h] using
      mapEdge_swap f (u, v)

theorem darts_map (f : Nat → Nat) (face : List Nat) :
    darts (face.map f) = (darts face).map (mapPair f) := by
  simp only [darts, ← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]
  rfl

private def mapCorner (f : Nat → Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (f c.1, mapPair f c.2)

private theorem corners_map (f : Nat → Nat) (face : List Nat) :
    corners (face.map f) = (corners face).map (mapCorner f) := by
  simp only [corners, darts_map, ← List.map_drop, ← List.map_take, ← List.map_append,
    List.zipWith_map_left, List.zipWith_map_right, List.map_zipWith]
  rfl

private theorem lookup_map (f : Nat → Nat) (hf : Function.Injective f)
    (r : List Edge) (v : Nat) :
    (r.map (mapPair f)).lookup (f v) = (r.lookup v).map f := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : v = a
    · subst v
      simp [List.lookup, mapPair]
    · have h₁ : (v == a) = false := beq_eq_false_iff_ne.mpr h
      have h₂ : (f v == f a) = false := beq_eq_false_iff_ne.mpr (fun he => h (hf he))
      simp [List.lookup, mapPair, h₁, h₂, ih]

private theorem traverse_map (f : Nat → Nat) (hf : Function.Injective f)
    (r : List Edge) (v k : Nat) :
    traverseRotation (r.map (mapPair f)) (f v) k =
      (traverseRotation r v k).map f := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [traverseRotation, lookup_map f hf]
    cases r.lookup v <;> simp [ih]

theorem rotation_map (f : Nat → Nat) (hf : Function.Injective f)
    (r : List Edge) (h : oneRotation r = true) :
    oneRotation (r.map (mapPair f)) = true := by
  cases r with
  | nil => simp [oneRotation] at h
  | cons e r =>
    obtain ⟨a,b⟩ := e
    simp only [oneRotation, Bool.and_eq_true, decide_eq_true_eq] at h
    change oneRotation (((a,b) :: r).map (mapPair f)) = true
    simp only [List.map_cons, mapPair, oneRotation, Bool.and_eq_true, decide_eq_true_eq]
    change (let s := ((a,b) :: r).map (mapPair f)
            let walk := traverseRotation s (f a) (s.length + 1)
            (walk.length = s.length + 1 ∧ walk.getLast? = some (f a)) ∧ walk.dropLast.Nodup)
    simp only [List.length_map, traverse_map f hf]
    exact ⟨⟨h.1.1, by rw [List.getLast?_map, h.1.2]; rfl⟩,
      by simpa only [List.map_dropLast] using h.2.map hf⟩

/-- In each transported face, occurrences of the original designated vertices
remain on that same oriented face. -/
theorem mapped_face_marks (f : Nat → Nat) (faces : List (List Nat))
    (face : List Nat) (u v : Nat) (hface : face ∈ faces)
    (hu : u ∈ face) (hv : v ∈ face) :
    face.map f ∈ faces.map (List.map f) ∧ f u ∈ face.map f ∧ f v ∈ face.map f :=
  ⟨List.mem_map_of_mem hface, List.mem_map_of_mem hu, List.mem_map_of_mem hv⟩

private theorem link_map (f : Nat → Nat) (hf : Function.Injective f)
    (faces : List (List Nat)) (v : Nat) :
    (((faces.map (List.map f)).flatMap corners).filter (fun c => c.1 == f v)).map Prod.snd =
      ((((faces.flatMap corners).filter (fun c => c.1 == v)).map Prod.snd).map (mapPair f)) := by
  have h :
      (faces.map (List.map f)).flatMap corners =
        (faces.flatMap corners).map (mapCorner f) := by
    simp only [List.flatMap_map, List.map_flatMap, corners_map]
  rw [h, List.filter_map, List.map_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro c _
  rw [Bool.eq_iff_iff]
  simp [mapCorner, hf.eq_iff]

/-- Relabeling all face occurrences and vertices by an injection preserves the
single-cycle tests, even if a face visits a vertex more than once. -/
theorem mapped_face_rotations (f : Nat → Nat) (hf : Function.Injective f)
    (vertices : List Nat) (faces : List (List Nat))
    (h : (vertices.all fun v => oneRotation
      (((faces.flatMap corners).filter fun c => c.1 == v).map Prod.snd)) = true) :
    ((vertices.map f).all fun v => oneRotation
      ((((faces.map (List.map f)).flatMap corners).filter fun c => c.1 == v).map Prod.snd)) =
      true := by
  rw [List.all_eq_true] at h ⊢
  intro w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  rw [link_map f hf]
  exact rotation_map f hf _ (h v hv)

/-- The two directed occurrences of a relabeled undirected edge are
preserved up to permutation when its endpoints are sorted again. -/
theorem mapped_edge_darts (f : Nat → Nat) (edges : List Edge) :
    ((edges.map (mapEdge f)).flatMap fun (u,v) => [(u,v),(v,u)]).Perm
      ((edges.flatMap fun (u,v) => [(u,v),(v,u)]).map (mapPair f)) := by
  induction edges with
  | nil => exact List.Perm.nil
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have h :
        [mapEdge f (u,v), (mapEdge f (u,v)).swap].Perm
          [mapPair f (u,v), mapPair f (v,u)] := by
      by_cases huv : f u ≤ f v
      · simp [mapEdge, mapPair, min_eq_left huv, max_eq_right huv]
      · have hvu : f v ≤ f u := Nat.le_of_lt (Nat.lt_of_not_ge huv)
        simpa [mapEdge, mapPair, min_eq_right hvu, max_eq_left hvu] using
          (List.Perm.swap (f u, f v) (f v, f u) [])
    exact h.append ih

/-- Transport the dart partition, with multiplicity and orientation. -/
theorem mapped_dart_partition (f : Nat → Nat) (faces : List (List Nat))
    (edges : List Edge)
    (h : (faces.flatMap darts).Perm (edges.flatMap fun (u,v) => [(u,v),(v,u)])) :
    ((faces.map (List.map f)).flatMap darts).Perm
      ((edges.map (mapEdge f)).flatMap fun (u,v) => [(u,v),(v,u)]) := by
  rw [List.flatMap_map]
  simp only [darts_map, ← List.map_flatMap]
  exact (h.map _).trans (mapped_edge_darts f edges).symm

/-- The image of a designated exterior still meets the image of every
vertex it covered, including when the exterior repeats vertices. -/
theorem mapped_exterior_coverage (f : Nat → Nat) (vertices outer : List Nat)
    (h : (vertices.all outer.contains) = true) :
    ((vertices.map f).all (outer.map f).contains) = true := by
  rw [List.all_eq_true] at h ⊢
  intro w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp (h v hv)))

private theorem linked_map (f : Nat → Nat) (edges : List Edge) (u v : Nat)
    (h : linked edges u v = true) : linked (edges.map (mapEdge f)) (f u) (f v) = true := by
  unfold linked at h ⊢
  rw [List.contains_iff_mem] at h ⊢
  apply List.mem_map.mpr
  refine ⟨(min u v, max u v), h, ?_⟩
  rcases le_total u v with huv | hvu
  · simp [mapEdge, min_eq_left huv, max_eq_right huv]
  · simp [mapEdge, min_eq_right hvu, max_eq_left hvu, min_comm, max_comm]

private theorem connected_map (f : Nat → Nat) (edges : List Edge)
    (seen : List Nat) (order : List Edge)
    (h : connectedOrderFrom edges seen order = true) :
    connectedOrderFrom (edges.map (mapEdge f)) (seen.map f) (order.map (mapPair f)) =
      true := by
  induction order generalizing seen with
  | nil => rfl
  | cons e order ih =>
    obtain ⟨v,p⟩ := e
    simp only [connectedOrderFrom, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [List.map_cons, mapPair, connectedOrderFrom, List.isEmpty_map,
      Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨?_, ih (v :: seen) h.2⟩
    rcases h.1 with he | ⟨hp, hl⟩
    · exact Or.inl he
    · exact Or.inr ⟨List.contains_iff_mem.mpr
        (List.mem_map_of_mem (List.contains_iff_mem.mp hp)), linked_map f edges v p hl⟩

/-- Relabel a sphere certificate along an injection, preserving the oriented
face occurrences and mapping both entries of every rooted order pair. -/
theorem mapped_sphere_embedding (f : Nat → Nat) (hf : Function.Injective f)
    (vertices : List Nat) (edges order : List Edge) (faces : List (List Nat))
    (h : sphereEmbedding vertices edges order faces) :
    sphereEmbedding (vertices.map f) (edges.map (mapEdge f)) (order.map (mapPair f))
      (faces.map (List.map f)) := by
  obtain ⟨ho, hc, hfLen, hd, hr, he⟩ := h
  refine ⟨?_, connected_map f edges [] order hc, ?_,
    mapped_dart_partition f faces edges hd, mapped_face_rotations f hf vertices faces hr, ?_⟩
  · simpa only [List.map_map, Function.comp_def, mapPair] using ho.map f
  · simpa only [List.all_map, Function.comp_def, List.length_map] using hfLen
  · simpa only [List.length_map] using he

/-- Relabel an outer certificate, keeping the image of the designated
exterior as the designated exterior. -/
theorem mapped_outer_embedding (f : Nat → Nat) (hf : Function.Injective f)
    (vertices : List Nat) (edges order : List Edge) (outer : List Nat) (otherFaces : List (List Nat))
    (h : outerEmbedding vertices edges order outer otherFaces) :
    outerEmbedding (vertices.map f) (edges.map (mapEdge f)) (order.map (mapPair f))
      (outer.map f) (otherFaces.map (List.map f)) :=
  ⟨mapped_sphere_embedding f hf vertices edges order (outer :: otherFaces) h.1,
    mapped_exterior_coverage f vertices outer h.2⟩

private theorem connected_perm {edges edges' : List Edge} (hp : edges.Perm edges')
    (seen : List Nat) (order : List Edge) :
    connectedOrderFrom edges seen order = connectedOrderFrom edges' seen order := by
  induction order generalizing seen with
  | nil => rfl
  | cons e order ih =>
    obtain ⟨u, v⟩ := e
    have hl : linked edges u v = linked edges' u v := by
      rw [Bool.eq_iff_iff]
      simp only [linked, List.contains_iff_mem, hp.mem_iff]
    simp only [connectedOrderFrom, hl, ih]

/-- The edge list may be reordered without changing the embedding certificate. -/
theorem sphere_embedding_perm_edges {vertices : List Nat} {edges edges' order : List Edge}
    {faces : List (List Nat)} (hp : edges.Perm edges')
    (h : sphereEmbedding vertices edges order faces) :
    sphereEmbedding vertices edges' order faces := by
  obtain ⟨ho, hc, hf, hd, hr, he⟩ := h
  refine ⟨ho, ?_, hf, hd.trans (hp.flatMap_right _), hr, ?_⟩
  · unfold connectedOrder at hc ⊢
    rwa [← connected_perm hp]
  · rwa [← hp.length_eq]

end FractionalPlanar.CombinatorialEmbedding
