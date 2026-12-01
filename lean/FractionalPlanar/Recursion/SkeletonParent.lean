import FractionalPlanar.Recursion.ParentIndex

/-! Number the child-free layer in the same table as all four children. -/

namespace FractionalPlanar.Recursion

open CombinatorialEmbedding

theorem layerLabel_injective (p : String) :
    Function.Injective (fun i : Fin labels.length => layerLabel p i.val) := by
  intro i k h
  change layerLabel p i.val = layerLabel p k.val at h
  apply Fin.ext
  by_cases hi : i.val = 0
  · rw [hi] at h
    exact hi.trans ((label_is_apex p k.val k.isLt).mp h.symm).symm
  · have hk : k.val ≠ 0 := by
      intro hk
      rw [hk] at h
      exact hi ((label_is_apex p i.val i.isLt).mp h)
    simp only [layerLabel, hi, hk, ite_false] at h
    have he := (String.append_right_inj p).mp h
    have hget : labels[i.val] = labels[k.val] := by
      simpa only [getElem!_pos labels i.val i.isLt, getElem!_pos labels k.val k.isLt] using he
    simpa only [skeleton_cofacial_embedding.1.idxOf_getElem] using
      congrArg labels.idxOf hget

private theorem skeleton_incident (p : String) (i : Fin labels.length) :
    Incident (skeleton p) (layerLabel p i.val) := by
  have h : ∀ k : Fin labels.length,
      layerRecipe.any (fun (u, v) => u == k.val || v == k.val) = true := by decide +kernel
  obtain ⟨⟨u, v⟩, he, hm⟩ := List.any_eq_true.mp (h i)
  simp only [Bool.or_eq_true, beq_iff_eq] at hm
  rw [layer_recipe]
  have hmapped := List.mem_map_of_mem
    (f := fun (u, v) => orderedEdge (layerLabel p u) (layerLabel p v)) he
  change orderedEdge (layerLabel p u) (layerLabel p v) ∈ _ at hmapped
  by_cases hle : layerLabel p u ≤ layerLabel p v
  · rw [orderedEdge, ite_eq_left hle] at hmapped
    exact ⟨_, _, hmapped, hm.elim (fun e => Or.inl (congrArg (layerLabel p) e.symm))
      (fun e => Or.inr (congrArg (layerLabel p) e.symm))⟩
  · rw [orderedEdge, ite_eq_right hle] at hmapped
    exact ⟨_, _, hmapped, hm.elim (fun e => Or.inr (congrArg (layerLabel p) e.symm))
      (fun e => Or.inl (congrArg (layerLabel p) e.symm))⟩

/-- Use the final parent index on skeleton vertices and fresh indices off
the skeleton support. -/
def skeletonRelabel (j : Nat) (p : String) (i : Nat) : Nat :=
  let names := recursiveNames (j + 1) p
  if i < labels.length then names.idxOf (layerLabel p i) else names.length + i

private theorem skeleton_index (j : Nat) (p : String) (i : Fin labels.length) :
    let names := recursiveNames (j + 1) p
    names.idxOf (layerLabel p i.val) < names.length ∧
      names[names.idxOf (layerLabel p i.val)]? = some (layerLabel p i.val) := by
  obtain ⟨u, v, he, hm⟩ := skeleton_incident p i
  exact recursive_endpoint_index (j + 1) p _ ⟨u, v,
    (recursion_layer_edge_perm j p).mem_iff.mpr (by simp [he]), hm⟩

theorem skeletonRelabel_injective (j : Nat) (p : String) :
    Function.Injective (skeletonRelabel j p) := by
  intro u v he
  unfold skeletonRelabel at he
  dsimp only at he
  split at he <;> split at he
  · have hd := congrArg (fun n => (recursiveNames (j + 1) p)[n]?) he
    rw [(skeleton_index j p ⟨u, by assumption⟩).2,
      (skeleton_index j p ⟨v, by assumption⟩).2] at hd
    exact congrArg Fin.val (layerLabel_injective p (Option.some.inj hd))
  · have hb := (skeleton_index j p ⟨u, by assumption⟩).1
    change (recursiveNames (j + 1) p).idxOf (layerLabel p u) <
      (recursiveNames (j + 1) p).length at hb
    omega
  · have hb := (skeleton_index j p ⟨v, by assumption⟩).1
    change (recursiveNames (j + 1) p).idxOf (layerLabel p v) <
      (recursiveNames (j + 1) p).length at hb
    omega
  · omega

/-- The four attachment indices in the numbered skeleton. -/
def skeletonPort : Copy → Nat
  | .b2 => 11
  | .b4 => 13
  | .c2 => 22
  | .c4 => 24

/-- C4/C5 construction: “a copy B_j(x,z)” in each indirect spoke.
The full child and skeleton marks use the same parent indices for the apex
and for the appropriate attachment. The skeleton's second terminal is 1. -/
theorem skeleton_child_terminal_indices (j : Nat) (p : String) (c : Copy) :
    skeletonRelabel j p 0 = 0 ∧ childRelabel j p c 0 = 0 ∧
    skeletonRelabel j p 1 = 1 ∧
    skeletonRelabel j p (skeletonPort c) = childRelabel j p c 1 := by
  have h0 : 0 < (recursiveNames j (p ++ c.prefix)).length := by
    simp [recursiveNames]
  have h1 : 1 < (recursiveNames j (p ++ c.prefix)).length := by
    simp [recursiveNames]
  have hc0 : childRelabel j p c 0 = 0 := by
    rw [childRelabel, dite_eq_left h0]
    rfl
  have hc1 : childRelabel j p c 1 =
      (recursiveNames (j + 1) p).idxOf ((p ++ c.prefix) ++ "a") := by
    rw [childRelabel, dite_eq_left h1]
    rfl
  have hs1 : skeletonRelabel j p 1 = 1 := by
    have hne : p ++ "a" ≠ "x" := by
      intro he
      exact (by decide : (1 : Nat) ≠ 0)
        ((label_is_apex p 1 (by decide)).mp he)
    simp [skeletonRelabel, recursiveNames, layerLabel, labels, List.idxOf_cons, Ne.symm hne]
  refine ⟨rfl, hc0, hs1, ?_⟩
  have hb : skeletonPort c < labels.length := by cases c <;> decide
  have hl : layerLabel p (skeletonPort c) = (p ++ c.prefix) ++ "a" := by
    obtain ⟨_, _, _, hb2, hb4, hc2, hc4⟩ := skeleton_dart_transport p
    cases c
    · exact hb2
    · exact hb4
    · exact hc2
    · exact hc4
  rw [hc1, skeletonRelabel, ite_eq_left hb, hl]

private theorem skeleton_recipe_encoding (j : Nat) (p : String)
    (es : List Edge) (hs : es ⊆ layerRecipe) :
    ((es.map (mapEdge id)).map (mapEdge (skeletonRelabel j p))) =
      encodeEdges (recursiveNames (j + 1) p)
        (es.map fun (u, v) => orderedEdge (layerLabel p u) (layerLabel p v)) := by
  rw [encodeEdges, List.map_map, List.map_map]
  apply List.map_congr_left
  rintro ⟨u, v⟩ he
  have hb : ∀ e ∈ layerRecipe, e.1 < labels.length ∧ e.2 < labels.length := by
    decide +kernel
  obtain ⟨hu, hv⟩ := hb _ (hs he)
  simp only [Function.comp_apply, mapEdge_sort]
  unfold orderedEdge
  split <;> simp [mapEdge, skeletonRelabel, hu, hv, min_comm, max_comm]

/-- C4/C5 construction: “Replace each indirect spoke inside its own thin disk
by its cofacial D_j copy.” The skeleton edges in the transported certificate
are precisely the actual child-free recipe in the parent table, up to order. -/
theorem skeleton_parent_edges (j : Nat) (p : String) :
    (numberedEdges.map (mapEdge (skeletonRelabel j p))).Perm
      (encodeEdges (recursiveNames (j + 1) p) (skeleton p)) := by
  have hp : numberedEdges.Perm (layerRecipe.map (mapEdge id)) := by decide +kernel
  rw [layer_recipe, ← skeleton_recipe_encoding j p layerRecipe (fun _ h => h)]
  exact hp.map _

private def avoidApex {α : Type} [BEq α] (x : α) (e : α × α) : Bool :=
  e.1 != x && e.2 != x

private theorem skeleton_filtered_recipe (p : String) :
    (skeleton p).filter (avoidApex "x") =
      (layerRecipe.filter (avoidApex 0)).map
        (fun (u, v) => orderedEdge (layerLabel p u) (layerLabel p v)) := by
  rw [layer_recipe, List.filter_map]
  congr 1
  apply List.filter_congr
  rintro ⟨u, v⟩ he
  have hb : ∀ e ∈ layerRecipe, e.1 < labels.length ∧ e.2 < labels.length := by
    decide +kernel
  obtain ⟨hu, hv⟩ := hb _ he
  change avoidApex "x" (orderedEdge (layerLabel p u) (layerLabel p v)) = avoidApex 0 (u, v)
  unfold orderedEdge
  split <;> rw [Bool.eq_iff_iff] <;>
    simp [avoidApex, label_is_apex p u hu, label_is_apex p v hv, and_comm]

/-- C4/C5 construction: “Removing x leaves outerplanar pieces attached at
single vertices to the outerplane core.” The surviving numbered skeleton
edges transport to the actual surviving recipe with their multiplicities. -/
theorem skeleton_parent_deleted_edges (j : Nat) (p : String) :
    ((numberedEdges.filter (avoidApex 0)).map (mapEdge (skeletonRelabel j p))).Perm
      (encodeEdges (recursiveNames (j + 1) p) ((skeleton p).filter (avoidApex "x"))) := by
  have hp : (numberedEdges.filter (avoidApex 0)).Perm
      ((layerRecipe.filter (avoidApex 0)).map (mapEdge id)) := by decide +kernel
  have hs : layerRecipe.filter (avoidApex 0) ⊆ layerRecipe :=
    fun _ h => (List.mem_filter.mp h).1
  rw [skeleton_filtered_recipe, ← skeleton_recipe_encoding j p _ hs]
  exact hp.map _

/-- C4/C5 construction: “The sector between consecutive tips whose boundary
arc contains a gives a face incident with x and a.” The relabeled skeleton
has a sphere certificate with a face through the apex and each marked vertex. -/
theorem skeleton_parent_marked_embedding (j : Nat) (p : String) :
    let f := skeletonRelabel j p
    ∃ faces order,
      sphereEmbedding ((List.range labels.length).map f)
        (encodeEdges (recursiveNames (j + 1) p) (skeleton p)) order faces ∧
      ∀ v ∈ ([1, 11, 13, 22, 24] : List Nat), ∃ face ∈ faces, f 0 ∈ face ∧ f v ∈ face := by
  obtain ⟨_, _, hs, hm⟩ := skeleton_cofacial_embedding
  refine ⟨_, _, sphere_embedding_perm_edges (skeleton_parent_edges j p)
    (mapped_sphere_embedding _ (skeletonRelabel_injective j p) _ _ _ _ hs), ?_⟩
  intro v hv
  obtain ⟨face, hf, hmark⟩ := List.any_eq_true.mp (List.all_eq_true.mp hm v hv)
  simp only [Bool.and_eq_true] at hmark
  obtain ⟨h0, hv'⟩ := hmark
  exact ⟨_, mapped_face_marks _ _ _ _ _ (List.mem_append_left _ hf)
    (List.contains_iff_mem.mp h0) (List.contains_iff_mem.mp hv')⟩

/-- C4/C5 construction: “Removing x leaves outerplanar pieces attached at
single vertices to the outerplane core.” The skeleton's designated exterior
is preserved when all surviving vertices are numbered in the parent table. -/
theorem skeleton_parent_outer_embedding (j : Nat) (p : String) :
    let f := skeletonRelabel j p
    outerEmbedding (((List.range labels.length).filter (· != 0)).map f)
      (encodeEdges (recursiveNames (j + 1) p) ((skeleton p).filter (avoidApex "x")))
      (exteriorOrder.map (mapPair f)) (exterior.map f) (innerFaces.map (List.map f)) := by
  have h := mapped_outer_embedding _ (skeletonRelabel_injective j p)
    _ _ _ _ _ skeleton_outer_deletion
  exact ⟨sphere_embedding_perm_edges (skeleton_parent_deleted_edges j p) h.1, h.2⟩

end FractionalPlanar.Recursion
