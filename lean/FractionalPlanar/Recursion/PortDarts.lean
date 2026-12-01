import FractionalPlanar.Recursion.SkeletonParent

namespace FractionalPlanar.Recursion

open CombinatorialEmbedding

/-- Distinct incoming darts survive injective relabeling, sorting and reordering. -/
theorem relabel_two_darts (f : Nat → Nat) (hf : Function.Injective f) (E F : List Edge)
    (hp : (E.map (mapEdge f)).Perm F)
    {w s t : Nat} (hne : s ≠ t) (hs : (s,w) ∈ bidirected E) (ht : (t,w) ∈ bidirected E) :
    ∃ a b, a ≠ b ∧ (a, f w) ∈ bidirected F ∧ (b, f w) ∈ bidirected F := by
  have h := (mapped_edge_darts f E).symm.trans
    (hp.flatMap_right fun (u,v) => [(u,v),(v,u)])
  exact ⟨f s, f t, fun he => hne (hf he),
    h.subset (List.mem_map_of_mem (f := mapPair f) hs),
    h.subset (List.mem_map_of_mem (f := mapPair f) ht)⟩

/-- C4/C5 construction: "preserving both incident sectors at its terminals."
There are two distinct incoming darts at the apex and each of the four
attachment ports in the common numbering. After deletion, the four ports
still have two distinct incoming darts. -/
theorem skeleton_port_darts (j : Nat) (p : String) :
    let f := skeletonRelabel j p
    let names := recursiveNames (j + 1) p
    (∀ w ∈ ([0, 1, 11, 13, 22, 24] : List Nat),
      ∃ s t, s ≠ t ∧ (s, f w) ∈ bidirected (encodeEdges names (skeleton p)) ∧
        (t, f w) ∈ bidirected (encodeEdges names (skeleton p))) ∧
    (∀ w ∈ ([1, 11, 13, 22, 24] : List Nat),
      ∃ s t, s ≠ t ∧
        (s, f w) ∈ bidirected (encodeEdges names
          ((skeleton p).filter fun (u, v) => u != "x" && v != "x")) ∧
        (t, f w) ∈ bidirected (encodeEdges names
          ((skeleton p).filter fun (u, v) => u != "x" && v != "x"))) := by
  dsimp only
  constructor
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_edges j p) (s := 7) (t := 12)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_edges j p) (s := 2) (t := 3)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_edges j p) (s := 8) (t := 12)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_edges j p) (s := 10) (t := 14)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_edges j p) (s := 19) (t := 23)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_edges j p) (s := 21) (t := 25)
        (by decide) (by decide +kernel) (by decide +kernel)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_deleted_edges j p) (s := 2) (t := 3)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_deleted_edges j p) (s := 8) (t := 12)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_deleted_edges j p) (s := 10) (t := 14)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_deleted_edges j p) (s := 19) (t := 23)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact relabel_two_darts _ (skeletonRelabel_injective j p) _ _ (skeleton_parent_deleted_edges j p) (s := 21) (t := 25)
        (by decide) (by decide +kernel) (by decide +kernel)


private theorem encoded_darts_mono (names : List String) {E F : List (String × String)}
    (h : E ⊆ F) : bidirected (encodeEdges names E) ⊆ bidirected (encodeEdges names F) := by
  intro e he
  obtain ⟨ab, hab, hd⟩ := List.mem_flatMap.mp he
  obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hab
  exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (h huv), hd⟩

/-- C4/C5 construction: "preserving both incident sectors at its terminals."
At a successor depth the two recursive terminals inherit distinct incoming
darts from the skeleton. The second terminal retains two after deleting x. -/
theorem successor_terminal_darts (j : Nat) (p : String) :
    let names := recursiveNames (j + 1) p
    (∀ w ∈ ([0,1] : List Nat), ∃ s t, s ≠ t ∧
      (s,w) ∈ bidirected (encodeEdges names (recursion (j + 1) p)) ∧
      (t,w) ∈ bidirected (encodeEdges names (recursion (j + 1) p))) ∧
    ∃ s t, s ≠ t ∧
      (s,1) ∈ bidirected (encodeEdges names
        ((recursion (j + 1) p).filter fun (u,v) => u != "x" && v != "x")) ∧
      (t,1) ∈ bidirected (encodeEdges names
        ((recursion (j + 1) p).filter fun (u,v) => u != "x" && v != "x")) := by
  dsimp only
  have sub : skeleton p ⊆ recursion (j + 1) p := by
    intro e he
    apply (recursion_layer_edge_perm j p).symm.subset
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl he)))
  obtain ⟨h0, _, h1, _⟩ := skeleton_child_terminal_indices j p .b2
  have full (w : Nat) (hw : w ∈ ([0,1] : List Nat)) :
      ∃ s t, s ≠ t ∧
        (s,skeletonRelabel j p w) ∈ bidirected (encodeEdges (recursiveNames (j + 1) p)
          (recursion (j + 1) p)) ∧
        (t,skeletonRelabel j p w) ∈ bidirected (encodeEdges (recursiveNames (j + 1) p)
          (recursion (j + 1) p)) := by
    have hm : w ∈ ([0, 1, 11, 13, 22, 24] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide
    obtain ⟨s,t,hne,hs,ht⟩ := (skeleton_port_darts j p).1 w hm
    exact ⟨s,t,hne,encoded_darts_mono _ sub hs,encoded_darts_mono _ sub ht⟩
  constructor
  · intro w hw
    have hh := full w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simpa only [h0] using hh
    · simpa only [h1] using hh
  · obtain ⟨s,t,hne,hs,ht⟩ := (skeleton_port_darts j p).2 1 (by decide)
    rw [h1] at hs ht
    have subD : (skeleton p).filter (fun (u,v) => u != "x" && v != "x") ⊆
        (recursion (j + 1) p).filter (fun (u,v) => u != "x" && v != "x") := by
      intro e he
      obtain ⟨hm, hf⟩ := List.mem_filter.mp he
      exact List.mem_filter.mpr ⟨sub hm, hf⟩
    exact ⟨s,t,hne,encoded_darts_mono _ subD hs,encoded_darts_mono _ subD ht⟩


/-- C4/C5 construction: "Removing x leaves outerplanar pieces attached at
single vertices to the outerplane core." Any sublist of the recursive
recipe has both encoded endpoints in the duplicate-free index range.
After deleting x, both endpoints lie in the duplicate-free nonzero range. -/
theorem recursive_encoded_endpoint_coverage (j : Nat) (p : String)
    (E : List (String × String)) (hE : E ⊆ recursion j p) :
    let names := recursiveNames j p
    let vertices := List.range names.length
    let deleted := vertices.filter (· != 0)
    vertices.Nodup ∧ deleted.Nodup ∧
      (∀ e ∈ encodeEdges names E, e.1 ∈ vertices ∧ e.2 ∈ vertices) ∧
      (∀ e ∈ encodeEdges names (E.filter fun (u,v) => u != "x" && v != "x"),
        e.1 ∈ deleted ∧ e.2 ∈ deleted) := by
  dsimp only
  have bounded {u v : String} (he : (u,v) ∈ E) :
      (recursiveNames j p).idxOf u ∈ List.range (recursiveNames j p).length ∧
      (recursiveNames j p).idxOf v ∈ List.range (recursiveNames j p).length :=
    ⟨List.mem_range.mpr (recursive_endpoint_index j p u ⟨u,v,hE he,Or.inl rfl⟩).1,
      List.mem_range.mpr (recursive_endpoint_index j p v ⟨u,v,hE he,Or.inr rfl⟩).1⟩
  have nonzero {u : String} (hu : Incident (recursion j p) u) (hne : u ≠ "x") :
      (recursiveNames j p).idxOf u ≠ 0 := by
    intro h
    have hd := (recursive_endpoint_index j p u hu).2
    change (recursiveNames j p)[(recursiveNames j p).idxOf u]? = some u at hd
    rw [h] at hd
    exact hne (Option.some.inj hd).symm
  refine ⟨List.nodup_range, List.nodup_range.filter _, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨u,v⟩, hm, rfl⟩ := List.mem_map.mp he
    obtain ⟨hu,hv⟩ := bounded hm
    rcases le_total ((recursiveNames j p).idxOf u) ((recursiveNames j p).idxOf v) with h | h
    · simpa only [min_eq_left h, max_eq_right h] using And.intro hu hv
    · simpa only [min_eq_right h, max_eq_left h] using And.intro hv hu
  · intro e he
    obtain ⟨⟨u,v⟩, hm, rfl⟩ := List.mem_map.mp he
    obtain ⟨hm, hf⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true, bne_iff_ne] at hf
    obtain ⟨hu,hv⟩ := bounded hm
    have hu' : (recursiveNames j p).idxOf u ∈
        (List.range (recursiveNames j p).length).filter (· != 0) := List.mem_filter.mpr ⟨hu, bne_iff_ne.mpr
      (nonzero ⟨u,v,hE hm,Or.inl rfl⟩ hf.1)⟩
    have hv' : (recursiveNames j p).idxOf v ∈
        (List.range (recursiveNames j p).length).filter (· != 0) := List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr
      (nonzero ⟨u,v,hE hm,Or.inr rfl⟩ hf.2)⟩
    rcases le_total ((recursiveNames j p).idxOf u) ((recursiveNames j p).idxOf v) with h | h
    · simpa only [min_eq_left h, max_eq_right h] using And.intro hu' hv'
    · simpa only [min_eq_right h, max_eq_left h] using And.intro hv' hu'

end FractionalPlanar.Recursion
