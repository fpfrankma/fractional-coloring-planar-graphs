import FractionalPlanar.Recursion.EdgeCount
import FractionalPlanar.Recursion.RecursiveGraph

/-! The released depth-two graph is the recursive graph on its endpoint support. -/

namespace FractionalPlanar.Recursion

private def releasedEndpoints : Finset ℕ :=
  (edges.flatMap fun (u, v) => [u, v]).toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Evaluate the 411 released edges once to obtain their endpoint set.
private theorem releasedEndpoints_eq : releasedEndpoints = Finset.range 218 := by
  decide +kernel

-- C5: “the depth-two graph has 218 vertices and 411 edges”.
-- Each released index occurs as an endpoint, so the release has no extra vertices.
theorem released_vertex_incident (i : Fin 218) :
    ∃ e ∈ edges, i.val = e.1 ∨ i.val = e.2 := by
  have hi : i.val ∈ releasedEndpoints := by
    rw [releasedEndpoints_eq]
    exact Finset.mem_range.mpr i.isLt
  simpa only [releasedEndpoints, List.mem_toFinset, List.mem_flatMap,
    Prod.exists, List.mem_cons, List.not_mem_nil, or_false] using hi

private theorem name_mem_support (i : Fin 218) : vertexNames[i.val]! ∈ vertexSupport 2 := by
  obtain ⟨⟨u, v⟩, he, hi | hi⟩ := released_vertex_incident i <;>
    have hm : (vertexNames[u]!, vertexNames[v]!) ∈ recursion 2 "" :=
      released_edges_eq_recursion.2.2.2.mem_iff.mp (List.mem_map.mpr ⟨_, he, rfl⟩)
  all_goals
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨_, hm, by
      simp only [hi, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]⟩

private def releasedName (i : Fin 218) : vertexSupport 2 :=
  ⟨vertexNames[i.val]!, name_mem_support i⟩

private theorem releasedName_injective : Function.Injective releasedName := by
  intro i k h
  have hi : i.val < vertexNames.length := released_edges_eq_recursion.1.symm ▸ i.isLt
  have hk : k.val < vertexNames.length := released_edges_eq_recursion.1.symm ▸ k.isLt
  have he : vertexNames[i.val]! = vertexNames[k.val]! :=
    congrArg Subtype.val h
  rw [getElem!_pos vertexNames i.val hi, getElem!_pos vertexNames k.val hk] at he
  exact Fin.ext (released_edges_eq_recursion.2.1.getElem_inj_iff.mp he)

private theorem releasedName_surjective : Function.Surjective releasedName := by
  intro x
  obtain ⟨⟨a, b⟩, he, hx⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp x.property)
  obtain ⟨⟨u, v⟩, huv, hn⟩ := List.mem_map.mp
    (released_edges_eq_recursion.2.2.2.mem_iff.mpr he)
  have hb := released_size.2.2.2 _ huv
  have h := congrArg Prod.fst hn
  have k := congrArg Prod.snd hn
  rcases (show x.val = a ∨ x.val = b by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hx) with hxa | hxb
  · exact ⟨⟨u, hb.1.trans hb.2⟩, Subtype.ext (h.trans hxa.symm)⟩
  · exact ⟨⟨v, hb.2⟩, Subtype.ext (k.trans hxb.symm)⟩

private theorem released_ordered_mem (i k : Fin 218) :
    ((releasedName i).val, (releasedName k).val) ∈ recursion 2 "" ↔
      (i.val, k.val) ∈ edges := by
  rw [← released_edges_eq_recursion.2.2.2.mem_iff]
  constructor
  · intro he
    obtain ⟨⟨u, v⟩, huv, hn⟩ := List.mem_map.mp he
    have hb := released_size.2.2.2 _ huv
    let a : Fin 218 := ⟨u, hb.1.trans hb.2⟩
    let b : Fin 218 := ⟨v, hb.2⟩
    have ha : releasedName a = releasedName i := Subtype.ext (congrArg Prod.fst hn)
    have hc : releasedName b = releasedName k := Subtype.ext (congrArg Prod.snd hn)
    have hpair : (u, v) = (i.val, k.val) :=
      Prod.ext (congrArg Fin.val (releasedName_injective ha))
        (congrArg Fin.val (releasedName_injective hc))
    exact hpair ▸ huv
  · intro he
    exact List.mem_map.mpr ⟨_, he, rfl⟩

/-- C5: “the depth-two graph has 218 vertices and 411 edges”.
The released indices and the recursive endpoint support are isomorphic as
graphs, with the forward map given by the released vertex-name table. -/
noncomputable def releasedRecursionIso : B2 ≃g recursiveGraph 2 where
  toEquiv := Equiv.ofBijective releasedName ⟨releasedName_injective, releasedName_surjective⟩
  map_rel_iff' := by
    intro i k
    change (releasedName i ≠ releasedName k ∧
      (((releasedName i).val, (releasedName k).val) ∈ recursion 2 "" ∨
        ((releasedName k).val, (releasedName i).val) ∈ recursion 2 "")) ↔
      adj i.val k.val = true
    rw [released_ordered_mem, released_ordered_mem, adj_iff]
    constructor
    · rintro ⟨_, h | h⟩
      · have ht := (released_size.2.2.2 _ h).1.le
        simpa only [min_eq_left ht, max_eq_right ht] using h
      · have ht := (released_size.2.2.2 _ h).1.le
        simpa only [min_eq_right ht, max_eq_left ht] using h
    · intro h
      rcases le_total i.val k.val with ht | ht
      · rw [min_eq_left ht, max_eq_right ht] at h
        exact ⟨fun he => (released_size.2.2.2 _ h).1.ne
          (congrArg Fin.val (releasedName_injective he)), Or.inl h⟩
      · rw [min_eq_right ht, max_eq_left ht] at h
        exact ⟨fun he => (released_size.2.2.2 _ h).1.ne
          (congrArg Fin.val (releasedName_injective he)).symm, Or.inr h⟩

/-- C5: “In this construction the depth-two graph has 218 vertices and 411 edges”.
The adjacency-preserving bijection from the release to the recursive graph
sends each index to its published label. -/
theorem released_depth_two_matches_recursion :
    ∃ e : B2 ≃g recursiveGraph 2, ∀ i : Fin 218, (e i).val = vertexNames[i.val]! :=
  ⟨releasedRecursionIso, fun _ => rfl⟩

/-- C5: “the depth-two graph has 218 vertices and 411 edges”.
The vertex count is taken on the recursive graph's endpoint support. -/
theorem recursive_depth_two_vertex_count : Fintype.card (vertexSupport 2) = 218 := by
  simpa using (Fintype.card_congr releasedRecursionIso.toEquiv).symm

end FractionalPlanar.Recursion
