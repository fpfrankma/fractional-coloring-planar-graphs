import FractionalPlanar.Recursion.Recursion
import Mathlib.Tactic.Tauto

namespace FractionalPlanar.Recursion

/-- Labels incident with at least one listed edge. -/
def Incident (edges : List (String × String)) (v : String) : Prop :=
  ∃ u w, (u, w) ∈ edges ∧ (v = u ∨ v = w)

theorem incident_append {E F : List (String × String)} {v : String} :
    Incident (E ++ F) v ↔ Incident E v ∨ Incident F v := by
  simp only [Incident, List.mem_append]
  constructor
  · rintro ⟨u, w, h | h, hv⟩
    · exact Or.inl ⟨u, w, h, hv⟩
    · exact Or.inr ⟨u, w, h, hv⟩
  · rintro (⟨u, w, h, hv⟩ | ⟨u, w, h, hv⟩)
    · exact ⟨u, w, Or.inl h, hv⟩
    · exact ⟨u, w, Or.inr h, hv⟩

@[simp] theorem incident_edge (u w v : String) :
    Incident [orderedEdge u w] v ↔ v = u ∨ v = w := by
  unfold orderedEdge
  split <;> simp [Incident, or_comm]

@[simp] theorem incident_triangle (a b c v : String) :
    Incident (triangle a b c) v ↔ v = a ∨ v = b ∨ v = c := by
  change Incident ([orderedEdge a b] ++ [orderedEdge b c] ++ [orderedEdge c a]) v ↔ _
  simp only [incident_append, incident_edge]
  tauto

/-- The four relative prefixes reserved for the recursive copies. -/
inductive Copy
  | b2 | b4 | c2 | c4
  deriving DecidableEq

def Copy.prefix : Copy → String
  | .b2 => "BD2_"
  | .b4 => "BD4_"
  | .c2 => "CD2_"
  | .c4 => "CD4_"

def skeleton (p : String) := layer p (fun _ => [])

theorem layer_expanded (p : String) (child : String → List (String × String)) :
    layer p child =
      triangle (p ++ "a") (p ++ "b") (p ++ "c") ++
      triangle (p ++ "b") (p ++ "Bv1") (p ++ "By1") ++
      [orderedEdge "x" (p ++ "By1")] ++
      triangle (p ++ "Bv1") (p ++ "Bv2") (p ++ "By2") ++
      triangle (p ++ "By2") ((p ++ "BD2") ++ "_a") (p ++ "BD2w") ++
      [orderedEdge "x" (p ++ "BD2w")] ++
      child (p ++ "BD2_") ++
      triangle (p ++ "Bv2") (p ++ "Bv3") (p ++ "By3") ++
      [orderedEdge "x" (p ++ "By3")] ++
      triangle (p ++ "Bv3") (p ++ "a") (p ++ "By4") ++
      triangle (p ++ "By4") ((p ++ "BD4") ++ "_a") (p ++ "BD4w") ++
      [orderedEdge "x" (p ++ "BD4w")] ++
      child (p ++ "BD4_") ++
      triangle (p ++ "c") (p ++ "Cv1") (p ++ "Cy1") ++
      [orderedEdge "x" (p ++ "Cy1")] ++
      triangle (p ++ "Cv1") (p ++ "Cv2") (p ++ "Cy2") ++
      triangle (p ++ "Cy2") ((p ++ "CD2") ++ "_a") (p ++ "CD2w") ++
      [orderedEdge "x" (p ++ "CD2w")] ++
      child (p ++ "CD2_") ++
      triangle (p ++ "Cv2") (p ++ "Cv3") (p ++ "Cy3") ++
      [orderedEdge "x" (p ++ "Cy3")] ++
      triangle (p ++ "Cv3") (p ++ "a") (p ++ "Cy4") ++
      triangle (p ++ "Cy4") ((p ++ "CD4") ++ "_a") (p ++ "CD4w") ++
      [orderedEdge "x" (p ++ "CD4w")] ++
      child (p ++ "CD4_") := by
  simp only [layer, List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc]
  simp only [String.append_assoc] <;> rfl

private theorem exists_copy (P : Copy → Prop) :
    (∃ c, P c) ↔ P .b2 ∨ P .b4 ∨ P .c2 ∨ P .c4 := by
  constructor
  · rintro ⟨c, h⟩
    cases c
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact ⟨.b2, h⟩
    · exact ⟨.b4, h⟩
    · exact ⟨.c2, h⟩
    · exact ⟨.c4, h⟩

set_option maxHeartbeats 1500000 in
theorem mem_layer (p : String) (child : String → List (String × String))
    (e : String × String) :
    e ∈ layer p child ↔ e ∈ skeleton p ∨ ∃ c : Copy, e ∈ child (p ++ c.prefix) := by
  rw [exists_copy, skeleton, layer_expanded p child, layer_expanded p (fun _ => [])]
  simp only [Copy.prefix, List.append_nil, List.nil_append, List.mem_append]
  tauto

theorem incident_layer (p : String) (child : String → List (String × String)) (v : String) :
    Incident (layer p child) v ↔
      Incident (skeleton p) v ∨ ∃ c : Copy, Incident (child (p ++ c.prefix)) v := by
  constructor
  · rintro ⟨u, w, he, hv⟩
    rcases (mem_layer p child _).mp he with h | ⟨c, h⟩
    · exact Or.inl ⟨u, w, h, hv⟩
    · exact Or.inr ⟨c, u, w, h, hv⟩
  · rintro (⟨u, w, h, hv⟩ | ⟨c, u, w, h, hv⟩)
    · exact ⟨u, w, (mem_layer p child _).mpr (Or.inl h), hv⟩
    · exact ⟨u, w, (mem_layer p child _).mpr (Or.inr ⟨c, h⟩), hv⟩

private def skeletonLabels : List String :=
  ["a", "b", "c", "Bv1", "Bv2", "Bv3", "Cv1", "Cv2", "Cv3",
   "By1", "By2", "By3", "By4", "Cy1", "Cy2", "Cy3", "Cy4",
   "BD2_a", "BD4_a", "CD2_a", "CD4_a", "BD2w", "BD4w", "CD2w", "CD4w"]

private theorem mem_prefixed {p v : String} {labels : List String} :
    v ∈ labels.map (p ++ ·) ↔ ∃ s ∈ labels, v = p ++ s := by
  simp only [List.mem_map, eq_comm]

set_option maxHeartbeats 500000 in
private theorem incident_skeleton (p v : String) :
    Incident (skeleton p) v ↔ v = "x" ∨ ∃ s ∈ skeletonLabels, v = p ++ s := by
  rw [← mem_prefixed, skeleton, layer_expanded]
  simp only [List.append_nil, List.nil_append, incident_append, incident_edge, incident_triangle,
    String.append_assoc, skeletonLabels, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  tauto

private theorem incident_base (p v : String) :
    Incident (baseEdges p) v ↔ v = "x" ∨
      ∃ s ∈ ["a", "p1", "p2", "p3", "q1", "q2", "q3"], v = p ++ s := by
  change Incident (triangle (p ++ "p1") (p ++ "p2") (p ++ "p3") ++
      triangle (p ++ "q1") (p ++ "q2") (p ++ "q3") ++
      ([orderedEdge (p ++ "p3") (p ++ "q3")] ++ [orderedEdge "x" (p ++ "p1")] ++
      [orderedEdge "x" (p ++ "q1")] ++ [orderedEdge (p ++ "a") (p ++ "p2")] ++
      [orderedEdge (p ++ "a") (p ++ "q2")])) v ↔ _
  rw [← mem_prefixed]
  simp only [incident_append, incident_edge, incident_triangle, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem incident_recursion {j : Nat} {p v : String}
    (h : Incident (recursion j p) v) : v = "x" ∨ ∃ s, v = p ++ s := by
  induction j generalizing p with
  | zero =>
    rcases (incident_base p v).mp h with h | ⟨s, _, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, h⟩
  | succ j ih =>
    rw [recursion, incident_layer] at h
    rcases h with h | ⟨c, hc⟩
    · rcases (incident_skeleton p v).mp h with h | ⟨s, _, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, h⟩
    · rcases ih hc with h | ⟨s, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c.prefix ++ s, by simpa only [String.append_assoc] using h⟩

theorem recursion_terminals (j : Nat) (p : String) :
    Incident (recursion j p) "x" ∧ Incident (recursion j p) (p ++ "a") := by
  cases j with
  | zero =>
    exact ⟨(incident_base _ _).mpr (Or.inl rfl),
      (incident_base _ _).mpr (Or.inr ⟨"a", by decide, rfl⟩)⟩
  | succ j =>
    exact ⟨(incident_layer _ _ _).mpr (Or.inl ((incident_skeleton _ _).mpr (Or.inl rfl))),
      (incident_layer _ _ _).mpr
        (Or.inl ((incident_skeleton _ _).mpr (Or.inr ⟨"a", by decide, rfl⟩)))⟩

theorem cancel_prefix {p s t : String} (h : p ++ s = p ++ t) : s = t := by
  apply String.toList_inj.mp
  apply List.append_inj_right (s₁ := p.toList) (s₂ := p.toList) _ rfl
  simpa only [String.toList_append] using congrArg String.toList h

private theorem prefix_take (c : Copy) (s : String) :
    (c.prefix ++ s).toList.take 4 = c.prefix.toList := by
  rw [String.toList_append]
  exact List.take_left' (by cases c <;> decide)

private theorem skeleton_at_prefix (c : Copy) {s : String} (hs : s ∈ skeletonLabels)
    (h : s.toList.take 4 = c.prefix.toList) : s = c.prefix ++ "a" := by
  have check (c : Copy) : (skeletonLabels.all fun t =>
      (t.toList.take 4 == c.prefix.toList) == false || t == c.prefix ++ "a") = true := by
    cases c <;> decide
  have htest := List.all_eq_true.mp (check c) s hs
  simpa [h] using htest

/-- C4 and C5 construction, “All copies have disjoint interiors.”
the incident vertex sets of distinct children intersect precisely at x. -/
theorem children_intersection (j : Nat) (p v : String) (c d : Copy) (hne : c ≠ d) :
    (Incident (recursion j (p ++ c.prefix)) v ∧
      Incident (recursion j (p ++ d.prefix)) v) ↔ v = "x" := by
  constructor
  · rintro ⟨hc, hd⟩
    rcases incident_recursion hc with h | ⟨s, hs⟩
    · exact h
    rcases incident_recursion hd with h | ⟨t, ht⟩
    · exact h
    have eq : c.prefix ++ s = d.prefix ++ t :=
      cancel_prefix (by simpa only [String.append_assoc] using hs.symm.trans ht)
    have hp := congrArg (fun u : String => u.toList.take 4) eq
    simp only [prefix_take] at hp
    have hinj (c d : Copy) : c.prefix.toList = d.prefix.toList → c = d := by
      cases c <;> cases d <;> decide
    exact (hne (hinj _ _ hp)).elim
  · rintro rfl
    exact ⟨(recursion_terminals _ _).1, (recursion_terminals _ _).1⟩

/-- C4 and C5 construction, “a copy B_j(x,z)” in each indirect spoke:
each child meets the skeleton precisely at x and its corresponding attachment vertex. -/
theorem child_skeleton_intersection (j : Nat) (p v : String) (c : Copy) :
    (Incident (recursion j (p ++ c.prefix)) v ∧ Incident (skeleton p) v) ↔
      v = "x" ∨ v = (p ++ c.prefix) ++ "a" := by
  constructor
  · rintro ⟨hc, hk⟩
    rcases incident_recursion hc with h | ⟨t, ht⟩
    · exact Or.inl h
    rcases (incident_skeleton p v).mp hk with h | ⟨s, hs, he⟩
    · exact Or.inl h
    have eq : s = c.prefix ++ t :=
      cancel_prefix (by simpa only [String.append_assoc] using he.symm.trans ht)
    have htake : s.toList.take 4 = c.prefix.toList := by rw [eq, prefix_take]
    exact Or.inr (by rw [he, skeleton_at_prefix c hs htake, String.append_assoc])
  · rintro (rfl | rfl)
    · exact ⟨(recursion_terminals _ _).1, (incident_skeleton _ _).mpr (Or.inl rfl)⟩
    · refine ⟨(recursion_terminals _ _).2,
        (incident_skeleton _ _).mpr (Or.inr ⟨c.prefix ++ "a", ?_, String.append_assoc ..⟩)⟩
      cases c <;> decide

/-- C4 and C5 construction, “All copies have disjoint interiors.”
the overlap is unchanged after any collection of the other children is added. -/
theorem child_previous_intersection (j : Nat) (p v : String) (c : Copy)
    (prior : Copy → Prop) (hc : ¬ prior c) :
    (Incident (recursion j (p ++ c.prefix)) v ∧
      (Incident (skeleton p) v ∨ ∃ d, prior d ∧ Incident (recursion j (p ++ d.prefix)) v)) ↔
      v = "x" ∨ v = (p ++ c.prefix) ++ "a" := by
  constructor
  · rintro ⟨hi, hs | ⟨d, hd, hj⟩⟩
    · exact (child_skeleton_intersection j p v c).mp ⟨hi, hs⟩
    · have hne : c ≠ d := fun h => hc (h ▸ hd)
      exact Or.inl ((children_intersection j p v c d hne).mp ⟨hi, hj⟩)
  · intro h
    obtain ⟨hi, hs⟩ := (child_skeleton_intersection j p v c).mpr h
    exact ⟨hi, Or.inl hs⟩

end FractionalPlanar.Recursion
