import FractionalPlanar.FourCycleFreeGluing
import FractionalPlanar.Recursion.RecursiveGraph
import FractionalPlanar.Recursion.RecursiveIntersections

namespace FractionalPlanar.Recursion

private def edgeGraph (edges : List (String × String)) : SimpleGraph String :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ edges

private theorem edge_incident {edges : List (String × String)} {u v : String}
    (h : (edgeGraph edges).Adj u v) : Incident edges u := by
  rcases h.2 with he | he
  · exact ⟨u, v, he, Or.inl rfl⟩
  · exact ⟨v, u, he, Or.inr rfl⟩

private def attach (j : Nat) (p : String) : List Copy → SimpleGraph String
  | [] => edgeGraph (skeleton p)
  | c :: prior => edgeGraph (recursion j (p ++ c.prefix)) ⊔ attach j p prior

private theorem attach_adj {j : Nat} {p u v : String} {prior : List Copy} :
    (attach j p prior).Adj u v ↔
      (edgeGraph (skeleton p)).Adj u v ∨
        ∃ d ∈ prior, (edgeGraph (recursion j (p ++ d.prefix))).Adj u v := by
  induction prior with
  | nil => simp [attach]
  | cons c prior ih =>
    change (edgeGraph (recursion j (p ++ c.prefix))).Adj u v ∨ _ ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | h | ⟨d, hd, he⟩)
      · exact Or.inr ⟨c, Or.inl rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, Or.inr hd, he⟩
    · rintro (h | ⟨d, rfl | hd, he⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl he
      · exact Or.inr (Or.inr ⟨d, hd, he⟩)

private theorem edgeGraph_succ (j : Nat) (p : String) :
    edgeGraph (recursion (j + 1) p) = attach j p [.b2, .b4, .c2, .c4] := by
  ext u v
  rw [attach_adj]
  change (u ≠ v ∧ ((u, v) ∈ recursion (j + 1) p ∨ (v, u) ∈ recursion (j + 1) p)) ↔ _
  simp only [recursion, mem_layer]
  constructor
  · rintro ⟨hne, (h | ⟨c, h⟩) | (h | ⟨c, h⟩)⟩
    · exact Or.inl ⟨hne, Or.inl h⟩
    · exact Or.inr ⟨c, by cases c <;> decide, hne, Or.inl h⟩
    · exact Or.inl ⟨hne, Or.inr h⟩
    · exact Or.inr ⟨c, by cases c <;> decide, hne, Or.inr h⟩
  · rintro (⟨hne, h | h⟩ | ⟨c, _, hne, h | h⟩)
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hne, Or.inl (Or.inr ⟨c, h⟩)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨c, h⟩)⟩

private structure TerminalGap (G : SimpleGraph String) (a : String) : Prop where
  noEdge : ¬ G.Adj "x" a
  noTwoEdges : ∀ v, G.Adj "x" v → ¬ G.Adj v a

private theorem attach_free {j : Nat} {p : String} (prior : List Copy)
    (hn : prior.Nodup)
    (hs : FourCycleFree (edgeGraph (skeleton p)))
    (hsa : ∀ c : Copy, ¬ (edgeGraph (skeleton p)).Adj "x" ((p ++ c.prefix) ++ "a"))
    (hx : ∀ c : Copy, "x" ≠ (p ++ c.prefix) ++ "a")
    (hc : ∀ c : Copy, FourCycleFree (edgeGraph (recursion j (p ++ c.prefix))) ∧
      TerminalGap (edgeGraph (recursion j (p ++ c.prefix))) ((p ++ c.prefix) ++ "a")) :
    FourCycleFree (attach j p prior) := by
  induction prior with
  | nil => exact hs
  | cons c prior ih =>
    obtain ⟨hnc, hnp⟩ := List.nodup_cons.mp hn
    change FourCycleFree (edgeGraph (recursion j (p ++ c.prefix)) ⊔ attach j p prior)
    apply FourCycleFree.sup_of_twoTerminals (hc c).1 (ih hnp) _
      (hc c).2.noEdge _ (hc c).2.noTwoEdges
    · rintro v ⟨w, hw⟩ ⟨z, hz⟩
      apply (child_previous_intersection j p v c (· ∈ prior) hnc).mp
      refine ⟨edge_incident hw, ?_⟩
      rcases attach_adj.mp hz with h | ⟨d, hd, h⟩
      · exact Or.inl (edge_incident h)
      · exact Or.inr ⟨d, hd, edge_incident h⟩
    · intro h
      rcases attach_adj.mp h with h | ⟨d, hd, h⟩
      · exact hsa c h
      · have hne : c ≠ d := fun he => hnc (he ▸ hd)
        have ht := (child_skeleton_intersection j p ((p ++ c.prefix) ++ "a") c).mpr
          (Or.inr rfl)
        exact hx c ((children_intersection j p _ c d hne).mp
          ⟨ht.1, edge_incident h.symm⟩).symm

private theorem attach_gap {j : Nat} {p : String} (prior : List Copy)
    (hs : TerminalGap (edgeGraph (skeleton p)) (p ++ "a"))
    (hroot : ∀ c : Copy, ¬ Incident (recursion j (p ++ c.prefix)) (p ++ "a"))
    (hboundary : ∀ c : Copy,
      ¬ (edgeGraph (skeleton p)).Adj ((p ++ c.prefix) ++ "a") (p ++ "a")) :
    TerminalGap (attach j p prior) (p ++ "a") := by
  have rootEdge {v : String} (he : (attach j p prior).Adj v (p ++ "a")) :
      (edgeGraph (skeleton p)).Adj v (p ++ "a") := by
    rcases attach_adj.mp he with h | ⟨c, _, h⟩
    · exact h
    · exact (hroot c (edge_incident h.symm)).elim
  refine ⟨fun h => hs.noEdge (rootEdge h), ?_⟩
  intro v hx ha
  have ha' := rootEdge ha
  rcases attach_adj.mp hx with h | ⟨c, _, h⟩
  · exact hs.noTwoEdges v h ha'
  · rcases (child_skeleton_intersection j p v c).mp
        ⟨edge_incident h.symm, edge_incident ha'⟩ with hv | hv
    · exact hs.noEdge (hv ▸ ha')
    · exact hboundary c (hv ▸ ha')

private def ValidPrefix (p : String) : Prop :=
  p = "" ∨ 2 ≤ p.toList.length

private theorem valid_child (p : String) (c : Copy) : ValidPrefix (p ++ c.prefix) := by
  right
  rw [String.toList_append, List.length_append]
  have hlen : c.prefix.toList.length = 4 := by cases c <;> decide
  omega

private def relabel (p s : String) : String := if s = "x" then "x" else p ++ s

private theorem relabel_empty (s : String) : relabel "" s = s := by
  by_cases h : s = "x" <;> simp [relabel, h]

private theorem relabel_injective {p : String} (hp : ValidPrefix p) :
    Function.Injective (relabel p) := by
  rcases hp with rfl | hp
  · intro s t
    simpa only [relabel_empty] using (id : s = t → s = t)
  have notApex (s : String) : p ++ s ≠ "x" := by
    intro h
    have he := congrArg (fun t : String => t.toList.length) h
    change (p ++ s).toList.length = 1 at he
    rw [String.toList_append, List.length_append] at he
    omega
  intro s t h
  by_cases hs : s = "x" <;> by_cases ht : t = "x"
  · exact hs.trans ht.symm
  · exact (notApex t (by simpa [relabel, hs, ht] using h.symm)).elim
  · exact (notApex s (by simpa [relabel, hs, ht] using h)).elim
  · simpa [relabel, hs, ht] using h

private theorem map_orderedEdge (f : String → String) (u v : String) :
    (fun (e : String × String) => orderedEdge (f e.1) (f e.2)) (orderedEdge u v) =
      orderedEdge (f u) (f v) := by
  have symm (a b : String) : orderedEdge a b = orderedEdge b a := by
    unfold orderedEdge
    by_cases hab : a ≤ b <;> by_cases hba : b ≤ a
    · rw [String.le_antisymm hab hba]
    · simp [hab, hba]
    · simp [hab, hba]
    · exact ((String.le_total a b).elim hab hba).elim
  by_cases h : u ≤ v
  · rw [show orderedEdge u v = (u, v) by simp [orderedEdge, h]]
  · rw [show orderedEdge u v = (v, u) by simp [orderedEdge, h]]
    exact symm _ _

private def relabelEdges (f : String → String) (E : List (String × String)) :=
  E.map fun e => orderedEdge (f e.1) (f e.2)

private theorem base_relabel (p : String) :
    baseEdges p = relabelEdges (relabel p) (baseEdges "") := by
  simp only [baseEdges, relabelEdges, triangle, List.map_append, List.map_cons, List.map_nil,
    map_orderedEdge]
  rfl

private theorem edgeGraph_relabel (f : String ↪ String) (E : List (String × String)) :
    edgeGraph (relabelEdges f E) = (edgeGraph E).map f := by
  ext u v
  rw [SimpleGraph.map_adj]
  change u ≠ v ∧ ((u, v) ∈ relabelEdges f E ∨ (v, u) ∈ relabelEdges f E) ↔ _
  have forward {u v : String} (hne : u ≠ v) (h : (u, v) ∈ relabelEdges f E) :
      ∃ a b, (edgeGraph E).Adj a b ∧ f a = u ∧ f b = v := by
    obtain ⟨⟨a, b⟩, he, heq⟩ := List.mem_map.mp h
    change orderedEdge (f a) (f b) = (u, v) at heq
    unfold orderedEdge at heq
    split at heq
    · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
      exact ⟨a, b, ⟨fun hab => hne (ha.symm.trans ((congrArg f hab).trans hb)), Or.inl he⟩,
        ha, hb⟩
    · obtain ⟨hb, ha⟩ := Prod.mk.inj heq
      exact ⟨b, a, ⟨fun hba => hne (hb.symm.trans ((congrArg f hba).trans ha)), Or.inr he⟩,
        hb, ha⟩
  constructor
  · rintro ⟨hne, h | h⟩
    · exact forward hne h
    · obtain ⟨b, a, he, hb, ha⟩ := forward hne.symm h
      exact ⟨a, b, he.symm, ha, hb⟩
  · rintro ⟨a, b, he, rfl, rfl⟩
    refine ⟨f.injective.ne he.ne, ?_⟩
    have mem {a b : String} (h : (a, b) ∈ E) :
        (f a, f b) ∈ relabelEdges f E ∨ (f b, f a) ∈ relabelEdges f E := by
      have hm : orderedEdge (f a) (f b) ∈ relabelEdges f E :=
        List.mem_map.mpr ⟨(a, b), h, rfl⟩
      unfold orderedEdge at hm
      split at hm
      · exact Or.inl hm
      · exact Or.inr hm
    exact he.2.elim mem (fun h => (mem h).symm)

private theorem map_free (G : SimpleGraph String) (f : String ↪ String)
    (h : FourCycleFree G) : FourCycleFree (G.map f) := by
  intro u v w z huw hvz euv evw ewz ezu
  obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj f G _ _).mp euv
  obtain ⟨b', c, hbc, hb, rfl⟩ := (SimpleGraph.map_adj f G _ _).mp evw
  obtain ⟨c', d, hcd, hc, rfl⟩ := (SimpleGraph.map_adj f G _ _).mp ewz
  obtain ⟨d', a', hda, hd, ha⟩ := (SimpleGraph.map_adj f G _ _).mp ezu
  obtain rfl := f.injective hb
  obtain rfl := f.injective hc
  obtain rfl := f.injective hd
  obtain rfl := f.injective ha
  exact h _ _ _ _ (fun he => huw (congrArg f he)) (fun he => hvz (congrArg f he))
    hab hbc hcd hda

private theorem map_gap (G : SimpleGraph String) (f : String ↪ String)
    (hfx : f "x" = "x") {a : String} (h : TerminalGap G a) :
    TerminalGap (G.map f) (f a) := by
  refine ⟨?_, ?_⟩
  · intro he
    rw [← hfx] at he
    exact h.noEdge (SimpleGraph.map_adj_apply.mp he)
  · intro v hx ha
    rw [← hfx] at hx
    obtain ⟨x', v', he, hx', rfl⟩ := (SimpleGraph.map_adj f G _ _).mp hx
    obtain rfl := f.injective hx'
    exact h.noTwoEdges v' he (SimpleGraph.map_adj_apply.mp ha)

private theorem skeleton_relabel (p : String) :
    skeleton p = relabelEdges (relabel p) (skeleton "") := by
  rw [skeleton, layer_expanded p (fun _ => [])]
  unfold relabelEdges
  rw [skeleton, layer_expanded "" (fun _ => [])]
  simp only [List.append_nil, List.nil_append, String.append_assoc,
    List.map_append, triangle, List.map_cons, List.map_nil, map_orderedEdge]
  rfl

private def neighbors (E : List (String × String)) (v : String) : List String :=
  E.flatMap fun (a, b) => (if a = v then [b] else []) ++ (if b = v then [a] else [])

private def endpoints (E : List (String × String)) : List String :=
  E.flatMap fun (a, b) => [a, b]

private theorem neighbor_mem {E : List (String × String)} {v w : String}
    (h : (edgeGraph E).Adj v w) : w ∈ neighbors E v := by
  apply List.mem_flatMap.mpr
  rcases h.2 with he | he
  · exact ⟨(v, w), he, List.mem_append.mpr (Or.inl (by simp))⟩
  · exact ⟨(w, v), he, List.mem_append.mpr (Or.inr (by simp))⟩

private theorem endpoint_mem {E : List (String × String)} {v : String}
    (h : Incident E v) : v ∈ endpoints E := by
  obtain ⟨a, b, he, hv⟩ := h
  exact List.mem_flatMap.mpr ⟨(a, b), he, by simpa using hv⟩

private def fourCycleCheck (E : List (String × String)) : Bool :=
  (endpoints E).all fun u =>
    (neighbors E u).all fun v =>
      (neighbors E v).all fun w =>
        (neighbors E w).all fun z =>
          u == w || v == z || !(neighbors E z).contains u

private theorem check_free {E : List (String × String)} (h : fourCycleCheck E = true) :
    FourCycleFree (edgeGraph E) := by
  intro u v w z huw hvz euv evw ewz ezu
  have h1 := List.all_eq_true.mp h u (endpoint_mem (edge_incident euv))
  have h2 := List.all_eq_true.mp h1 v (neighbor_mem euv)
  have h3 := List.all_eq_true.mp h2 w (neighbor_mem evw)
  have h4 := List.all_eq_true.mp h3 z (neighbor_mem ewz)
  exact (by simpa [huw, hvz] using h4 : u ∉ neighbors E z) (neighbor_mem ezu)

private def gapCheck (E : List (String × String)) (a : String) : Bool :=
  !(neighbors E "x").contains a &&
    (neighbors E "x").all fun v => !(neighbors E v).contains a

private theorem check_gap {E : List (String × String)} {a : String}
    (h : gapCheck E a = true) : TerminalGap (edgeGraph E) a := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, ?_⟩
  · intro he
    exact (by simpa using h₁ : a ∉ neighbors E "x") (neighbor_mem he)
  · intro v hv ha
    have htest := List.all_eq_true.mp h₂ v (neighbor_mem hv)
    exact (by simpa using htest : a ∉ neighbors E v) (neighbor_mem ha)

private theorem check_nonadj {E : List (String × String)} {u v : String}
    (h : (neighbors E u).contains v = false) : ¬ (edgeGraph E).Adj u v := by
  intro he
  exact (by simpa using h : v ∉ neighbors E u) (neighbor_mem he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem base_local :
    FourCycleFree (edgeGraph (baseEdges "")) ∧ TerminalGap (edgeGraph (baseEdges "")) "a" :=
  ⟨check_free (by decide +kernel), check_gap (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem skeleton_local :
    FourCycleFree (edgeGraph (skeleton "")) ∧ TerminalGap (edgeGraph (skeleton "")) "a" :=
  ⟨check_free (by decide +kernel), check_gap (by decide +kernel)⟩

private theorem child_local (c : Copy) :
    ¬ (edgeGraph (skeleton "")).Adj "x" (c.prefix ++ "a") ∧
    ¬ (edgeGraph (skeleton "")).Adj (c.prefix ++ "a") "a" := by
  cases c <;> exact ⟨check_nonadj (by decide +kernel), check_nonadj (by decide +kernel)⟩

private theorem relabel_attachment (p : String) (c : Copy) :
    relabel p (c.prefix ++ "a") = (p ++ c.prefix) ++ "a" := by
  rw [String.append_assoc]
  cases c <;> rfl

private theorem root_absent {j : Nat} {p : String} (hp : ValidPrefix p) (c : Copy) :
    ¬ Incident (recursion j (p ++ c.prefix)) (p ++ "a") := by
  intro h
  rcases incident_recursion h with hx | ⟨s, hs⟩
  · have he : relabel p "a" = relabel p "x" := hx
    exact (by decide : ("a" : String) ≠ "x") (relabel_injective hp he)
  · have he : "a" = c.prefix ++ s :=
      cancel_prefix (by simpa only [String.append_assoc] using hs)
    have hl := congrArg (fun t : String => t.toList.length) he
    change 1 = (c.prefix ++ s).toList.length at hl
    rw [String.toList_append, List.length_append] at hl
    have hc : c.prefix.toList.length = 4 := by cases c <;> decide
    omega

private theorem edgeGraph_recursion_free (j : Nat) (p : String) (hp : ValidPrefix p) :
    FourCycleFree (edgeGraph (recursion j p)) ∧
      TerminalGap (edgeGraph (recursion j p)) (p ++ "a") := by
  induction j generalizing p with
  | zero =>
    let f : String ↪ String := ⟨relabel p, relabel_injective hp⟩
    have hfx : f "x" = "x" := rfl
    have hfa : f "a" = p ++ "a" := rfl
    change FourCycleFree (edgeGraph (baseEdges p)) ∧ TerminalGap (edgeGraph (baseEdges p)) _
    rw [base_relabel]
    change FourCycleFree (edgeGraph (relabelEdges f (baseEdges ""))) ∧
      TerminalGap (edgeGraph (relabelEdges f (baseEdges ""))) (f "a")
    rw [edgeGraph_relabel]
    exact ⟨map_free _ f base_local.1, map_gap _ f hfx base_local.2⟩
  | succ j ih =>
    let f : String ↪ String := ⟨relabel p, relabel_injective hp⟩
    have hfx : f "x" = "x" := rfl
    have hfa : f "a" = p ++ "a" := rfl
    have hfc (c : Copy) : f (c.prefix ++ "a") = (p ++ c.prefix) ++ "a" :=
      relabel_attachment p c
    have hs : edgeGraph (skeleton p) = (edgeGraph (skeleton "")).map f := by
      rw [skeleton_relabel]
      exact edgeGraph_relabel f _
    have hsfree : FourCycleFree (edgeGraph (skeleton p)) := hs.symm ▸ map_free _ f skeleton_local.1
    have hgap : TerminalGap (edgeGraph (skeleton p)) (p ++ "a") := by
      rw [hs, ← hfa]
      exact map_gap _ f hfx skeleton_local.2
    rw [edgeGraph_succ]
    refine ⟨attach_free _ (by decide) hsfree ?_ ?_
      (fun c => ih _ (valid_child p c)), attach_gap _ hgap (root_absent hp) ?_⟩
    · intro c he
      rw [hs, ← hfx, ← hfc c] at he
      exact (child_local c).1 (SimpleGraph.map_adj_apply.mp he)
    · intro c he
      rw [← hfx, ← hfc c] at he
      exact (by cases c <;> decide : "x" ≠ c.prefix ++ "a") (f.injective he)
    · intro c he
      rw [hs, ← hfc c, ← hfa] at he
      exact (child_local c).2 (SimpleGraph.map_adj_apply.mp he)

private theorem relabel_no_loops {E : List (String × String)} (f : String ↪ String)
    (h : ∀ u v, (u, v) ∈ E → u ≠ v) :
    ∀ u v, (u, v) ∈ relabelEdges f E → u ≠ v := by
  intro u v hm
  obtain ⟨⟨a, b⟩, he, heq⟩ := List.mem_map.mp hm
  change orderedEdge (f a) (f b) = (u, v) at heq
  unfold orderedEdge at heq
  split at heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact f.injective.ne (h a b he)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact (f.injective.ne (h a b he)).symm

private theorem checked_no_loops {E : List (String × String)}
    (h : (E.all fun (u, v) => u != v) = true) :
    ∀ u v, (u, v) ∈ E → u ≠ v := by
  intro u v he
  simpa using List.all_eq_true.mp h (u, v) he

private theorem recursive_edges_distinct_at (j : Nat) :
    ∀ (p : String), ValidPrefix p → ∀ u v, (u, v) ∈ recursion j p → u ≠ v := by
  induction j with
  | zero =>
    intro p hp
    let f : String ↪ String := ⟨relabel p, relabel_injective hp⟩
    rw [recursion, base_relabel]
    exact relabel_no_loops f (checked_no_loops (by decide +kernel))
  | succ j ih =>
    intro p hp u v he
    rcases (mem_layer p (recursion j) (u, v)).mp he with h | ⟨c, h⟩
    · let f : String ↪ String := ⟨relabel p, relabel_injective hp⟩
      rw [skeleton_relabel] at h
      exact relabel_no_loops f (checked_no_loops (by decide +kernel)) u v h
    · exact ih _ (valid_child p c) u v h

/-- C4 and C5, “simple ... graphs (B_j)”:
the raw edge recipe at every depth already has distinct endpoints on each edge. -/
theorem recursive_edges_distinct (j : Nat) :
    ∀ u v, (u, v) ∈ recursion j "" → u ≠ v :=
  recursive_edges_distinct_at j "" (Or.inl rfl)

/-- C4/C5 construction: “The new upper terminal is a.”
The child recipe contains no edge with both endpoints among its terminals,
including loops at either terminal. -/
theorem child_edge_not_between_terminals (j : Nat) (p : String) (c : Copy)
    {u v : String} (he : (u, v) ∈ recursion j (p ++ c.prefix))
    (hu : u = "x" ∨ u = (p ++ c.prefix) ++ "a")
    (hv : v = "x" ∨ v = (p ++ c.prefix) ++ "a") : False := by
  have hp := valid_child p c
  have hne := recursive_edges_distinct_at j _ hp u v he
  have hg := (edgeGraph_recursion_free j _ hp).2.noEdge
  rcases hu with rfl | rfl <;> rcases hv with h | h
  · exact hne h.symm
  · exact hg ⟨fun hh => hne (hh.trans h.symm), Or.inl (h ▸ he)⟩
  · exact hg ⟨fun hh => hne (hh.symm.trans h.symm), Or.inr (h ▸ he)⟩
  · exact hne h.symm

/-- C4 and C5, “the simple planar four-cycle-free graphs (B_j)”:
at every depth the recursively specified simple graph has no four-cycle as a subgraph. -/
theorem recursive_no_four_cycle (j : Nat) : FourCycleFree (recursiveGraph j) := by
  intro u v w z huw hvz euv evw ewz ezu
  have lift {a b : vertexSupport j} (h : (recursiveGraph j).Adj a b) :
      (edgeGraph (recursion j "")).Adj a.val b.val :=
    ⟨fun he => h.1 (Subtype.ext he), h.2⟩
  exact (edgeGraph_recursion_free j "" (Or.inl rfl)).1 u.val v.val w.val z.val
    (fun he => huw (Subtype.ext he)) (fun he => hvz (Subtype.ext he))
    (lift euv) (lift evw) (lift ewz) (lift ezu)

end FractionalPlanar.Recursion
