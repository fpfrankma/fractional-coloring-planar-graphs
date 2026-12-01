import FractionalPlanar.Recursion.UnitPools
import FractionalPlanar.Recursion.LayerEdgeMembership

/-! Attach the four labelled lower-spoke triangles to the accumulated ears. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

set_option maxHeartbeats 60000

private abbrev S := Bool × Bool

private def idx (k : S) : Fin 4 := if k.2 then 3 else 1
private def tip (p : String) (k : S) := spokeTip p k.1 k.2
private def root (p : String) (k : S) := spokeStem p k.1 k.2 ++ "_a"
private def spoke (p : String) (k : S) := lowerSpokeEdges p k.1 k.2
private abbrev ears (p : String) := rimEarEdges p layerEarOrder

/-- Add lower spokes in reverse order of their list. -/
def spokeAssembly (p : String) : List (Bool × Bool) → List (String × String)
  | [] => rimEarEdges p layerEarOrder
  | k :: ks => spokeAssembly p ks ++ lowerSpokeEdges p k.1 k.2

private theorem incident_spokeAssembly (p v : String) (ks : List S) :
    Incident (spokeAssembly p ks) v ↔ Incident (ears p) v ∨ ∃ k ∈ ks, Incident (spoke p k) v := by
  induction ks with
  | nil => simp [spokeAssembly]
  | cons k ks ih =>
    simp only [spokeAssembly, incident_append, ih, List.mem_cons]
    constructor
    · rintro ((h | ⟨j,hj,h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨j,Or.inr hj,h⟩
      · exact Or.inr ⟨k,Or.inl rfl,h⟩
    · rintro (h | ⟨j,rfl | hj,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨j,hj,h⟩)

private theorem ear_support (p v : String) (hv : Incident (ears p) v) :
    v = "x" ∨ (∃ s i, v = p ++ rimSuffix s i) ∨ ∃ s i, v = p ++ earSuffix s i := by
  rcases (incident_rimEars p v _).mp hv with h | ⟨⟨s,i⟩,_,h⟩
  · simp only [twoRimEdges, incident_append, incident_triangle, incident_palette_rim] at h
    rcases h with ((h | h | h) | h | h | h | h | h) | h | h | h | h | h
    all_goals
      apply Or.inr
      apply Or.inl
      first
      | exact ⟨false,4,h⟩
      | exact ⟨false,0,h⟩
      | exact ⟨true,0,h⟩
      | exact ⟨false,1,h⟩
      | exact ⟨false,2,h⟩
      | exact ⟨false,3,h⟩
      | exact ⟨true,1,h⟩
      | exact ⟨true,2,h⟩
      | exact ⟨true,3,h⟩
  · rw [incident_palette_ear] at h
    rcases h with h | h | h | ⟨_,h⟩
    · exact Or.inr (Or.inl ⟨s,i.castSucc,h⟩)
    · exact Or.inr (Or.inl ⟨s,i.succ,h⟩)
    · exact Or.inr (Or.inr ⟨s,i,h⟩)
    · exact Or.inl h

private def freshSuffixes (k : S) : List String :=
  [root "" k, spokeStem "" k.1 k.2 ++ "w"]

private def spokeSuffixes (k : S) : List String := tip "" k :: freshSuffixes k

private theorem root_labels (p : String) (k : S) :
    root p k = p ++ root "" k := by simp [root, spokeStem, String.append_assoc]

private theorem tip_labels (p : String) (k : S) :
    tip p k = p ++ earSuffix k.1 (idx k) := by
  rcases k with ⟨s,d⟩
  cases s <;> cases d <;> rfl

private theorem tip_in_ears (p : String) (k : S) : Incident (ears p) (tip p k) := by
  rw [tip_labels]
  exact (incident_rimEars p _ _).mpr (Or.inr ⟨(k.1,idx k),
    layer_ear_order_complete.2 _ _, (incident_palette_ear p _ _ _).mpr
      (Or.inr (Or.inr (Or.inl rfl)))⟩)

private theorem spoke_support (p v : String) (k : S) (hv : Incident (spoke p k) v) :
    v = "x" ∨ v = tip p k ∨ ∃ s ∈ freshSuffixes k, v = p ++ s := by
  rcases (incident_palette_spoke p v k.1 k.2).mp hv with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, h.trans (root_labels p k)⟩)
  · refine Or.inr (Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩)
    simpa [spokeStem, String.append_assoc] using h

private theorem disjoint_rim : ∀ (k : S) t (i : Fin 5), rimSuffix t i ∉ freshSuffixes k := by
  rintro ⟨s,d⟩
  cases s <;> cases d <;> decide
private theorem disjoint_ear : ∀ (k : S) t (i : Fin 4), earSuffix t i ∉ freshSuffixes k := by
  rintro ⟨s,d⟩
  cases s <;> cases d <;> decide
private theorem disjoint_spoke : ∀ (k l : S), k ≠ l → ∀ s ∈ freshSuffixes k,
    s ∉ spokeSuffixes l := by
  intro k l h s hs
  have test : ∀ k l : S, k ≠ l →
      (freshSuffixes k).all (fun t => !(spokeSuffixes l).contains t) = true := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have ht := List.all_eq_true.mp (test k l h) s hs
  simpa only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] using ht

-- “All other vertices of each patch are fresh.”
-- A new lower spoke meets the assembled ears and older spokes only at x and its own tip.
private theorem spoke_shared_subset (p : String) (k : Bool × Bool) (ks : List (Bool × Bool))
    (fresh : k ∉ ks) (v : String) (hl : Incident (spokeAssembly p ks) v)
    (hr : Incident (lowerSpokeEdges p k.1 k.2) v) :
    v = "x" ∨ v = spokeTip p k.1 k.2 := by
  rcases spoke_support p v k hr with h | h | ⟨s,hs,he⟩
  · exact Or.inl h
  · exact Or.inr h
  rcases (incident_spokeAssembly p v ks).mp hl with ha | ⟨l,hl,h⟩
  · rcases ear_support p v ha with h | ⟨t,i,h⟩ | ⟨t,i,h⟩
    · exact Or.inl h
    · exact (disjoint_rim k t i (by rw [cancel_prefix (h.symm.trans he)]; exact hs)).elim
    · exact (disjoint_ear k t i (by rw [cancel_prefix (h.symm.trans he)]; exact hs)).elim
  · have hne : k ≠ l := fun e => fresh (e ▸ hl)
    rcases spoke_support p v l h with h | h | ⟨t,ht,h⟩
    · exact Or.inl h
    · have htip : tip p l = p ++ tip "" l := by simp [tip, spokeTip]
      have eq := cancel_prefix (he.symm.trans (h.trans htip))
      exact (disjoint_spoke k l hne s hs (List.mem_cons.mpr (Or.inl eq))).elim
    · have eq := cancel_prefix (he.symm.trans h)
      exact (disjoint_spoke k l hne s hs (List.mem_cons.mpr (Or.inr (eq.symm ▸ ht)))).elim

-- “All other vertices of each patch are fresh.”
-- Every lower-spoke join has exactly the apex and its ear tip in common.
theorem successive_spoke_intersection (p : String) (k : Bool × Bool)
    (ks : List (Bool × Bool)) (fresh : k ∉ ks) (v : String) :
    (Incident (spokeAssembly p ks) v ∧ Incident (lowerSpokeEdges p k.1 k.2) v) ↔
      v = "x" ∨ v = spokeTip p k.1 k.2 := by
  constructor
  · rintro ⟨hl,hr⟩
    exact spoke_shared_subset p k ks fresh v hl hr
  · rintro (rfl | rfl)
    · have hx : Incident (ears p) "x" := by
        apply (incident_rimEars p _ _).mpr
        exact Or.inr ⟨(false,0), layer_ear_order_complete.2 false 0,
          (incident_palette_ear p _ false 0).mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))⟩
      exact ⟨(incident_spokeAssembly p _ ks).mpr (Or.inl hx),
        (incident_palette_spoke p _ _ _).mpr (Or.inl rfl)⟩
    · exact ⟨(incident_spokeAssembly p _ ks).mpr (Or.inl (tip_in_ears p k)),
        (incident_palette_spoke p _ _ _).mpr (Or.inr (Or.inl rfl))⟩

private theorem lower_unit (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (k : S) (r u : ℝ) (hr : 3 ≤ r) (hu : 0 ≤ u) (hL : 0 ≤ 4-r-u) :
    ∃ pool : UnitPools (spoke p k) r,
      vertexCover pool.first.colors (tip p k) = 4-r-u ∧
      vertexCover pool.first.colors (root p k) = u := by
  obtain ⟨t⟩ := labelled_lower_spoke_palettes p hp k.1 k.2 r u hr hu hL
  have ht := t.cover (tip p k) (4-r-u) (by simp [tip])
  have hz := t.cover (root p k) u (by simp [root])
  have hw := t.cover (spokeStem p k.1 k.2 ++ "w") 0 (by simp)
  refine ⟨⟨t.first,t.second,?_⟩,ht.1,hz.1⟩
  intro v hv
  rcases (incident_palette_spoke p v k.1 k.2).mp hv with rfl | rfl | rfl | rfl
  · simp [t.first.apex_cover, t.second.apex_cover]
  · change vertexCover t.first.colors (tip p k) + vertexCover t.second.colors (tip p k) = 1
    rw [ht.1, ht.2]
    ring
  · change vertexCover t.first.colors (root p k) + vertexCover t.second.colors (root p k) = 1
    rw [hz.1, hz.2]
    ring
  · linarith [hw.1, hw.2]

-- “align each D_k coloring at its tip and x by pool permutations.”
-- The four lower triangles can be added before their recursive interiors.
theorem successive_spoke_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (r u H : ℝ) (hr : 3 ≤ r) (hr' : r ≤ 33 / 10)
    (hu : 0 ≤ u) (hu' : u ≤ 2*r-6) (hH : 0 ≤ H) (hH' : H ≤ 2*r-6)
    (hrec : 3*H = 8*r-27+4*u) (ks : List (Bool × Bool)) (hn : ks.Nodup) :
    ∃ pool : UnitPools (spokeAssembly p ks) r,
      vertexCover pool.first.colors (p ++ "a") = H ∧
      (∀ k : Bool × Bool, vertexCover pool.first.colors (spokeTip p k.1 k.2) = 4-r-u) ∧
      ∀ k ∈ ks, vertexCover pool.first.colors (spokeStem p k.1 k.2 ++ "_a") = u := by
  have ha : Incident (ears p) (p ++ "a") := by
    apply (incident_rimEars p _ _).mpr
    apply Or.inl
    unfold twoRimEdges
    exact incident_append.mpr (Or.inl (incident_append.mpr
      (Or.inl ((incident_triangle _ _ _ _).mpr (Or.inl rfl)))))
  induction ks with
  | nil =>
    obtain ⟨f,s,rc,tc⟩ := successive_ear_palettes p hp r u H hr hr' hu hu' hH hH' hrec
      layerEarOrder layer_ear_order_complete.1
    refine ⟨⟨f,s,?_⟩,(rc false 4).1,?_,by simp⟩
    · intro v hv
      rcases ear_support p v hv with rfl | ⟨side,i,rfl⟩ | ⟨side,i,rfl⟩
      · simp [f.apex_cover, s.apex_cover]
      · linarith [(rc side i).1,(rc side i).2]
      · have h := tc (side,i) (layer_ear_order_complete.2 side i)
        linarith [h.1,h.2]
    · intro k
      change vertexCover f.colors (tip p k) = _
      rw [tip_labels]
      have h := (tc (k.1,idx k) (layer_ear_order_complete.2 _ _)).1
      rcases k with ⟨side,d⟩
      cases d <;> simpa [idx, earOverlap] using h
  | cons k ks ih =>
    obtain ⟨fresh,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨base,ca,ct,cz⟩ := ih hn
    obtain ⟨patch,pt,pz⟩ := lower_unit p hp k r u hr hu (by linarith)
    obtain ⟨out,ol,orr⟩ := base.joinTerminal patch (tip p k)
      ((incident_spokeAssembly p _ ks).mpr (Or.inl (tip_in_ears p k)))
      ((incident_palette_spoke p _ _ _).mpr (Or.inr (Or.inl rfl)))
      (fun v hl hr => (successive_spoke_intersection p k ks fresh v).mp ⟨hl,hr⟩) ((ct k).trans pt.symm)
    refine ⟨out,(ol _ ((incident_spokeAssembly p _ ks).mpr (Or.inl ha))).trans ca,
      fun l => (ol _ ((incident_spokeAssembly p _ ks).mpr (Or.inl (tip_in_ears p l)))).trans (ct l),?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact (orr _ ((incident_palette_spoke p _ _ _).mpr
        (Or.inr (Or.inr (Or.inl rfl))))).trans pz
    · exact (ol _ ((incident_spokeAssembly p _ ks).mpr
        (Or.inr ⟨l,hl,(incident_palette_spoke p _ _ _).mpr
          (Or.inr (Or.inr (Or.inl rfl)))⟩))).trans (cz l hl)

end FractionalPlanar.Recursion
