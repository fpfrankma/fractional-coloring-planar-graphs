import FractionalPlanar.Recursion.SpokeJoins

/-! Attach the recursive copies to the completed labelled skeleton. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

private def spokeOrder : List (Bool × Bool) :=
  [(true,true), (true,false), (false,true), (false,false)]

private def spokeKey : Copy → Bool × Bool
  | .b2 => (false,false)
  | .b4 => (false,true)
  | .c2 => (true,false)
  | .c4 => (true,true)

private theorem spoke_prefix (p : String) (c : Copy) :
    spokeStem p (spokeKey c).1 (spokeKey c).2 ++ "_a" = (p ++ c.prefix) ++ "a" := by
  cases c <;> simp [spokeStem, spokeKey, Copy.prefix, rimSide, indirectDigit, String.append_assoc]

private theorem skeleton_membership (p : String) (e : String × String) :
    e ∈ spokeAssembly p spokeOrder ↔ e ∈ skeleton p := by
  have patches : spokeAssembly p spokeOrder =
      rimEarEdges p layerEarOrder ++ layerSpokeEdges p := by
    simp only [spokeOrder, spokeAssembly, layerSpokeEdges, List.append_assoc]
  have split : e ∈ (rimEarEdges p layerEarOrder ++ layerSpokeEdges p) ↔
      e ∈ rimEarEdges p layerEarOrder ∨ e ∈ layerSpokeEdges p := List.mem_append
  have h := assembled_layer_membership p (fun _ => []) e
  simp only [List.not_mem_nil, exists_false, or_false] at h
  calc
    e ∈ spokeAssembly p spokeOrder ↔ e ∈ rimEarEdges p layerEarOrder ++ layerSpokeEdges p := by rw [patches]
    _ ↔ _ := split.trans h.symm

private theorem incident_congr {E F : List (String × String)}
    (h : ∀ e, e ∈ E ↔ e ∈ F) (v : String) : Incident E v ↔ Incident F v := by
  simp only [Incident, h]

private theorem transport {E F : List (String × String)} {r : ℝ}
    (p : UnitPools E r) (h : ∀ e, e ∈ E ↔ e ∈ F) :
    ∃ q : UnitPools F r, q.first.colors = p.first.colors := by
  obtain ⟨f,hf⟩ := p.first.of_edge_membership h
  obtain ⟨s,hs⟩ := p.second.of_edge_membership h
  exact ⟨⟨f,s,fun v hv => by rw [hf,hs]; exact p.unit v ((incident_congr h v).mpr hv)⟩,hf⟩

/-- Start with the skeleton and attach the children in reverse list order. -/
def childAssembly (j : Nat) (p : String) : List Copy → List (String × String)
  | [] => skeleton p
  | c :: cs => childAssembly j p cs ++ recursion j (p ++ c.prefix)

private theorem child_mem (j : Nat) (p : String) (cs : List Copy) (e : String × String) :
    e ∈ childAssembly j p cs ↔ e ∈ skeleton p ∨
      ∃ c ∈ cs, e ∈ recursion j (p ++ c.prefix) := by
  induction cs with
  | nil => simp [childAssembly]
  | cons c cs ih =>
    simp only [childAssembly, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro ((h | ⟨d,hd,h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨d,Or.inr hd,h⟩
      · exact Or.inr ⟨c,Or.inl rfl,h⟩
    · rintro (h | ⟨d,rfl | hd,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨d,hd,h⟩)

private theorem child_incident (j : Nat) (p : String) (cs : List Copy) (v : String) :
    Incident (childAssembly j p cs) v ↔ Incident (skeleton p) v ∨
      ∃ c, c ∈ cs ∧ Incident (recursion j (p ++ c.prefix)) v := by
  constructor
  · rintro ⟨u,w,he,hv⟩
    rcases (child_mem j p cs _).mp he with h | ⟨c,hc,h⟩
    · exact Or.inl ⟨u,w,h,hv⟩
    · exact Or.inr ⟨c,hc,u,w,h,hv⟩
  · rintro (⟨u,w,h,hv⟩ | ⟨c,hc,u,w,h,hv⟩)
    · exact ⟨u,w,(child_mem j p cs _).mpr (Or.inl h),hv⟩
    · exact ⟨u,w,(child_mem j p cs _).mpr (Or.inr ⟨c,hc,h⟩),hv⟩

-- “All copies have disjoint interiors.”
-- This is the exact support intersection for the edge lists passed to the join.
theorem successive_child_intersection (j : Nat) (p v : String) (c : Copy)
    (cs : List Copy) (fresh : c ∉ cs) :
    (Incident (childAssembly j p cs) v ∧ Incident (recursion j (p ++ c.prefix)) v) ↔
      v = "x" ∨ v = (p ++ c.prefix) ++ "a" := by
  rw [and_comm, child_incident]
  exact child_previous_intersection j p v c (· ∈ cs) fresh

private theorem graft_children (j : Nat) (p : String) (r u : ℝ)
    (base : UnitPools (skeleton p) r)
    (cover : ∀ c : Copy, vertexCover base.first.colors ((p ++ c.prefix) ++ "a") = u)
    (child : ∀ c : Copy, ∃ q : UnitPools (recursion j (p ++ c.prefix)) r,
      vertexCover q.first.colors ((p ++ c.prefix) ++ "a") = u)
    (cs : List Copy) (hn : cs.Nodup) :
    ∃ out : UnitPools (childAssembly j p cs) r,
      ∀ v, Incident (skeleton p) v → vertexCover out.first.colors v = vertexCover base.first.colors v := by
  induction cs with
  | nil => exact ⟨base,fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨hf,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨left,hl⟩ := ih hn
    obtain ⟨right,hr⟩ := child c
    let a := (p ++ c.prefix) ++ "a"
    obtain ⟨haR,haS⟩ := (child_skeleton_intersection j p a c).mpr (Or.inr rfl)
    obtain ⟨out,ol,_⟩ := left.joinTerminal right a
      ((child_incident j p cs a).mpr (Or.inl haS)) haR
      (fun v l h => (successive_child_intersection j p v c cs hf).mp ⟨l,h⟩)
      ((hl a haS).trans ((cover c).trans hr.symm))
    exact ⟨out,fun v hv => (ol v ((child_incident j p cs v).mpr (Or.inl hv))).trans (hl v hv)⟩

-- “Identify the palettes at x,z by a permutation in each pool.”
-- Attach the four actual children to the labelled layer and retain its terminal cover.
theorem recursive_layer_palettes (j : Nat) (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (r u H : ℝ) (hr : 3 ≤ r) (hr' : r ≤ 33 / 10)
    (hu : 0 ≤ u) (hu' : u ≤ 2*r-6) (hH : 0 ≤ H) (hH' : H ≤ 2*r-6)
    (hrec : 3*H = 8*r-27+4*u)
    (child : ∀ c : Copy, ∃ q : UnitPools (recursion j (p ++ c.prefix)) r,
      vertexCover q.first.colors ((p ++ c.prefix) ++ "a") = u) :
    ∃ q : UnitPools (recursion (j+1) p) r, vertexCover q.first.colors (p ++ "a") = H := by
  obtain ⟨spokes,ha,_,hc⟩ := successive_spoke_palettes p hp r u H hr hr' hu hu' hH hH' hrec
    spokeOrder (by decide)
  obtain ⟨base,hb⟩ := transport spokes (skeleton_membership p)
  have cover (c : Copy) : vertexCover base.first.colors ((p ++ c.prefix) ++ "a") = u := by
    rw [hb, ← spoke_prefix p c]
    exact hc (spokeKey c) (by cases c <;> decide)
  let order : List Copy := [.c4,.c2,.b4,.b2]
  obtain ⟨all,hall⟩ := graft_children j p r u base cover child order (by decide)
  have same (e : String × String) : e ∈ childAssembly j p order ↔ e ∈ recursion (j+1) p := by
    rw [child_mem, recursion, mem_layer]
    have complete (c : Copy) : c ∈ order := by cases c <;> decide
    simp only [complete, true_and]
  obtain ⟨out,ho⟩ := transport all same
  refine ⟨out,?_⟩
  rw [ho,hall,hb]
  · exact ha
  · apply (incident_congr (skeleton_membership p) _).mp
    change Incident ((((rimEarEdges p layerEarOrder ++ lowerSpokeEdges p false false) ++
      lowerSpokeEdges p false true) ++ lowerSpokeEdges p true false) ++
      lowerSpokeEdges p true true) (p ++ "a")
    apply incident_append.mpr; apply Or.inl
    apply incident_append.mpr; apply Or.inl
    apply incident_append.mpr; apply Or.inl
    apply incident_append.mpr; apply Or.inl
    apply (incident_rimEars p _ _).mpr
    exact Or.inl (incident_append.mpr (Or.inl (incident_append.mpr
      (Or.inl ((incident_triangle _ _ _ _).mpr (Or.inl rfl))))))

end FractionalPlanar.Recursion
