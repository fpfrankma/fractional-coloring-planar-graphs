import Mathlib.Data.List.Dedup
import Mathlib.Data.String.Basic
import FractionalPlanar.Recursion.RecursiveIntersections

namespace FractionalPlanar.Recursion

private def endpoints (edges : List (String × String)) : List String :=
  edges.flatMap fun (u, v) => [u, v]

private theorem mem_endpoints (edges : List (String × String)) (v : String) :
    v ∈ endpoints edges ↔ Incident edges v := by
  simp only [endpoints, List.mem_flatMap, Prod.exists, Incident, List.mem_cons,
    List.not_mem_nil, or_false]

private def interior (j : Nat) (p : String) : List String :=
  ((endpoints (recursion j p)).filter fun v =>
    decide (v ≠ "x" ∧ v ≠ p ++ "a")).dedup

/-- Common enumeration for the full recursive graph and its deletion.
Indices zero and one are reserved for the apex and the other terminal. -/
def recursiveNames (j : Nat) (p : String) : List String :=
  "x" :: (p ++ "a") :: interior j p

private theorem mem_interior (j : Nat) (p v : String) :
    v ∈ interior j p ↔ Incident (recursion j p) v ∧ v ≠ "x" ∧ v ≠ p ++ "a" := by
  simp [interior, mem_endpoints]

/-- C4/C5 construction: “a copy B_j(x,z)” in each indirect spoke.
At every depth and prefix, the incident labels have a duplicate-free
enumeration with the two terminals at indices zero and one. The tail
describes exactly the labels that survive removal of index zero. -/
theorem recursive_numbering (j : Nat) (p : String) :
    let names := recursiveNames j p
    names.Nodup ∧ names[0]! = "x" ∧ names[1]! = p ++ "a" ∧
    (∀ v, v ∈ names ↔ Incident (recursion j p) v) ∧
    (∀ v, v ∈ names.tail ↔ Incident (recursion j p) v ∧ v ≠ "x") := by
  have hne : p ++ "a" ≠ "x" := by
    intro h
    have hl := congrArg String.length h
    simp only [String.length_append] at hl
    change p.length + 1 = 1 at hl
    have hp := String.length_eq_zero_iff.mp (by omega : p.length = 0)
    subst p
    exact (by decide : "" ++ "a" ≠ "x") h
  obtain ⟨hx, ha⟩ := recursion_terminals j p
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · simp only [recursiveNames, List.nodup_cons, List.mem_cons, mem_interior]
    exact ⟨fun h => h.elim hne.symm (fun h => h.2.1 rfl),
      fun h => h.2.2 rfl, List.nodup_dedup _⟩
  · intro v
    simp only [recursiveNames, List.mem_cons, mem_interior]
    constructor
    · rintro (rfl | rfl | h)
      exacts [hx, ha, h.1]
    · intro h
      by_cases h1 : v = "x"
      · exact Or.inl h1
      by_cases h2 : v = p ++ "a"
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h, h1, h2⟩)
  · intro v
    simp only [recursiveNames, List.tail_cons, List.mem_cons, mem_interior]
    constructor
    · rintro (rfl | h)
      exacts [⟨ha, hne⟩, ⟨h.1, h.2.1⟩]
    · rintro ⟨h, hv⟩
      by_cases h2 : v = p ++ "a"
      · exact Or.inl h2
      · exact Or.inr ⟨h, hv, h2⟩

/-- C4/C5 construction: “a copy B_j(x,z)” in each indirect spoke.
Every edge endpoint has a valid index in the common enumeration, and
decoding that index returns the original label. -/
theorem recursive_endpoint_index (j : Nat) (p v : String)
    (hv : Incident (recursion j p) v) :
    let names := recursiveNames j p
    names.idxOf v < names.length ∧ names[names.idxOf v]? = some v := by
  have hm := ((recursive_numbering j p).2.2.2.1 v).mpr hv
  exact ⟨List.idxOf_lt_length_iff.mpr hm, List.getElem?_idxOf hm⟩

/-- C4/C5 construction: “All copies have disjoint interiors.”
At any attachment stage the common enumeration identifies exactly the two
shared labels, or just the attachment label when the apex is removed. -/
theorem recursive_numbering_attachment (j : Nat) (p : String) (c : Copy)
    (prior : Copy → Prop) (hc : ¬ prior c) (v : String) :
    let old := Incident (skeleton p) v ∨
      ∃ d, prior d ∧ v ∈ recursiveNames j (p ++ d.prefix)
    (v ∈ recursiveNames j (p ++ c.prefix) ∧ old ↔
      v = "x" ∨ v = (p ++ c.prefix) ++ "a") ∧
    (v ∈ (recursiveNames j (p ++ c.prefix)).tail ∧ old ↔
      v = (p ++ c.prefix) ++ "a") := by
  have full (d : Copy) :=
    (recursive_numbering j (p ++ d.prefix)).2.2.2.1 v
  have deleted := (recursive_numbering j (p ++ c.prefix)).2.2.2.2 v
  have overlap := child_previous_intersection j p v c prior hc
  have hne : (p ++ c.prefix) ++ "a" ≠ "x" := by
    intro h
    have hl := congrArg String.length h
    simp only [String.length_append] at hl
    have hp : c.prefix.length = 4 := by cases c <;> decide
    change p.length + c.prefix.length + 1 = 1 at hl
    omega
  dsimp only
  simp only [full, deleted]
  refine ⟨overlap, ?_⟩
  constructor
  · rintro ⟨⟨h, hx⟩, ho⟩
    exact (overlap.mp ⟨h, ho⟩).resolve_left hx
  · intro hv
    obtain ⟨h, ho⟩ := overlap.mpr (Or.inr hv)
    exact ⟨⟨h, fun hx => hne (hv.symm.trans hx)⟩, ho⟩

end FractionalPlanar.Recursion
