import FractionalPlanar.CyclicOrder
import FractionalPlanar.Recursion.DeletionIntersections

namespace FractionalPlanar.Recursion

open CyclicOrder

private def Survives (E : List (String × String)) (v : String) : Prop :=
  Incident E v ∧ v ≠ "x"

private def retained (E : List (String × String)) (u v : String) : Prop :=
  (u, v) ∈ E ∧ u ≠ "x" ∧ v ≠ "x"

private theorem retained_ends {E : List (String × String)} {u v : String}
    (h : retained E u v) : Survives E u ∧ Survives E v :=
  ⟨⟨⟨u, v, h.1, Or.inl rfl⟩, h.2.1⟩, ⟨⟨u, v, h.1, Or.inr rfl⟩, h.2.2⟩⟩

private def HasOrder (P : String → Prop) (E : String → String → Prop) : Prop :=
  ∃ n : Int, ∃ rank : String → Int,
    (∀ v w, P v → P w → rank v = rank w → v = w) ∧
    (∀ v, P v → 0 ≤ rank v ∧ rank v < n) ∧ Nonalternating E rank

/-- A bounded cyclic ranking of every non-apex label, with no alternating
disjoint edges of the deletion. This is an order certificate for the drawing. -/
def HasDeletionOrder (E : List (String × String)) : Prop :=
  HasOrder (Survives E) (retained E)

private def stageVertices (j : Nat) (p : String) (cs : List Copy) (v : String) : Prop :=
  Survives (skeleton p) v ∨ ∃ c ∈ cs, Survives (recursion j (p ++ c.prefix)) v

private def stageEdges (j : Nat) (p : String) (cs : List Copy) (u v : String) : Prop :=
  retained (skeleton p) u v ∨ ∃ c ∈ cs, retained (recursion j (p ++ c.prefix)) u v

private theorem stage_ends {j : Nat} {p : String} {cs : List Copy} {u v : String}
    (h : stageEdges j p cs u v) : stageVertices j p cs u ∧ stageVertices j p cs v := by
  rcases h with h | ⟨c, hc, h⟩
  · exact ⟨Or.inl (retained_ends h).1, Or.inl (retained_ends h).2⟩
  · exact ⟨Or.inr ⟨c, hc, (retained_ends h).1⟩, Or.inr ⟨c, hc, (retained_ends h).2⟩⟩

private theorem attach (j : Nat) (p : String) (cs : List Copy) (c : Copy) (fresh : c ∉ cs)
    (parent : HasOrder (stageVertices j p cs) (stageEdges j p cs))
    (child : HasDeletionOrder (recursion j (p ++ c.prefix))) :
    HasOrder (stageVertices j p (c :: cs)) (stageEdges j p (c :: cs)) := by
  let s := (p ++ c.prefix) ++ "a"
  have sx : s ≠ "x" := by
    intro h
    have len := congrArg (fun u : String => u.toList.length) h
    have hc : c.prefix.toList.length = 4 := by cases c <;> decide
    simp only [s, String.toList_append, List.length_append, hc] at len
    change p.toList.length + 4 + 1 = 1 at len
    omega
  have intersection (v : String) (hv : v ≠ "x") :
      (Survives (recursion j (p ++ c.prefix)) v ∧ stageVertices j p cs v) ↔ v = s := by
    simpa [Survives, stageVertices, hv, s] using
      surviving_child_previous_intersection j p v c (· ∈ cs) fresh hv
  obtain ⟨hsQ, hsP⟩ := (intersection s sx).mpr rfl
  obtain ⟨m, r, ri, rb, re⟩ := parent
  obtain ⟨n, q, qi, qb, qe⟩ := child
  obtain ⟨rank, inj, bound, edges⟩ := one_vertex_insertion s r q m n hsP hsQ
    (fun v hv hu => (intersection v hu.2).mp ⟨hu, hv⟩) ri qi rb qb
    (fun _ _ => stage_ends) (fun _ _ => retained_ends) re qe
  have insert_iff {A : Prop} {B : Copy → Prop} :
      (A ∨ ∃ d ∈ c :: cs, B d) ↔ (A ∨ ∃ d ∈ cs, B d) ∨ B c := by
    constructor
    · rintro (h | ⟨d, hd, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨d, hd, h⟩)
    · rintro ((h | ⟨d, hd, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, h⟩
      · exact Or.inr ⟨c, List.mem_cons_self, h⟩
  exact ⟨m + n, rank,
    by simpa only [stageVertices, insert_iff] using inj,
    by simpa only [stageVertices, insert_iff] using bound,
    by simpa only [Nonalternating, stageEdges, insert_iff] using edges⟩

/-- “After deleting x, each D_j-x is a triangle joined at z to B_j-x.”
For the exact labelled recipe, orders on the child-free layer and all four
deleted copies give an order on the entire next deletion, including every
non-apex label incident in the original graph. -/
theorem deletion_order_step (j : Nat) (p : String)
    (core : HasDeletionOrder (skeleton p))
    (children : ∀ c : Copy, HasDeletionOrder (recursion j (p ++ c.prefix))) :
    HasDeletionOrder (recursion (j + 1) p) := by
  have aux : ∀ cs : List Copy, cs.Nodup →
      HasOrder (stageVertices j p cs) (stageEdges j p cs) := by
    intro cs
    induction cs with
    | nil => simpa [HasDeletionOrder, HasOrder, Nonalternating, stageVertices, stageEdges] using core
    | cons c cs ih =>
      intro h
      exact attach j p cs c (List.nodup_cons.mp h).1 (ih (List.nodup_cons.mp h).2) (children c)
  let cs : List Copy := [.b2, .b4, .c2, .c4]
  have all (c : Copy) : c ∈ cs := by cases c <;> decide
  have vertices (v : String) :
      Survives (recursion (j + 1) p) v ↔ stageVertices j p cs v := by
    simp only [Survives, recursion, incident_layer, stageVertices]
    constructor
    · rintro ⟨h | ⟨c, h⟩, hx⟩
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨c, all c, h, hx⟩
    · rintro (⟨h, hx⟩ | ⟨c, _, h, hx⟩)
      · exact ⟨Or.inl h, hx⟩
      · exact ⟨Or.inr ⟨c, h⟩, hx⟩
  have edges (u v : String) : retained (recursion (j + 1) p) u v ↔ stageEdges j p cs u v := by
    simp only [retained, recursion, mem_layer, stageEdges]
    constructor
    · rintro ⟨h | ⟨c, h⟩, hu, hv⟩
      · exact Or.inl ⟨h, hu, hv⟩
      · exact Or.inr ⟨c, all c, h, hu, hv⟩
    · rintro (⟨h, hu, hv⟩ | ⟨c, _, h, hu, hv⟩)
      · exact ⟨Or.inl h, hu, hv⟩
      · exact ⟨Or.inr ⟨c, h⟩, hu, hv⟩
  simpa only [HasDeletionOrder, HasOrder, Nonalternating, vertices, edges] using aux cs (by decide)

/-- Transfer a finite rank certificate along an injective labelling of the
numbered vertices. The dart permutation identifies edges in both orientations. -/
theorem deletion_order_of_numbered_darts
    {k : Nat} [NeZero k] (label : Fin k → String) (injective : Function.Injective label)
    (E : List (String × String)) (D : List (Fin k × Fin k)) (order : List (Fin k))
    (transport : (E.flatMap fun (u, v) => [(u, v), (v, u)]).Perm
      (D.map fun (u, v) => (label u, label v)))
    (cover : D.all (fun (u, v) =>
      decide ((u ≠ 0 → u ∈ order) ∧ (v ≠ 0 → v ∈ order))) = true)
    (apex : label 0 = "x")
    (noCross : D.all (fun (a, c) => D.all fun (b, d) =>
      decide (¬ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
        order.idxOf a < order.idxOf b ∧ order.idxOf b < order.idxOf c ∧
        order.idxOf c < order.idxOf d))) = true)
    : HasDeletionOrder E := by
  classical
  let rank : String → Int := fun v => order.idxOf (Function.invFun label v)
  have read (i : Fin k) : rank (label i) = (order.idxOf i : Int) := by
    change (order.idxOf (Function.invFun label (label i)) : Int) = _
    rw [Function.leftInverse_invFun injective i]
  have dart {u v : String} (h : (u, v) ∈ E ∨ (v, u) ∈ E) :
      ∃ i j, (i, j) ∈ D ∧ label i = u ∧ label j = v := by
    have hm : (u, v) ∈ E.flatMap (fun (a, b) => [(a, b), (b, a)]) := by
      apply List.mem_flatMap.mpr
      rcases h with h | h
      · exact ⟨_, h, by simp⟩
      · exact ⟨_, h, by simp⟩
    obtain ⟨⟨i, j⟩, hij, eq⟩ := List.mem_map.mp (transport.mem_iff.mp hm)
    exact ⟨i, j, hij, congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  have supported {v : String} (hv : Survives E v) : ∃ i ∈ order, label i = v := by
    obtain ⟨⟨u, w, hw, rfl | rfl⟩, hx⟩ := hv
    · obtain ⟨i, j, h, rfl, _⟩ := dart (Or.inl hw)
      have hi : i ≠ 0 := fun eq => hx ((congrArg label eq).trans apex)
      exact ⟨i, (of_decide_eq_true (List.all_eq_true.mp cover _ h)).1 hi, rfl⟩
    · obtain ⟨i, j, h, _, rfl⟩ := dart (Or.inl hw)
      have hj : j ≠ 0 := fun eq => hx ((congrArg label eq).trans apex)
      exact ⟨j, (of_decide_eq_true (List.all_eq_true.mp cover _ h)).2 hj, rfl⟩
  have liftEdge {u v : String} (h : retained E u v ∨ retained E v u) :
      ∃ i j, label i = u ∧ label j = v ∧ (i, j) ∈ D ∧ i ≠ 0 ∧ j ≠ 0 := by
    have ne : u ≠ "x" ∧ v ≠ "x" := h.elim (·.2) (fun h => h.2.symm)
    obtain ⟨i, j, hm, rfl, rfl⟩ := dart (h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    exact ⟨i, j, rfl, rfl, hm, fun hi => ne.1 (hi ▸ apex), fun hj => ne.2 (hj ▸ apex)⟩
  refine ⟨order.length, rank, ?_, ?_, ?_⟩
  · intro v w hv hw eq
    obtain ⟨i, hi, rfl⟩ := supported hv
    obtain ⟨j, _, rfl⟩ := supported hw
    rw [read, read] at eq
    exact congrArg label ((List.idxOf_inj hi).mp (Int.ofNat_inj.mp eq))
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := supported hv
    rw [read]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (List.idxOf_lt_length_of_mem hi)⟩
  · intro a b c d hab hbc hcd hac hbd
    obtain ⟨i, k, rfl, rfl, hik, hi, hk⟩ := liftEdge hac
    obtain ⟨j, l, rfl, rfl, hjl, hj, hl⟩ := liftEdge hbd
    simp only [read] at hab hbc hcd
    have check := List.all_eq_true.mp (List.all_eq_true.mp noCross _ hik) _ hjl
    exact (of_decide_eq_true check) ⟨hi, hj, hk, hl,
      Int.ofNat_lt.mp hab, Int.ofNat_lt.mp hbc, Int.ofNat_lt.mp hcd⟩

end FractionalPlanar.Recursion
