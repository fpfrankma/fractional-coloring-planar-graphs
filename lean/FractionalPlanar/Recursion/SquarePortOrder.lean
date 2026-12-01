import FractionalPlanar.Recursion.TrimDisjoint
import Mathlib.Order.Circular
import FractionalPlanar.Recursion.SquareKey

namespace FractionalPlanar.Recursion

open Set

/-- At a fixed vertex of a loopless drawing, an incident edge determines a
unique outgoing dart: traverse the edge away from that vertex. -/
abbrev OutDart {V E : Type*} (ends : E → V × V) (v : V) :=
  {e : E // (ends e).1 = v ∨ (ends e).2 = v}

/-- The geometric ports are the source and target cuts on edges with that
endpoint. The two alternatives refer to the supplied orientation of the arc. -/
def cutPorts {V E : Type*} {ends : E → V × V} (D : PlanarArcDrawing ends)
    (a b : E → unitInterval) (v : V) : Set (ℝ × ℝ) :=
  {p | ∃ e, ((ends e).1 = v ∧ D.edge e (a e) = p) ∨
    ((ends e).2 = v ∧ D.edge e (b e) = p)}

/-- "Prove the correspondence between ports and outgoing darts": the cuts
give a bijection onto the geometric ports on the vertex square. No dart or
pair of distinct darts is required, so this includes degrees zero and one.
The local strict circular order is the cyclic comparison of perimeter keys. -/
theorem PlanarArcDrawing.local_port_order
    {V E : Type*} [DecidableEq V] {ends : E → V × V} (D : PlanarArcDrawing ends)
    (loopless : ∀ e, (ends e).1 ≠ (ends e).2)
    (a b : E → unitInterval) (r : V → ℝ)
    (cuts : ∀ e, 0 < a e ∧ a e < b e ∧ b e < 1)
    (src : ∀ e, dist (D.edge e (a e)) (D.vertex (ends e).1) = r (ends e).1)
    (tgt : ∀ e, dist (D.edge e (b e)) (D.vertex (ends e).2) = r (ends e).2)
    (v : V) :
    ∃ f : OutDart ends v ≃ ↥(cutPorts D a b v),
      (∀ d, (f d).val = if (ends d.val).1 = v then D.edge d.val (a d.val)
        else D.edge d.val (b d.val)) ∧
      (∀ d, dist (f d).val (D.vertex v) = r v) ∧
      ∃ O : CircularOrder (OutDart ends v), ∀ x y z,
        let k := fun d => squareKey (D.vertex v) (r v) (f d).val
        O.sbtw x y z ↔
          k x < k y ∧ k y < k z ∨ k y < k z ∧ k z < k x ∨ k z < k x ∧ k x < k y := by
  classical
  let t (d : OutDart ends v) := if (ends d.val).1 = v then a d.val else b d.val
  let p (d : OutDart ends v) := D.edge d.val (t d)
  have ht (d : OutDart ends v) : t d ∈ Icc (a d.val) (b d.val) := by
    dsimp [t]
    split
    · exact ⟨le_rfl, (cuts _).2.1.le⟩
    · exact ⟨(cuts _).2.1.le, le_rfl⟩
  have inj : Function.Injective p := by
    intro d g h
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (D.trimmed_images_disjoint ne (cuts _).1 (cuts _).2.2
      (c := a g.val) (k := b g.val)) ⟨t d, ht d, rfl⟩ ⟨t g, ht g, h.symm⟩
  have spec (d : OutDart ends v) : p d ∈ cutPorts D a b v ∧
      dist (p d) (D.vertex v) = r v := by
    by_cases hs : (ends d.val).1 = v
    · exact ⟨⟨d.val, Or.inl ⟨hs, by simp [p,t,hs]⟩⟩,
        by simpa [p,t,hs] using src d.val⟩
    · have he := d.property.resolve_left hs
      exact ⟨⟨d.val, Or.inr ⟨he, by simp [p,t,hs]⟩⟩,
        by simpa [p,t,hs,he] using tgt d.val⟩
  let F (d : OutDart ends v) : ↥(cutPorts D a b v) := ⟨p d, (spec d).1⟩
  have surj : Function.Surjective F := by
    rintro ⟨q,e,⟨hs,h⟩ | ⟨he,h⟩⟩
    · exact ⟨⟨e, Or.inl hs⟩, Subtype.ext (by simpa [F,p,t,hs] using h)⟩
    · have hs : (ends e).1 ≠ v := fun eq => loopless e (eq.trans he.symm)
      exact ⟨⟨e, Or.inr he⟩, Subtype.ext (by simpa [F,p,t,hs] using h)⟩
  let f := Equiv.ofBijective F ⟨fun _ _ h => inj (congrArg Subtype.val h), surj⟩
  let k := fun d => squareKey (D.vertex v) (r v) (p d)
  letI := LinearOrder.lift' k ((squareKey_injective _ _).comp inj)
  refine ⟨f, ?_, fun d => (spec d).2, LinearOrder.toCircularOrder _, fun _ _ _ => Iff.rfl⟩
  intro d
  change D.edge d.val (t d) = _
  by_cases hs : (ends d.val).1 = v <;> simp [t,hs]

end FractionalPlanar.Recursion
