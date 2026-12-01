import FractionalPlanar.Recursion.SquarePortOrder
import Mathlib.Combinatorics.SimpleGraph.Dart

namespace FractionalPlanar.Recursion

/-- "Prove the correspondence between ports and outgoing darts": when the
drawing is indexed by the simple graph's edges, forgetting a dart's direction
is a bijection from Mathlib darts based at v to the incidences used for cuts. -/
theorem outgoingDart_equiv_incidence {V : Type*} (G : SimpleGraph V)
    (ends : G.edgeSet → V × V) (normalized : ∀ e, s((ends e).1, (ends e).2) = e.val)
    (v : V) : ∃ f : {d : G.Dart // d.fst = v} ≃ OutDart ends v,
      ∀ d, (f d).val.val = d.val.edge := by
  let F (d : {d : G.Dart // d.fst = v}) : OutDart ends v := by
    let e : G.edgeSet := ⟨d.val.edge, d.val.edge_mem⟩
    refine ⟨e, ?_⟩
    rcases SimpleGraph.dart_edge_eq_mk'_iff'.mp (show d.val.edge = _ from
      (normalized e).symm) with h | h
    · exact Or.inl (h.1.symm.trans d.property)
    · exact Or.inr (h.1.symm.trans d.property)
  have inj : Function.Injective F := by
    intro d g h
    have eq : d.val.edge = g.val.edge := congrArg (fun i : OutDart ends v => i.val.val) h
    rcases (SimpleGraph.dart_edge_eq_iff _ _).mp eq with h₁ | h₂
    · exact Subtype.ext h₁
    · have hh : d.val.fst = g.val.snd := congrArg (fun z : G.Dart => z.fst) h₂
      exact (g.val.fst_ne_snd (g.property.trans (d.property.symm.trans hh))).elim
  have surj : Function.Surjective F := by
    intro i
    let e := i.val
    have adj : G.Adj (ends e).1 (ends e).2 := by
      apply G.mem_edgeSet.mp
      rw [normalized e]
      exact e.property
    let d : G.Dart := ⟨ends e, adj⟩
    rcases i.property with hs | ht
    · exact ⟨⟨d, hs⟩, Subtype.ext (Subtype.ext (normalized e))⟩
    · exact ⟨⟨d.symm, ht⟩, Subtype.ext (Subtype.ext (d.edge_symm.trans (normalized e)))⟩
  exact ⟨Equiv.ofBijective F ⟨inj,surj⟩, fun _ => rfl⟩

end FractionalPlanar.Recursion
