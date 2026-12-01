import Mathlib.Combinatorics.SimpleGraph.Finite
import FractionalPlanar.Recursion.Membership

namespace FractionalPlanar.Recursion

instance : DecidableRel B2.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

private def edgeFromPair (e : {e // e ∈ edges.toFinset}) : B2.edgeSet := by
  have hm := List.mem_toFinset.mp e.property
  have he := released_size.2.2.2 e.val hm
  let u : Fin 218 := ⟨e.val.1, he.1.trans he.2⟩
  let v : Fin 218 := ⟨e.val.2, he.2⟩
  exact ⟨s(u,v), (SimpleGraph.mem_edgeSet B2).mpr ((adj_iff _ _).mpr
    (by simpa [u, v, min_eq_left he.1.le, max_eq_right he.1.le] using hm))⟩

private theorem edgeFromPair_bijective : Function.Bijective edgeFromPair := by
  constructor
  · intro e f hef
    have h := Sym2.eq_iff.mp (congrArg Subtype.val hef)
    have he := (released_size.2.2.2 e.val (List.mem_toFinset.mp e.property)).1
    have hf := (released_size.2.2.2 f.val (List.mem_toFinset.mp f.property)).1
    rcases h with h | h
    · exact Subtype.ext (Prod.ext (congrArg Fin.val h.1) (congrArg Fin.val h.2))
    · have h₁ : e.val.1 = f.val.2 := congrArg Fin.val h.1
      have h₂ : e.val.2 = f.val.1 := congrArg Fin.val h.2
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      have ha := (SimpleGraph.mem_edgeSet B2).mp he
      have hm := (adj_iff u.val v.val).mp ha
      refine ⟨⟨_, List.mem_toFinset.mpr hm⟩, Subtype.ext ?_⟩
      change s((⟨min u.val v.val, _⟩ : Fin 218), (⟨max u.val v.val, _⟩ : Fin 218)) = s(u,v)
      apply Sym2.eq_iff.mpr
      rcases le_total u.val v.val with h | h
      · exact Or.inl ⟨Fin.ext (min_eq_left h), Fin.ext (max_eq_right h)⟩
      · exact Or.inr ⟨Fin.ext (min_eq_right h), Fin.ext (max_eq_left h)⟩

/-- Depth two has 411 edges, counted in Mathlib's simple graph edge finset. -/
theorem released_edge_count : B2.edgeFinset.card = 411 := by
  rw [SimpleGraph.edgeFinset_card,
    ← Fintype.card_congr (Equiv.ofBijective _ edgeFromPair_bijective),
    Fintype.card_coe, List.toFinset_card_of_nodup released_size.2.2.1, released_size.2.1]

end FractionalPlanar.Recursion
