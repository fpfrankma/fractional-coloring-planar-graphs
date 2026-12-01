import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Greedy coloring and the degree-sum criterion for a low-degree vertex. -/

namespace FractionalPlanar

open SimpleGraph

/-- A finite graph is k-colourable if every nonempty induced subgraph
has a vertex with fewer than k neighbours. -/
theorem colorable_of_induced_low_degree {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : ℕ) (low : ∀ s : Finset V, s.Nonempty →
      ∃ v : s, ((G.induce (s : Set V)).neighborSet v).ncard < k) :
    G.Colorable k := by
  classical
  let _ := Fintype.ofFinite V
  have color (s : Finset V) : (G.induce (s : Set V)).Colorable k := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨v, hv⟩ := low s hs
        let t := s.erase v.val
        obtain ⟨c⟩ := ih t (Finset.erase_ssubset v.property)
        let H := G.induce (s : Set V)
        let deleted (w : s) (hne : w ≠ v) : t :=
          ⟨w.val, Finset.mem_erase.mpr ⟨fun e => hne (Subtype.ext e), w.property⟩⟩
        let neighborColor (w : H.neighborSet v) : Fin k :=
          c (deleted w.val (H.ne_of_adj w.property).symm)
        let used := Finset.univ.image neighborColor
        have hcard : used.card < k := by
          refine lt_of_le_of_lt Finset.card_image_le ?_
          rw [Finset.card_univ, Set.fintypeCard_eq_ncard]
          exact hv
        have hex : ∃ a : Fin k, a ∉ used := by
          by_contra! hall
          have hu : used = Finset.univ := Finset.eq_univ_of_forall hall
          simp [hu] at hcard
        obtain ⟨a, ha⟩ := hex
        refine ⟨Coloring.mk (fun w => if h : w = v then a else c (deleted w h)) ?_⟩
        intro x y hxy
        change H.Adj x y at hxy
        have avoids (w : s) (hw : H.Adj v w) :
            a ≠ c (deleted w (H.ne_of_adj hw).symm) := by
          intro he
          apply ha
          exact Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, he.symm⟩
        by_cases hx : x = v
        · subst x
          simpa [Ne.symm (H.ne_of_adj hxy)] using avoids y hxy
        · by_cases hy : y = v
          · subst y
            simpa [hx] using (avoids x hxy.symm).symm
          · simpa only [dite_eq_right hx, dite_eq_right hy] using
              c.valid (v := deleted x hx) (w := deleted y hy) hxy
      · have : IsEmpty s := ⟨fun v => hs ⟨v.val, v.property⟩⟩
        exact Colorable.of_isEmpty k
  let f : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
    ⟨fun v => ⟨v, Finset.mem_univ _⟩, fun h => h⟩
  exact (color Finset.univ).of_hom f

/-- An average degree below k guarantees a vertex of degree below k. -/
theorem exists_low_degree_of_edge_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (h : 2 * G.edgeSet.ncard < k * Fintype.card V) :
    ∃ v : V, (G.neighborSet v).ncard < k := by
  classical
  by_contra! high
  have hsum : (∑ v : V, k) ≤ ∑ v : V, G.degree v := by
    exact Finset.sum_le_sum fun v _ => by simpa [G.ncard_neighborSet] using high v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hedge : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, G.coe_edgeFinset]
  rw [hedge] at h
  exact (not_le_of_gt h) (by simpa [Nat.mul_comm] using hsum)

end FractionalPlanar
