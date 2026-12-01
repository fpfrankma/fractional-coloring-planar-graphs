import FractionalPlanar.Recursion.PolygonalEuler
import FractionalPlanar.Recursion.SparsityFromFaces

/-! # The face bound for polygonal drawings, planar arc sparsity and the supremum

`FractionalPlanar/Recursion/SparsityFromFaces` reduced `PlanarArcSparsity` and the supremum sentence
of C4 and C5 to the hypothesis `PolygonalFaceBound`. This module proves that
hypothesis.

* `IsPolygonalDrawing.isChainSystem`: in a polygonal drawing the full vertex
  list of an edge (centre, chain, centre) is a chain system in the sense of
  `FractionalPlanar/Recursion/PolygonalEuler`; the clean point of an edge is the midpoint of its
  first radial arm.
* `IsPolygonalDrawing.exists_face_points`: the complement of the trace has at
  least `|E| - |V| + 1 + c` components, `c` the number of connected components
  of the graph of drawn end pairs. Disconnected graphs, isolated vertices and
  graphs without edges are included; no rotation or marking is used.
* `polygonal_face_count`: the same for a simple graph `G` drawn on its edge
  set, with `c` the number of connected components of `G`.
* `polygonalFaceBound`, `planarArcSparsity`, `planar_arc_edge_bound`,
  `planar_arc_colorable_six`, `full_class_real_supremum`,
  `manuscript_real_supremum`: the former conditional statements, now without
  hypothesis.

Planarity is the arc predicate `HasPlanarArcDrawing` throughout; its relation
to other definitions of planarity is not proved in this project. -/

namespace FractionalPlanar.Recursion
open Set Metric

variable {V E : Type} {ends : E → V × V} {D : PlanarArcDrawing ends} {r : V → ℝ}
  {pa pb : E → ℝ × ℝ} {L : E → List (ℝ × ℝ)}

/-- The full vertex list of an edge of a polygonal drawing: the centre of its
first end, the chain between the two ports, the centre of its second end. -/
def fullChain (D : PlanarArcDrawing ends) (L : E → List (ℝ × ℝ)) (e : E) : List (ℝ × ℝ) :=
  D.vertex (ends e).1 :: (L e ++ [D.vertex (ends e).2])

/-- The chain of an edge starts with its first port. -/
theorem IsPolygonalDrawing.chain_eq_cons (h : IsPolygonalDrawing D r pa pb L) (e : E) :
    ∃ rest, L e = pa e :: rest := by
  have hh := h.head e
  cases hL : L e with
  | nil => simp [hL] at hh
  | cons x rest =>
    rw [hL, List.head?_cons, Option.some.injEq] at hh
    exact ⟨rest, by rw [hh]⟩

theorem IsPolygonalDrawing.chainSet_tail (h : IsPolygonalDrawing D r pa pb L) (e : E) :
    chainSet (L e ++ [D.vertex (ends e).2]) =
      chainSet (L e) ∪ segment ℝ (D.vertex (ends e).2) (pb e) := by
  obtain ⟨rest, hL⟩ := h.chain_eq_cons e
  have hne : L e ≠ [] := by simp [hL]
  have hl := h.last e
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
  rw [chainSet_append_singleton _ hne, hl, segment_symm]

/-- The image of an edge is the chain of its full vertex list. -/
theorem IsPolygonalDrawing.range_eq_chainSet (h : IsPolygonalDrawing D r pa pb L) (e : E) :
    range (D.edge e) = chainSet (fullChain D L e) := by
  obtain ⟨rest, hL⟩ := h.chain_eq_cons e
  have tail := h.chainSet_tail e
  rw [h.range_eq, fullChain, union_assoc, ← tail, hL, List.cons_append, chainSet_cons_cons]

/-- The trace of a polygonal drawing is the trace of its full vertex lists. -/
theorem IsPolygonalDrawing.arcTrace_eq [Fintype E] (h : IsPolygonalDrawing D r pa pb L) :
    arcTrace D = chainTrace D.vertex (fullChain D L) Finset.univ := by
  simp only [arcTrace, chainTrace, Finset.mem_univ, iUnion_true, h.range_eq_chainSet]

/-- A polygonal drawing is a chain system: the midpoint of the first radial arm
of each edge lies on nothing else. -/
theorem IsPolygonalDrawing.isChainSystem (h : IsPolygonalDrawing D r pa pb L) :
    IsChainSystem D.vertex ends (fullChain D L) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨rest, hL⟩ := h.chain_eq_cons i
  have ru := h.positive (ends i).1
  have ne : (ends i).1 ≠ (ends i).2 := by
    intro he
    have eq := (D.at_zero i).trans ((congrArg D.vertex he).trans (D.at_one i).symm)
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val ((D.edge_embedding i).injective eq))
  obtain ⟨m, hm⟩ : ∃ m, m = midpoint ℝ (D.vertex (ends i).1) (pa i) := ⟨_, rfl⟩
  have dm : dist m (D.vertex (ends i).1) = r (ends i).1 / 2 := by
    rw [hm, dist_midpoint_left, dist_comm, h.source i]
    norm_num
    ring
  have mball : m ∈ closedBall (D.vertex (ends i).1) (r (ends i).1) := by
    rw [mem_closedBall, dm]
    linarith
  have mseg : m ∈ segment ℝ (D.vertex (ends i).1) (pa i) := hm ▸ midpoint_mem_segment _ _
  have mrange : m ∈ range (D.edge i) := by
    rw [h.range_eq]
    exact Or.inl (Or.inl mseg)
  have notBall : ∀ w, w ≠ (ends i).1 → m ∉ closedBall (D.vertex w) (r w) := fun w hw hmw =>
    disjoint_left.mp (h.separated _ _ hw) hmw mball
  have mvertex : ∀ w, m ≠ D.vertex w := by
    intro w hw
    by_cases hwu : w = (ends i).1
    · rw [hw, hwu, dist_self] at dm
      linarith
    · exact notBall w hwu (hw ▸ mem_closedBall_self (h.positive w).le)
  have mpa : m ≠ pa i := by
    intro e
    rw [e, h.source i] at dm
    linarith
  have pbBall : pb i ∈ closedBall (D.vertex (ends i).2) (r (ends i).2) :=
    mem_closedBall.mpr (h.target i).le
  have mpb : m ≠ pb i := fun e => notBall _ ne.symm (e ▸ pbBall)
  have mchain : m ∉ chainSet (L i) := by
    intro hmc
    have := h.exterior i ⟨hmc, by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨mpa, mpb⟩⟩
    exact this (mem_iUnion.mpr ⟨_, mball⟩)
  have marm : m ∉ segment ℝ (D.vertex (ends i).2) (pb i) := fun hs =>
    notBall _ ne.symm ((convex_closedBall _ _).segment_subset
      (mem_closedBall_self (h.positive _).le) pbBall hs)
  refine ⟨pa i, rest ++ [D.vertex (ends i).2], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullChain, hL, List.cons_append]
  · intro e
    have hs := h.source i
    rw [← e, dist_self] at hs
    linarith
  · rw [fullChain, List.getLast?_cons, List.getLast?_concat, Option.getD_some]
  · rw [← hm, ← List.cons_append, ← hL, h.chainSet_tail i]
    exact fun hmem => hmem.elim mchain marm
  · rw [← hm]
    rintro ⟨w, hw⟩
    exact mvertex w hw.symm
  · intro j hj
    rw [← hm, ← h.range_eq_chainSet j]
    intro hmj
    have hmem : m ∈ range (D.edge i) ∩ range (D.edge j) := ⟨mrange, hmj⟩
    rw [D.edge_intersection i j (Ne.symm hj)] at hmem
    rcases hmem.1 with e | e
    · exact mvertex _ e
    · exact mvertex _ e

/-- The Euler lower bound for a polygonal drawing, with the number `c` of
connected components of the graph of drawn end pairs: there are `k` points off
the trace, in pairwise distinct components of its complement, with
`|E| + c + 1 ≤ |V| + k`. Neither connectedness nor a rotation system is
assumed, and isolated vertices are allowed. -/
theorem IsPolygonalDrawing.exists_face_points [Fintype V] [Fintype E]
    (h : IsPolygonalDrawing D r pa pb L) :
    ∃ (k : ℕ) (f : Fin k → ℝ × ℝ),
      Fintype.card E + Nat.card (endsGraph ends Finset.univ).ConnectedComponent + 1 ≤
        Fintype.card V + k ∧
      (∀ i, f i ∉ arcTrace D) ∧
      ∀ i j, i ≠ j → f j ∉ connectedComponentIn (arcTrace D)ᶜ (f i) := by
  obtain ⟨P, hcard, hoff, hsep⟩ := h.isChainSystem.exists_separated Finset.univ
  rw [← h.arcTrace_eq] at hoff hsep
  rw [Finset.card_univ, Nat.card_eq_fintype_card (α := V)] at hcard
  refine ⟨P.card, fun i => (P.equivFin.symm i).val, hcard,
    fun i => hoff _ (P.equivFin.symm i).property,
    fun i j hij hmem => hij ?_⟩
  have := hsep _ (P.equivFin.symm i).property _ (P.equivFin.symm j).property hmem
  exact P.equivFin.symm.injective (Subtype.ext this)

/-- When the drawn ends of each edge of `G` are its two ends, the graph of
drawn end pairs is `G`. -/
theorem endsGraph_univ_eq {G : SimpleGraph V} [Fintype G.edgeSet] (ends : G.edgeSet → V × V)
    (norm : ∀ e, s((ends e).1, (ends e).2) = e.val) : endsGraph ends Finset.univ = G := by
  ext a b
  rw [endsGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨e, -, he⟩ | ⟨e, -, he⟩⟩
    · have hn := norm e
      rw [he] at hn
      have hmem : s(a, b) ∈ G.edgeSet := hn ▸ e.2
      exact hmem
    · have hn := norm e
      rw [he] at hn
      have hmem : s(b, a) ∈ G.edgeSet := hn ▸ e.2
      exact (SimpleGraph.mem_edgeSet G).mp hmem |>.symm
  · intro hadj
    refine ⟨hadj.ne, ?_⟩
    have hn := norm ⟨s(a, b), hadj⟩
    rcases Sym2.eq_iff.mp hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨s(a, b), hadj⟩, Finset.mem_univ _, Prod.ext h1 h2⟩
    · exact Or.inr ⟨⟨s(a, b), hadj⟩, Finset.mem_univ _, Prod.ext h1 h2⟩

/-- The Euler lower bound for a polygonal drawing of a finite simple graph `G`
on its edge set, with the number `c` of connected components of `G`: the
complement of the trace has `k` points in pairwise distinct components with
`|E| + c + 1 ≤ |V| + k`. For connected `G` this is `F ≥ |E| - |V| + 2`. -/
theorem polygonal_face_count {V : Type} [Fintype V] (G : SimpleGraph V)
    (ends : G.edgeSet → V × V) (D : PlanarArcDrawing ends) (r : V → ℝ)
    (pa pb : G.edgeSet → ℝ × ℝ) (L : G.edgeSet → List (ℝ × ℝ))
    (norm : ∀ e, s((ends e).1, (ends e).2) = e.val) (poly : IsPolygonalDrawing D r pa pb L) :
    ∃ (k : ℕ) (f : Fin k → ℝ × ℝ),
      G.edgeSet.ncard + Nat.card G.ConnectedComponent + 1 ≤ Fintype.card V + k ∧
      (∀ i, f i ∉ arcTrace D) ∧
      ∀ i j, i ≠ j → f j ∉ connectedComponentIn (arcTrace D)ᶜ (f i) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨k, f, bound, hf, sep⟩ := poly.exists_face_points
  rw [endsGraph_univ_eq ends norm, ← Nat.card_eq_fintype_card (α := G.edgeSet),
    Nat.card_coe_set_eq] at bound
  exact ⟨k, f, bound, hf, sep⟩

/-- The face bound `PolygonalFaceBound` holds: a polygonal drawing of a finite
simple graph on a nonempty vertex set has `k` points in pairwise distinct
components of the complement of its trace with `|E| + 2 ≤ |V| + k`. The
rotation and marking hypotheses of `PolygonalFaceBound` are not used. -/
theorem polygonalFaceBound : PolygonalFaceBound := by
  intro V _ _ G ends D r pa pb L rot mark norm poly _ _
  obtain ⟨k, f, bound, hf, sep⟩ := polygonal_face_count G ends D r pa pb L norm poly
  have := finite_connectedComponent G
  have pos : 0 < Nat.card G.ConnectedComponent :=
    Nat.card_pos_iff.mpr ⟨⟨G.connectedComponentMk (Classical.arbitrary V)⟩, this⟩
  exact ⟨k, f, by omega, hf, sep⟩

open Classical in
/-- A finite graph with a planar arc drawing and minimum degree at least three
has `|E| + 6 ≤ 3 |V|`. -/
theorem planar_arc_edge_bound {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : HasPlanarArcDrawing G) (hdeg : ∀ v, 2 < G.degree v) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V :=
  edge_bound_of_polygonalFaceBound polygonalFaceBound h hdeg

/-- Planar arc sparsity: every finite simple graph on a nonempty vertex set with
a planar arc drawing has `2 |E| < 6 |V|`. -/
theorem planarArcSparsity : PlanarArcSparsity :=
  planarArcSparsity_of_polygonalFaceBound polygonalFaceBound

/-- Every finite graph with a planar arc drawing is six-colorable. -/
theorem planar_arc_colorable_six {V : Type} [Finite V] {G : SimpleGraph V}
    (h : HasPlanarArcDrawing G) : G.Colorable 6 :=
  planar_arc_colorable_six_of_sparsity planarArcSparsity h

/-- C4 and C5: “The full class thus has supremum at least 33/10.” The values of
the fractional chromatic number over all finite simple graphs with a planar arc
drawing and no four-cycle are bounded above by six, and their real supremum is
at least 33/10. -/
theorem full_class_real_supremum :
    (6 : ℝ) ∈ upperBounds planarFourCycleFreeValues ∧
      (33 / 10 : ℝ) ≤ sSup planarFourCycleFreeValues :=
  full_class_real_supremum_of_arc_sparsity planarArcSparsity

/-- The values of the fractional chromatic number over the manuscript's class
(with an outerplanar vertex deletion) are bounded above by six, and their real
supremum is at least 33/10. -/
theorem manuscript_real_supremum :
    (6 : ℝ) ∈ upperBounds manuscriptValues ∧ (33 / 10 : ℝ) ≤ sSup manuscriptValues :=
  manuscript_real_supremum_of_arc_sparsity planarArcSparsity

end FractionalPlanar.Recursion
