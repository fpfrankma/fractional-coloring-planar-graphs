import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import FractionalPlanar.Recursion.PolygonalFrontier

/-! # Every face carries a mark, and faces are bounded by at least three darts

Counting steps on top of the exact frontier theorem.

* `exists_mark_mem_component`: if the graph has an edge, every component of the
  complement of the trace contains the mark of some dart. With the fiber clause
  of the frontier theorem this makes the map from successor orbits to
  complementary components surjective.
* `IsPerimeterRotation.successor_three`: when every vertex is the tail of two
  distinct darts, a dart and its first two successors are pairwise distinct.
* `three_mul_separated_le`: under the same degree condition, any `k` points in
  pairwise distinct complementary components satisfy `3 * k ≤ 2 * |E|`.

None of these gives a lower bound on the number of components; that is the
Euler (Jordan curve) direction and is not proved here. -/

namespace FractionalPlanar.Recursion
open Set Metric
open Classical

/-- A nonempty open set of the plane that is disjoint from a finite set `S` and
whose frontier lies in `S` contains the whole complement of `S`. -/
theorem compl_finite_subset_of_frontier_subset {U S : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) (hS : S.Finite) (hfr : frontier U ⊆ S) (hdisj : Disjoint U S) :
    Sᶜ ⊆ U := by
  have rank : 1 < Module.rank ℝ (ℝ × ℝ) := by simp [one_add_one_eq_two]
  have conn := (hS.countable.isConnected_compl_of_one_lt_rank rank).isPreconnected
  obtain ⟨x, hx⟩ := hne
  refine conn.subset_of_closure_inter_subset hU ⟨x, disjoint_left.mp hdisj hx, hx⟩ ?_
  rintro y ⟨hc, hyS⟩
  by_contra hyU
  exact hyS (hfr ⟨hc, by rwa [hU.interior_eq]⟩)

/-- Every face carries a mark: for a planar arc drawing of the edges of a finite
simple graph (indexed by `G.edgeSet` with drawn ends `ends`), under orbit
transport of the marks and the local side cover at every edge point, if the
graph has an edge then every component of the complement of the trace contains
the mark of some dart. -/
theorem exists_mark_mem_component {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} (D : PlanarArcDrawing ends)
    (rot : ∀ v, Equiv.Perm (Based G v)) (mark : G.Dart → ℝ × ℝ)
    (transport : ∀ d e, (dartSuccessor rot).SameCycle d e →
      mark e ∈ connectedComponentIn (arcTrace D)ᶜ (mark d))
    (sides : ∀ y, (∃ e, y ∈ range (D.edge e)) → LocalSideCover D mark y)
    (e₀ : G.edgeSet) :
    ∀ x ∈ (arcTrace D)ᶜ, ∃ d, mark d ∈ connectedComponentIn (arcTrace D)ᶜ x := by
  intro x hx
  by_contra hno
  push_neg at hno
  obtain ⟨walks, fiber, -, fr⟩ :=
    walk_frontier_of_localSideCover_fiber D rot mark transport sides x hx
  have closed : IsClosed (arcTrace D) :=
    (finite_range D.vertex).isClosed.union (isClosed_iUnion_of_finite fun e =>
      (isCompact_range (D.edge_embedding e).continuous).isClosed)
  have hsub : frontier (connectedComponentIn (arcTrace D)ᶜ x) ⊆
      D.vertex '' {v | ∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2} := by
    intro y hy
    rcases (fr y).1 hy with ⟨d, hd, -⟩ | ⟨v, hv, iso, -⟩
    · exact (hno d ((fiber d).1 hd)).elim
    · exact ⟨v, iso, hv⟩
  have hUT : connectedComponentIn (arcTrace D)ᶜ x ⊆ (arcTrace D)ᶜ :=
    connectedComponentIn_subset _ _
  have hST : D.vertex '' {v | ∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2} ⊆ arcTrace D := by
    rintro _ ⟨v, -, rfl⟩
    exact Or.inl ⟨v, rfl⟩
  have big := compl_finite_subset_of_frontier_subset closed.isOpen_compl.connectedComponentIn
    ⟨x, mem_connectedComponentIn hx⟩ ((toFinite _).image _) hsub
    (disjoint_left.mpr fun y hyU hyS => hUT hyU (hST hyS))
  have hv : D.vertex (ends e₀).1 ∈ D.vertex '' {v | ∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2} := by
    by_contra hn
    exact hUT (big hn) (Or.inl ⟨_, rfl⟩)
  obtain ⟨v, iso, hv⟩ := hv
  exact (iso e₀).1 (D.vertex_injective hv)

/-- The dart successor reverses the dart and applies the rotation at its head. -/
theorem dartSuccessor_apply {V : Type} {G : SimpleGraph V}
    (rot : ∀ v, Equiv.Perm (Based G v)) (d : G.Dart) :
    dartSuccessor rot d = (rot d.snd ⟨d.symm, rfl⟩).val := rfl

/-- The successor of a dart starts where the dart ends. -/
theorem dartSuccessor_fst {V : Type} {G : SimpleGraph V}
    (rot : ∀ v, Equiv.Perm (Based G v)) (d : G.Dart) :
    (dartSuccessor rot d).fst = d.snd :=
  (rot d.snd ⟨d.symm, rfl⟩).property

section rotation

variable {V : Type} {G : SimpleGraph V} {ends : G.edgeSet → V × V}
  {D : PlanarArcDrawing ends} {r : V → ℝ} {port : G.Dart → ℝ × ℝ}
  {rot : ∀ v, Equiv.Perm (Based G v)}

/-- A perimeter rotation fixes a dart only at a vertex with no other dart. -/
theorem IsPerimeterRotation.eq_of_fixed (hr : IsPerimeterRotation D r port rot) {v : V}
    {i : Based G v} (hfix : rot v i = i) (j : Based G v) : j = i := by
  rcases hr.next v i with ⟨hlt, -⟩ | ⟨hmax, hmin⟩
  · rw [hfix] at hlt
    exact (lt_irrefl _ hlt).elim
  · rw [hfix] at hmin
    have hp := squareKey_injective _ _ (le_antisymm (hmax j) (hmin j))
    exact Subtype.ext (hr.injective _ _ (j.property.trans i.property.symm) hp)

/-- For a perimeter rotation of a graph in which every vertex is the tail of two
distinct darts, a dart, its successor and its second successor are pairwise
distinct: every successor orbit has at least three darts. -/
theorem IsPerimeterRotation.successor_three (hr : IsPerimeterRotation D r port rot)
    (hdeg : ∀ v : V, ∃ d d' : G.Dart, d.fst = v ∧ d'.fst = v ∧ d ≠ d') (d : G.Dart) :
    dartSuccessor rot d ≠ d ∧ dartSuccessor rot (dartSuccessor rot d) ≠ dartSuccessor rot d ∧
      dartSuccessor rot (dartSuccessor rot d) ≠ d := by
  have step : ∀ e : G.Dart, dartSuccessor rot e ≠ e := by
    intro e h
    have := dartSuccessor_fst rot e
    rw [h] at this
    exact e.adj.ne this
  refine ⟨step d, step _, fun h => ?_⟩
  have h1 := dartSuccessor_fst rot d
  have h2 := dartSuccessor_fst rot (dartSuccessor rot d)
  rw [h] at h2
  have hsymm : dartSuccessor rot d = d.symm :=
    SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2.symm)
  have hfix : rot d.snd ⟨d.symm, rfl⟩ = ⟨d.symm, rfl⟩ := Subtype.ext hsymm
  obtain ⟨a, b, ha, hb, hab⟩ := hdeg d.snd
  have ea := hr.eq_of_fixed hfix ⟨a, ha⟩
  have eb := hr.eq_of_fixed hfix ⟨b, hb⟩
  exact hab (congrArg Subtype.val (ea.trans eb.symm))

end rotation

/-- Faces are bounded by at least three darts: for a perimeter rotation and a
perimeter marking of a drawing of a finite simple graph on a nonempty vertex
set in which every vertex is the tail of two distinct darts, any `k` points off
the trace lying in pairwise distinct components of its complement satisfy
`3 * k ≤ 2 * |E(G)|`. -/
theorem three_mul_separated_le {V : Type} [Finite V] [Nonempty V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} {D : PlanarArcDrawing ends} {r : V → ℝ}
    {port : G.Dart → ℝ × ℝ} {rot : ∀ v, Equiv.Perm (Based G v)} {mark : G.Dart → ℝ × ℝ}
    (hr : IsPerimeterRotation D r port rot) (hm : IsPerimeterMarking D r port rot mark)
    (hdeg : ∀ v : V, ∃ d d' : G.Dart, d.fst = v ∧ d'.fst = v ∧ d ≠ d')
    (k : ℕ) (f : Fin k → ℝ × ℝ) (hf : ∀ i, f i ∉ arcTrace D)
    (sep : ∀ i j, i ≠ j → f j ∉ connectedComponentIn (arcTrace D)ᶜ (f i)) :
    3 * k ≤ 2 * G.edgeSet.ncard := by
  let _ := Fintype.ofFinite V
  obtain ⟨d₀, -, -, -, -⟩ := hdeg (Classical.arbitrary V)
  have ex := exists_mark_mem_component D rot mark hm.transport hm.cover
    ⟨d₀.edge, d₀.edge_mem⟩
  choose g hg using fun i => ex (f i) (hf i)
  set s := dartSuccessor rot with hs
  let t : G.Dart → Fin 3 → G.Dart := fun d a => ![d, s d, s (s d)] a
  have cyc : ∀ d a, s.SameCycle d (t d a) := by
    intro d a
    fin_cases a
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    · exact Equiv.Perm.sameCycle_apply_right.mpr
        (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
  have inj3 : ∀ d, Function.Injective (t d) := by
    intro d a b hab
    obtain ⟨h1, h2, h3⟩ := hr.successor_three hdeg d
    rw [← hs] at h1 h2 h3
    fin_cases a <;> fin_cases b <;> simp [t] at hab <;>
      first | rfl | exact (h1 hab).elim | exact (h1 hab.symm).elim | exact (h2 hab).elim |
        exact (h2 hab.symm).elim | exact (h3 hab).elim | exact (h3 hab.symm).elim
  have inComp : ∀ i a, mark (t (g i) a) ∈ connectedComponentIn (arcTrace D)ᶜ (f i) := by
    intro i a
    rw [connectedComponentIn_eq (hg i)]
    exact hm.transport _ _ (cyc (g i) a)
  have inj : Function.Injective (fun p : Fin k × Fin 3 => t (g p.1) p.2) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only at h
    have hij : i = j := by
      by_contra hne
      have m1 := inComp i a
      have m2 := inComp j b
      rw [h] at m1
      have eq := (connectedComponentIn_eq m1).trans (connectedComponentIn_eq m2).symm
      refine sep i j hne ?_
      rw [eq]
      exact mem_connectedComponentIn (hf j)
    subst hij
    rw [inj3 (g i) h]
  have card := Fintype.card_le_of_injective _ inj
  have edges : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    G.dart_card_eq_twice_card_edges, ← edges] at card
  omega

end FractionalPlanar.Recursion
