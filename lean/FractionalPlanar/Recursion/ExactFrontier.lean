import FractionalPlanar.Recursion.ChainPointCover

/-! # Exact frontier of the complementary components of a polygonal drawing

Blueprint D5 (`exact_frontier_of_planar_arc_drawing`): for every finite simple
graph with a planar arc drawing there are ends, a polygonal planar arc drawing
`D''` of those ends, a rotation system (the perimeter rotations of the square
cuts) and marks such that the conclusion of `walk_frontier_of_local_sides`
holds unconditionally: the frontier of every complementary component of the
trace is the union of the edge images along finitely many successor walks,
together with the isolated vertices in its closure. Both geometric premises
(orbit transport and the local side cover) are discharged here. The statement
concerns the constructed polygonal drawing, not the original one. -/

namespace FractionalPlanar.Recursion
open Set Metric
open Classical

/-- A point of a radial arm at the full radius is the arm's endpoint. -/
theorem eq_of_mem_segment_of_dist_eq {c p y : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hp : dist p c = ρ) (hy : y ∈ segment ℝ c p) (hd : dist y c = ρ) : y = p := by
  obtain ⟨t, ht0, ht1, rfl⟩ := (mem_segment_right_iff _ _ _).1 hy
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
    ← dist_eq_norm, hp] at hd
  have ht : t = 1 := by
    have := mul_right_cancel₀ hρ.ne' (hd.trans (one_mul ρ).symm)
    exact this
  rw [ht, one_smul]
  abel

/-- Blueprint D5: “for every finite simple `G` with `HasPlanarArcDrawing G`, there are
`ends`, `D''`, `rot`, `outMark` such that the conclusion of
`walk_frontier_of_local_sides` holds unconditionally.” The ends realize the edges,
and for every point `x` off the trace of `D''` the frontier of its complementary
component is exactly the union of the edge images along the successor walks of a
finite set of orbits, together with the isolated vertices in the closure of the
component. -/
theorem HasPlanarArcDrawing.exact_frontier {V : Type} [Finite V] {G : SimpleGraph V}
    (h : HasPlanarArcDrawing G) :
    ∃ (ends : G.edgeSet → V × V) (D'' : PlanarArcDrawing ends)
      (rot : ∀ v, Equiv.Perm (Based G v)) (mark : G.Dart → ℝ × ℝ),
      (∀ e, s((ends e).1, (ends e).2) = e.val) ∧
      ∀ x ∈ (arcTrace D'')ᶜ,
        ∃ walks : Set (Quotient (Equiv.Perm.SameCycle.setoid (dartSuccessor rot))),
          (∀ q ∈ walks, ∃ L : List G.Dart, L.Nodup ∧ (∀ e, e ∈ L ↔ Quotient.mk _ e = q) ∧
            ∀ e (he : e ∈ L), L.next e he = dartSuccessor rot e ∧ (L.next e he).fst = e.snd) ∧
          ∀ y, y ∈ frontier (connectedComponentIn (arcTrace D'')ᶜ x) ↔
            (∃ d, Quotient.mk _ d ∈ walks ∧ y ∈ range (D''.edge ⟨d.edge, d.edge_mem⟩)) ∨
            ∃ v, D''.vertex v = y ∧ (∀ e, v ≠ (ends e).1 ∧ v ≠ (ends e).2) ∧
              y ∈ closure (connectedComponentIn (arcTrace D'')ᶜ x) := by
  obtain ⟨ends, D, r, a, b, ports, _, norm, C, spec, _⟩ := h.exists_port_successor
  obtain ⟨D'', L, hv, hL, hext, hdisj, hrange⟩ := C.exists_polygonalDrawing
  have trace := polygonal_perimeter_trace C hv hrange hext
  have inside := polygonal_trace_in_square C hv hrange hext
  have hr := C.positive
  -- every open-arm point lies only on its own edge
  have portCore {e : G.edgeSet} {v : V} {p : ℝ × ℝ} (hp : IsPortAt D a b e v p) :
      p ∈ D.edge e '' Icc (a e) (b e) := by
    rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨_, ⟨le_rfl, (C.internal e).2.1.le⟩, rfl⟩
    · exact ⟨_, ⟨(C.internal e).2.1.le, le_rfl⟩, rfl⟩
  have arm : ∀ (d : G.Dart) (f : G.edgeSet),
      ∀ y ∈ openSegment ℝ (D.vertex d.fst) (ports d.fst ⟨d, rfl⟩).val,
        y ∈ range (D''.edge f) ↔ f = ⟨d.edge, d.edge_mem⟩ := by
    intro d f y hy
    have hp := (ports d.fst ⟨d, rfl⟩).property
    rw [polygonal_arm_mem_iff C hv hrange hext hp f hy]
    have sp := spec d.fst ⟨d, rfl⟩
    simp only at sp
    have ownPort : IsPortAt D a b ⟨d.edge, d.edge_mem⟩ d.fst (ports d.fst ⟨d, rfl⟩).val := by
      rw [sp]
      split_ifs with h1
      · exact Or.inl ⟨h1, rfl⟩
      · refine Or.inr ⟨?_, rfl⟩
        have hn := norm ⟨d.edge, d.edge_mem⟩
        change _ = s(d.fst, d.snd) at hn
        rw [Sym2.eq_iff] at hn
        rcases hn with ⟨h, _⟩ | ⟨_, h⟩
        · exact (h1 h).elim
        · exact h
    constructor
    · intro hpf
      by_contra hne
      exact disjoint_left.mp (C.disjoint f _ hne) (portCore hpf) (portCore ownPort)
    · rintro rfl
      exact ownPort
  -- the marks and the two premises
  obtain ⟨outMark, inMark, keys, matchMark, corner, transport⟩ :=
    exists_perimeter_corner_marks hr trace ports
  obtain ⟨along, chainCover⟩ := polygonal_chain_sides C hv norm L hL hrange hext hdisj trace
    ports spec outMark inMark keys matchMark corner
  have squareCover := vertex_square_local_sides_of_marks hr hv norm trace inside ports arm
    outMark inMark keys matchMark corner along
  -- the ports lie on the chains
  have endsNe (e : G.edgeSet) : (ends e).1 ≠ (ends e).2 :=
    G.ne_of_adj (G.mem_edgeSet.mp (norm e ▸ e.property))
  have paNe (e : G.edgeSet) : D.edge e (a e) ≠ D.edge e (b e) := by
    intro h
    have ha := mem_closedBall.mpr (C.source e).le
    have hb := mem_closedBall.mpr (C.target e).le
    rw [h] at ha
    exact disjoint_left.mp (C.separated _ _ (endsNe e)) ha hb
  have len2 (e : G.edgeSet) : 2 ≤ (L e).length := by
    obtain ⟨-, hLh, hLl⟩ := hL e
    by_contra hlt
    push_neg at hlt
    have h0 : (L e).getD 0 0 = D.edge e (a e) := List.getD_zero_of_head? hLh
    have h1 : (L e).getD ((L e).length - 1) 0 = D.edge e (b e) := List.getD_last_of_getLast? hLl
    have : (L e).length - 1 = 0 := by omega
    rw [this] at h1
    exact paNe e (h0.symm.trans h1)
  have headMem (e : G.edgeSet) : D.edge e (a e) ∈ chainSet (L e) := by
    rw [← List.getD_zero_of_head? (hL e).2.1]
    exact chainSeg_subset_chainSet (L e) (by have := len2 e; omega) (left_mem_segment ℝ _ _)
  have lastMem (e : G.edgeSet) : D.edge e (b e) ∈ chainSet (L e) := by
    rw [← List.getD_last_of_getLast? (hL e).2.2]
    have h2 := len2 e
    have : (L e).length - 1 = ((L e).length - 2) + 1 := by omega
    rw [this]
    exact chainSeg_subset_chainSet (L e) (by omega) (right_mem_segment ℝ _ _)
  refine ⟨ends, D'', fun v => perimeterRotation (D.vertex v) (r v)
    ((ports v).toEmbedding.trans (Function.Embedding.subtype _)), outMark, norm, ?_⟩
  apply walk_frontier_of_localSideCover D'' _ outMark (transport along)
  rintro y ⟨e, hy⟩
  have hy' := hy
  rw [hrange e] at hy'
  -- a point of a radial arm is inside the open square or is the port
  have armCase (v : V) (p : ℝ × ℝ) (hp : dist p (D.vertex v) = r v) (hpc : p ∈ chainSet (L e))
      (hs : y ∈ segment ℝ (D.vertex v) p) : LocalSideCover D'' outMark y := by
    have hball : y ∈ closedBall (D.vertex v) (r v) :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self (hr v).le)
        (mem_closedBall.mpr hp.le) hs
    rcases lt_or_eq_of_le (mem_closedBall.mp hball) with hlt | heq
    · exact squareCover v y hlt ⟨e, hy⟩
    · have : y = p := eq_of_mem_segment_of_dist_eq (hr v) hp hs heq
      subst this
      exact chainCover e _ hpc
  rcases hy' with (hy' | hy') | hy'
  · exact armCase _ _ (C.source e) (headMem e) hy'
  · exact chainCover e y hy'
  · exact armCase _ _ (C.target e) (lastMem e) hy'

end FractionalPlanar.Recursion
