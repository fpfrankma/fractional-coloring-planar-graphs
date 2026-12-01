import FractionalPlanar.Recursion.ExactFrontier
import FractionalPlanar.Recursion.WalkFiberFrontier

/-! # The exact frontier theorem with its polygonal, rotation and mark data exported

`HasPlanarArcDrawing.exact_frontier` proves the frontier equality for a drawing
`D''` that is polygonal by construction, for the perimeter rotations of that
drawing, and for marks placed in its perimeter gaps, but its statement keeps
none of that: `D''` is only a `PlanarArcDrawing`, the rotations are arbitrary
permutations and the marks do not occur in the conclusion. This module states
the same theorem with the three pieces of data in the conclusion.

* `IsPolygonalDrawing`: every edge is two straight radial arms inside pairwise
  disjoint vertex squares joined by a simple polygonal chain outside the squares.
* `IsPerimeterRotation`: the drawing meets each square perimeter exactly in the
  ports of the darts at that vertex, and the rotation at the vertex is the
  cyclic successor in the counterclockwise order of those ports.
* `IsPerimeterMarking`: each mark sits on a square perimeter off the drawing, in
  the gap immediately after the port of the reversed arriving dart; marks along
  a successor orbit lie in one complementary component; and every point of the
  drawing has a local side cover attached to the marks.

The squares are closed balls of the sup metric on `ℝ × ℝ`. These predicates
describe the drawing constructed here. Nothing is proved about how they relate
to rotation systems of other drawings of the same graph, and no Euler or
edge-count consequence is drawn. -/

namespace FractionalPlanar.Recursion
open Set Metric
open Classical

/-- The port of a dart: the perimeter point of its edge on the square of its
tail, `pa e` when the tail is the first end of the edge and `pb e` otherwise. -/
noncomputable def dartPort {V : Type} {G : SimpleGraph V} (ends : G.edgeSet → V × V)
    (pa pb : G.edgeSet → ℝ × ℝ) (d : G.Dart) : ℝ × ℝ :=
  if (ends ⟨d.edge, d.edge_mem⟩).1 = d.fst then pa ⟨d.edge, d.edge_mem⟩
  else pb ⟨d.edge, d.edge_mem⟩

/-- The drawing `D` is polygonal with explicit data: positive radii `r` whose
closed vertex squares are pairwise disjoint, ports `pa e` and `pb e` on the
perimeters of the squares of the two ends of `e`, and vertex lists `L e` of
simple polygonal chains from `pa e` to `pb e` that avoid every closed square
except at the two ports and are pairwise disjoint; the image of the edge `e` is
exactly the radial segment to `pa e`, the chain, and the radial segment to
`pb e`. -/
structure IsPolygonalDrawing {V E : Type*} {ends : E → V × V} (D : PlanarArcDrawing ends)
    (r : V → ℝ) (pa pb : E → ℝ × ℝ) (L : E → List (ℝ × ℝ)) : Prop where
  positive : ∀ v, 0 < r v
  separated : ∀ v w, v ≠ w →
    Disjoint (closedBall (D.vertex v) (r v)) (closedBall (D.vertex w) (r w))
  source : ∀ e, dist (pa e) (D.vertex (ends e).1) = r (ends e).1
  target : ∀ e, dist (pb e) (D.vertex (ends e).2) = r (ends e).2
  simple : ∀ e, SimpleChain (L e)
  head : ∀ e, (L e).head? = some (pa e)
  last : ∀ e, (L e).getLast? = some (pb e)
  exterior : ∀ e, chainSet (L e) \ {pa e, pb e} ⊆ (⋃ v, closedBall (D.vertex v) (r v))ᶜ
  disjoint : ∀ e f, e ≠ f → Disjoint (chainSet (L e)) (chainSet (L f))
  range_eq : ∀ e, range (D.edge e) =
    (segment ℝ (D.vertex (ends e).1) (pa e) ∪ chainSet (L e)) ∪
      segment ℝ (D.vertex (ends e).2) (pb e)

/-- The rotation system `rot` is the one read off the drawing `D` at the square
perimeters. The trace meets the perimeter of the square of `v` exactly in the
ports of the darts based at `v`, distinct darts at one vertex have distinct
ports, and `rot v` sends a dart to the dart whose port is the next one in the
order of `squareKey` (counterclockwise from the bottom-left corner), wrapping
from the greatest key to the least. Since `squareKey` is injective this
determines `rot v`. -/
structure IsPerimeterRotation {V : Type} {G : SimpleGraph V} {ends : G.edgeSet → V × V}
    (D : PlanarArcDrawing ends) (r : V → ℝ) (port : G.Dart → ℝ × ℝ)
    (rot : ∀ v, Equiv.Perm (Based G v)) : Prop where
  trace : ∀ v, arcTrace D ∩ sphere (D.vertex v) (r v) = {p | ∃ d : G.Dart, d.fst = v ∧ port d = p}
  injective : ∀ d d' : G.Dart, d.fst = d'.fst → port d = port d' → d = d'
  next : ∀ v (i : Based G v),
    (squareKey (D.vertex v) (r v) (port i.val) < squareKey (D.vertex v) (r v) (port (rot v i).val) ∧
      ∀ j : Based G v, squareKey (D.vertex v) (r v) (port i.val) <
          squareKey (D.vertex v) (r v) (port j.val) →
        squareKey (D.vertex v) (r v) (port (rot v i).val) ≤
          squareKey (D.vertex v) (r v) (port j.val)) ∨
    ((∀ j : Based G v, squareKey (D.vertex v) (r v) (port j.val) ≤
          squareKey (D.vertex v) (r v) (port i.val)) ∧
      ∀ j : Based G v, squareKey (D.vertex v) (r v) (port (rot v i).val) ≤
          squareKey (D.vertex v) (r v) (port j.val))

/-- The marks are attached to the drawing `D` and the rotation `rot`. Every dart
is `dartSuccessor rot d` for exactly one dart `d`, and its mark lies on the
perimeter of the square of its tail `d.snd`, off the trace, with key strictly
after the port of the reversed arriving dart `d.symm` and strictly before every
later port at that vertex. Marks of darts in one successor orbit lie in one
component of the complement of the trace, and every point of an edge has a
local side cover (`LocalSideCover`) whose sides reach the components of the
marks of the darts through that point. -/
structure IsPerimeterMarking {V : Type} {G : SimpleGraph V} {ends : G.edgeSet → V × V}
    (D : PlanarArcDrawing ends) (r : V → ℝ) (port : G.Dart → ℝ × ℝ)
    (rot : ∀ v, Equiv.Perm (Based G v)) (mark : G.Dart → ℝ × ℝ) : Prop where
  position : ∀ d : G.Dart,
    mark (dartSuccessor rot d) ∈ sphere (D.vertex d.snd) (r d.snd) ∧
    mark (dartSuccessor rot d) ∉ arcTrace D ∧
    squareKey (D.vertex d.snd) (r d.snd) (port d.symm) <
      squareKey (D.vertex d.snd) (r d.snd) (mark (dartSuccessor rot d)) ∧
    ∀ j : G.Dart, j.fst = d.snd →
      squareKey (D.vertex d.snd) (r d.snd) (port d.symm) <
        squareKey (D.vertex d.snd) (r d.snd) (port j) →
      squareKey (D.vertex d.snd) (r d.snd) (mark (dartSuccessor rot d)) <
        squareKey (D.vertex d.snd) (r d.snd) (port j)
  transport : ∀ d e, (dartSuccessor rot).SameCycle d e →
    mark e ∈ connectedComponentIn (arcTrace D)ᶜ (mark d)
  cover : ∀ y, (∃ e, y ∈ range (D.edge e)) → LocalSideCover D mark y

/-- Every mark of a perimeter marking is off the trace. -/
theorem IsPerimeterMarking.mark_notMem {V : Type} {G : SimpleGraph V} {ends : G.edgeSet → V × V}
    {D : PlanarArcDrawing ends} {r : V → ℝ} {port : G.Dart → ℝ × ℝ}
    {rot : ∀ v, Equiv.Perm (Based G v)} {mark : G.Dart → ℝ × ℝ}
    (hm : IsPerimeterMarking D r port rot mark) (d : G.Dart) : mark d ∉ arcTrace D := by
  have h := (hm.position ((dartSuccessor rot).symm d)).2.1
  rwa [Equiv.apply_symm_apply] at h

/-- Each dart borders the face of its mark: for a perimeter marking, the whole
image of the edge of a dart lies in the frontier of the complementary component
containing the mark of that dart. -/
theorem IsPerimeterMarking.edge_subset_frontier {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} {D : PlanarArcDrawing ends} {r : V → ℝ} {port : G.Dart → ℝ × ℝ}
    {rot : ∀ v, Equiv.Perm (Based G v)} {mark : G.Dart → ℝ × ℝ}
    (hm : IsPerimeterMarking D r port rot mark) (d : G.Dart) :
    range (D.edge ⟨d.edge, d.edge_mem⟩) ⊆
      frontier (connectedComponentIn (arcTrace D)ᶜ (mark d)) := by
  intro y hy
  obtain ⟨walks, fiber, -, fr⟩ := walk_frontier_of_localSideCover_fiber D rot mark
    hm.transport hm.cover (mark d) (hm.mark_notMem d)
  exact (fr y).2 (Or.inl ⟨d, (fiber d).2 (mem_connectedComponentIn (hm.mark_notMem d)), hy⟩)

/-- Blueprint D5 with its data exported: “for every finite simple `G` with
`HasPlanarArcDrawing G`, there are `ends`, a polygonal `D''` with explicit
chains, `rot`, `outMark` such that the conclusion of
`walk_frontier_of_local_sides` holds unconditionally.” The ends realize the
edges; the drawing is polygonal with the exported radii, ports and chains; the
rotation is the perimeter rotation of that drawing at the ports of the darts;
the marks are perimeter marks of that drawing and rotation; and for every point
`x` off the trace, the successor orbits whose marks lie in the complementary
component of `x` are listed by duplicate-free cyclic lists, and the frontier of
that component is exactly the union of the edge images of those orbits together
with the isolated vertices in the closure of the component. -/
theorem HasPlanarArcDrawing.exact_polygonal_frontier {V : Type} [Finite V] {G : SimpleGraph V}
    (h : HasPlanarArcDrawing G) :
    ∃ (ends : G.edgeSet → V × V) (D'' : PlanarArcDrawing ends) (r : V → ℝ)
      (pa pb : G.edgeSet → ℝ × ℝ) (L : G.edgeSet → List (ℝ × ℝ))
      (rot : ∀ v, Equiv.Perm (Based G v)) (mark : G.Dart → ℝ × ℝ),
      (∀ e, s((ends e).1, (ends e).2) = e.val) ∧
      IsPolygonalDrawing D'' r pa pb L ∧
      IsPerimeterRotation D'' r (dartPort ends pa pb) rot ∧
      IsPerimeterMarking D'' r (dartPort ends pa pb) rot mark ∧
      ∀ x ∈ (arcTrace D'')ᶜ,
        ∃ walks : Set (Quotient (Equiv.Perm.SameCycle.setoid (dartSuccessor rot))),
          (∀ d, Quotient.mk _ d ∈ walks ↔ mark d ∈ connectedComponentIn (arcTrace D'')ᶜ x) ∧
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
  -- the local side cover at every point of the drawing
  have cover : ∀ y, (∃ e, y ∈ range (D''.edge e)) → LocalSideCover D'' outMark y := by
    rintro y ⟨e, hy⟩
    have hy' := hy
    rw [hrange e] at hy'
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
  -- the exported port function agrees with the port bijections
  set pa : G.edgeSet → ℝ × ℝ := fun e => D.edge e (a e) with hpa
  set pb : G.edgeSet → ℝ × ℝ := fun e => D.edge e (b e) with hpb
  have portEq : ∀ v (i : Based G v), (ports v i).val = dartPort ends pa pb i.val := by
    rintro v ⟨d, rfl⟩
    exact spec d.fst ⟨d, rfl⟩
  have portMem : ∀ (d : G.Dart) (v : V) (hd : d.fst = v),
      dartPort ends pa pb d ∈ cutPorts D a b v := by
    intro d v hd
    rw [← portEq v ⟨d, hd⟩]
    exact (ports v ⟨d, hd⟩).property
  set rot : ∀ v, Equiv.Perm (Based G v) := fun v => perimeterRotation (D.vertex v) (r v)
    ((ports v).toEmbedding.trans (Function.Embedding.subtype _)) with hrot
  have hvx : ∀ v, D''.vertex v = D.vertex v := congrFun hv
  refine ⟨ends, D'', r, pa, pb, L, rot, outMark, norm, ?_, ?_, ?_,
    walk_frontier_of_localSideCover_fiber D'' rot outMark (transport along) cover⟩
  · -- polygonal data
    refine ⟨hr, ?_, ?_, ?_, fun e => (hL e).1, fun e => (hL e).2.1, fun e => (hL e).2.2,
      ?_, hdisj, ?_⟩
    · intro v w hvw
      rw [hvx, hvx]
      exact C.separated v w hvw
    · intro e
      rw [hvx]
      exact C.source e
    · intro e
      rw [hvx]
      exact C.target e
    · intro e
      rw [hv]
      exact hext e
    · intro e
      rw [hvx, hvx]
      exact hrange e
  · -- the rotation
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rw [hvx, trace v]
      ext p
      constructor
      · intro hp
        refine ⟨((ports v).symm ⟨p, hp⟩).val, ((ports v).symm ⟨p, hp⟩).property, ?_⟩
        rw [← portEq v, Equiv.apply_symm_apply]
      · rintro ⟨d, hd, rfl⟩
        exact portMem d v hd
    · intro d d' hfst hport
      have e1 := portEq d.fst ⟨d, rfl⟩
      have e2 := portEq d.fst ⟨d', hfst.symm⟩
      have : (ports d.fst) ⟨d, rfl⟩ = (ports d.fst) ⟨d', hfst.symm⟩ :=
        Subtype.ext (e1.trans (hport.trans e2.symm))
      exact congrArg Subtype.val ((ports d.fst).injective this)
    · intro v i
      have key : ∀ j : Based G v, squareKey (D.vertex v) (r v)
          (((ports v).toEmbedding.trans (Function.Embedding.subtype _)) j) =
          squareKey (D''.vertex v) (r v) (dartPort ends pa pb j.val) := by
        intro j
        rw [hvx]
        exact congrArg _ (portEq v j)
      have cases := (perimeterRotation_cases (D.vertex v) (r v)
        ((ports v).toEmbedding.trans (Function.Embedding.subtype _)) i).1
      simp only [key] at cases
      exact cases
  · -- the marks
    refine ⟨?_, transport along, cover⟩
    intro d
    have hm := matchMark d
    have hin : inMark d ∈ sphere (D.vertex d.snd) (r d.snd) \ cutPorts D a b d.snd :=
      connectedComponentIn_nonempty_iff.mp ⟨_, corner d⟩
    have hk := keys d
    simp only at hk
    rw [portEq d.snd ⟨d.symm, rfl⟩] at hk
    change outMark (dartSuccessor rot d) = inMark d at hm
    rw [hm, hvx]
    refine ⟨hin.1, ?_, hk.1, ?_⟩
    · intro ht
      exact hin.2 ((trace d.snd).subset ⟨ht, hin.1⟩)
    · intro j hj hlt
      exact hk.2 _ (portMem j d.snd hj) hlt

end FractionalPlanar.Recursion
