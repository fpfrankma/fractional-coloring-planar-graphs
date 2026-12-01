import FractionalPlanar.Recursion.PolygonalDrawing
import FractionalPlanar.Recursion.PerimeterTrace
import FractionalPlanar.Recursion.GapWedge

/-! # Trace of the polygonal drawing near the vertex squares

Blueprint A6 (`polygonal_perimeter_trace`) and E1 (`trace_in_open_square`),
plus the fact that an open-arm point lies on no edge other than the edge of its
port. All three are stated for any drawing with the range description of
`SquareCuts.exists_polygonalDrawing`. -/

namespace FractionalPlanar.Recursion
open Set Metric

variable {V E : Type*} {ends : E → V × V} {D D'' : PlanarArcDrawing ends} {r : V → ℝ}
  {a b : E → unitInterval} {L : E → List (ℝ × ℝ)}

section

variable (C : SquareCuts D r a b) (hv : D''.vertex = D.vertex)
  (hrange : ∀ e, range (D''.edge e) =
    (segment ℝ (D.vertex (ends e).1) (D.edge e (a e)) ∪ chainSet (L e)) ∪
      segment ℝ (D.vertex (ends e).2) (D.edge e (b e)))
  (hext : ∀ e, chainSet (L e) \ {D.edge e (a e), D.edge e (b e)} ⊆
    (⋃ v, closedBall (D.vertex v) (r v))ᶜ)
include C hv hrange hext

private theorem portRadius' {e v p} (h : IsPortAt D a b e v p) : dist p (D.vertex v) = r v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C.source e
  · exact C.target e

private theorem arm_subset_range {e v p} (h : IsPortAt D a b e v p) :
    segment ℝ (D.vertex v) p ⊆ range (D''.edge e) := by
  rw [hrange]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right

/-- Every trace point is a vertex, a chain point, or an arm point. -/
private theorem classify {x : ℝ × ℝ} (hx : x ∈ arcTrace D'') :
    (∃ w, x = D.vertex w) ∨ (∃ e, x ∈ chainSet (L e)) ∨
      ∃ e v p, IsPortAt D a b e v p ∧ x ∈ segment ℝ (D.vertex v) p := by
  rcases hx with ⟨w, hw⟩ | hx
  · exact Or.inl ⟨w, by rw [← hw, hv]⟩
  · obtain ⟨e, hx⟩ := mem_iUnion.mp hx
    rw [hrange] at hx
    rcases hx with (hs | hc) | ht
    · exact Or.inr (Or.inr ⟨e, _, _, Or.inl ⟨rfl, rfl⟩, hs⟩)
    · exact Or.inr (Or.inl ⟨e, hc⟩)
    · exact Or.inr (Or.inr ⟨e, _, _, Or.inr ⟨rfl, rfl⟩, ht⟩)

/-- A chain point inside a closed vertex square is a port of that square. -/
private theorem chain_in_square {e : E} {x : ℝ × ℝ} (hx : x ∈ chainSet (L e)) {v : V}
    (hsq : x ∈ closedBall (D.vertex v) (r v)) : x ∈ cutPorts D a b v ∧ dist x (D.vertex v) = r v := by
  have hp : x = D.edge e (a e) ∨ x = D.edge e (b e) := by
    by_contra h
    push Not at h
    exact hext e ⟨hx, by simp [h.1, h.2]⟩ (mem_iUnion.mpr ⟨v, hsq⟩)
  have same {w} (hw : x ∈ closedBall (D.vertex w) (r w)) : w = v := by
    by_contra ne
    exact disjoint_left.mp (C.separated w v ne) hw hsq
  rcases hp with rfl | rfl
  · have := same (mem_closedBall.mpr (C.source e).le)
    subst this
    exact ⟨⟨e, Or.inl ⟨rfl, rfl⟩⟩, C.source e⟩
  · have := same (mem_closedBall.mpr (C.target e).le)
    subst this
    exact ⟨⟨e, Or.inr ⟨rfl, rfl⟩⟩, C.target e⟩

/-- Blueprint A6 (`polygonal_perimeter_trace`): the trace of the polygonal
drawing meets each vertex perimeter exactly in its ports. -/
theorem polygonal_perimeter_trace (v : V) :
    arcTrace D'' ∩ sphere (D.vertex v) (r v) = cutPorts D a b v := by
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    change dist x (D.vertex v) = r v at hr
    have xb := mem_closedBall.mpr hr.le
    have same {w} (h : x ∈ closedBall (D.vertex w) (r w)) : w = v := by
      by_contra ne
      exact disjoint_left.mp (C.separated w v ne) h xb
    rcases classify C hv hrange hext hx with ⟨w, rfl⟩ | ⟨e, hc⟩ | ⟨e, w, p, hp, hs⟩
    · have wv := same (mem_closedBall_self (C.positive w).le)
      subst wv
      simp at hr
      linarith [C.positive w]
    · exact (chain_in_square C hv hrange hext hc xb).1
    · have rad := portRadius' C hv hrange hext hp
      have wv := same ((convex_closedBall _ _).segment_subset
        (mem_closedBall_self (C.positive w).le) (mem_closedBall.mpr rad.le) hs)
      subst wv
      rw [segment_eq_image_lineMap] at hs
      obtain ⟨s, hs, rfl⟩ := hs
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs.1, dist_comm, rad] at hr
      have eq : s = 1 := by nlinarith [C.positive w]
      simp only [eq, AffineMap.lineMap_apply_one]
      exact ⟨e, hp⟩
  · rintro ⟨e, hp⟩
    refine ⟨Or.inr (mem_iUnion.mpr ⟨e, arm_subset_range C hv hrange hext hp
      (right_mem_segment ℝ _ _)⟩), ?_⟩
    exact portRadius' C hv hrange hext hp

/-- Blueprint E1 (`trace_in_open_square`): inside each open vertex square the
trace of the polygonal drawing is the centre plus the open radial arms. -/
theorem polygonal_trace_in_square (v : V) :
    arcTrace D'' ∩ ball (D.vertex v) (r v) =
      insert (D.vertex v) (gapWedge (D.vertex v) (cutPorts D a b v)) := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    have xb : x ∈ closedBall (D.vertex v) (r v) := ball_subset_closedBall hb
    have same {w} (h : x ∈ closedBall (D.vertex w) (r w)) : w = v := by
      by_contra ne
      exact disjoint_left.mp (C.separated w v ne) h xb
    rcases classify C hv hrange hext hx with ⟨w, rfl⟩ | ⟨e, hc⟩ | ⟨e, w, p, hp, hs⟩
    · have wv := same (mem_closedBall_self (C.positive w).le)
      subst wv
      exact Or.inl rfl
    · exfalso
      have := (chain_in_square C hv hrange hext hc xb).2
      rw [mem_ball, this] at hb
      exact lt_irrefl _ hb
    · have rad := portRadius' C hv hrange hext hp
      have wv := same ((convex_closedBall _ _).segment_subset
        (mem_closedBall_self (C.positive w).le) (mem_closedBall.mpr rad.le) hs)
      subst wv
      rw [segment_eq_image_lineMap] at hs
      obtain ⟨s, hs0, rfl⟩ := hs
      rw [mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs0.1, dist_comm, rad] at hb
      have slt : s < 1 := by nlinarith [C.positive w]
      rcases hs0.1.eq_or_lt with h0 | h0
      · subst h0
        exact Or.inl (by simp)
      · exact Or.inr ⟨(p, s), ⟨⟨e, hp⟩, h0, slt⟩, rfl⟩
  · rintro (rfl | ⟨⟨p, t⟩, ⟨⟨e, hp⟩, ht⟩, rfl⟩)
    · exact ⟨Or.inl ⟨v, hv ▸ rfl⟩, mem_ball_self (C.positive v)⟩
    · have ht' : (0 : ℝ) < t ∧ t < 1 := ht
      refine ⟨Or.inr (mem_iUnion.mpr ⟨e, arm_subset_range C hv hrange hext hp ?_⟩), ?_⟩
      · rw [segment_eq_image_lineMap]
        exact ⟨t, ⟨ht'.1.le, ht'.2.le⟩, rfl⟩
      · rw [mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht'.1, dist_comm,
          portRadius' C hv hrange hext hp]
        nlinarith [C.positive v]

/-- An open-arm point of the polygonal drawing lies on an edge exactly when that
edge has the arm's port at the arm's centre. -/
theorem polygonal_arm_mem_iff {v : V} {p : ℝ × ℝ} (hp : p ∈ cutPorts D a b v) (e : E)
    {y : ℝ × ℝ} (hy : y ∈ openSegment ℝ (D.vertex v) p) :
    y ∈ range (D''.edge e) ↔ IsPortAt D a b e v p := by
  obtain ⟨e₀, hp₀⟩ := hp
  have rad := portRadius' C hv hrange hext hp₀
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have dy : dist (AffineMap.lineMap (D.vertex v) p t) (D.vertex v) = t * r v := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht.1, dist_comm, rad]
  have yb : AffineMap.lineMap (D.vertex v) p t ∈ ball (D.vertex v) (r v) := by
    rw [mem_ball, dy]
    nlinarith [C.positive v, ht.1, ht.2]
  have yc : AffineMap.lineMap (D.vertex v) p t ≠ D.vertex v := by
    intro h
    rw [h, dist_self] at dy
    nlinarith [C.positive v, ht.1, ht.2]
  have yseg : AffineMap.lineMap (D.vertex v) p t ∈ segment ℝ (D.vertex v) p := by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  constructor
  · intro hin
    rw [hrange] at hin
    have xb := ball_subset_closedBall yb
    have same {w} (h : AffineMap.lineMap (D.vertex v) p t ∈ closedBall (D.vertex w) (r w)) :
        w = v := by
      by_contra ne
      exact disjoint_left.mp (C.separated w v ne) h xb
    have onArm {w q} (hq : IsPortAt D a b e w q)
        (hs : AffineMap.lineMap (D.vertex v) p t ∈ segment ℝ (D.vertex w) q) :
        IsPortAt D a b e v p := by
      have radq := portRadius' C hv hrange hext hq
      have wv := same ((convex_closedBall _ _).segment_subset
        (mem_closedBall_self (C.positive w).le) (mem_closedBall.mpr radq.le) hs)
      subst wv
      by_cases pq : p = q
      · subst pq
        exact hq
      · exfalso
        have := (C.radial_intersections ⟨e₀, hp₀⟩).2.1 q ⟨e, hq⟩ pq
        have mem : AffineMap.lineMap (D.vertex w) p t ∈
            segment ℝ (D.vertex w) p ∩ segment ℝ (D.vertex w) q := ⟨yseg, hs⟩
        rw [this] at mem
        exact yc mem
    rcases hin with (hs | hc) | hs
    · exact onArm (Or.inl ⟨rfl, rfl⟩) hs
    · exfalso
      have := (chain_in_square C hv hrange hext hc xb).2
      rw [mem_ball, this] at yb
      exact lt_irrefl _ yb
    · exact onArm (Or.inr ⟨rfl, rfl⟩) hs
  · intro h
    exact arm_subset_range C hv hrange hext h yseg

end

end FractionalPlanar.Recursion
