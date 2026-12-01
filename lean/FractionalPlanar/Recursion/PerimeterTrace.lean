import FractionalPlanar.Recursion.StraightenedDrawing

/-! # Perimeter intersection of a straightened drawing -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- The entire drawing includes isolated vertices. -/
def arcTrace {V E : Type*} {ends : E → V × V} (D : PlanarArcDrawing ends) :=
  range D.vertex ∪ ⋃ e, range (D.edge e)

variable {V E : Type*} {ends : E → V × V} {D : PlanarArcDrawing ends} {r a b}
    (C : SquareCuts D r a b)

include C in
/-- "Connect perimeter successor steps ... to complementary components of the
straightened drawing." The full trace cuts each perimeter exactly at its ports. -/
theorem SquareCuts.exists_perimeter_trace :
    ∃ D' : PlanarArcDrawing ends, D'.vertex = D.vertex ∧
      (∀ e, range (D'.edge e) =
        (segment ℝ (D.vertex (ends e).1) (D.edge e (a e)) ∪ D.edge e '' Icc (a e) (b e))
        ∪ segment ℝ (D.vertex (ends e).2) (D.edge e (b e))) ∧
      ∀ v, arcTrace D' ∩ sphere (D.vertex v) (r v) = cutPorts D a b v := by
  obtain ⟨D', hv, he⟩ := C.exists_straightenedDrawing
  refine ⟨D', hv, he, fun v => ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    change dist x (D.vertex v) = r v at hr
    have xb := mem_closedBall.mpr hr.le
    have same {w} (h : x ∈ closedBall (D.vertex w) (r w)) : w = v := by
      by_contra ne
      exact disjoint_left.mp (C.separated w v ne) h xb
    have arm {w p} (hp : p ∈ cutPorts D a b w) (rad : dist p (D.vertex w) = r w)
        (hs : x ∈ segment ℝ (D.vertex w) p) : x ∈ cutPorts D a b v := by
      have wv := same ((convex_closedBall _ _).segment_subset
        (mem_closedBall_self (C.positive w).le) (mem_closedBall.mpr rad.le) hs)
      subst w
      rw [segment_eq_image_lineMap] at hs
      obtain ⟨s, hs, rfl⟩ := hs
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs.1, dist_comm, rad] at hr
      have eq : s = 1 := by nlinarith [C.positive v]
      simpa [eq] using hp
    rcases hx with ⟨w, hw⟩ | hx
    · rw [hv] at hw
      subst x
      have wv := same (mem_closedBall_self (C.positive w).le)
      subst w
      simp [dist_self] at hr
      linarith [C.positive v]
    · obtain ⟨e, hx⟩ := mem_iUnion.mp hx
      rw [he] at hx
      rcases hx with (hs | hc) | ht
      · exact arm ⟨e, Or.inl ⟨rfl,rfl⟩⟩ (C.source e) hs
      · exact C.retained_inter_square v ▸ ⟨mem_iUnion.mpr ⟨e,hc⟩, xb⟩
      · exact arm ⟨e, Or.inr ⟨rfl,rfl⟩⟩ (C.target e) ht
  · rintro ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨Or.inr (mem_iUnion.mpr ⟨e, (he e).symm ▸ Or.inl (Or.inl (right_mem_segment ..))⟩),
        C.source e⟩
    · exact ⟨Or.inr (mem_iUnion.mpr ⟨e, (he e).symm ▸ Or.inr (right_mem_segment ..)⟩),
        C.target e⟩

end FractionalPlanar.Recursion
