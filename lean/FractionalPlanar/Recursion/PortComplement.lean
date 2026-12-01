import FractionalPlanar.Recursion.GraphDartPortOrder

namespace FractionalPlanar.Recursion
open Set Metric

/-- “Begin relating the walks to the embedding complement using the chosen ports.”
Inside a closed vertex square the union of the retained subarcs meets precisely
the ports. Original discarded arc tails can still enter a perimeter gap. -/
theorem SquareCuts.retained_inter_square {V E : Type*} {ends : E → V × V}
    {D : PlanarArcDrawing ends} {r a b} (C : SquareCuts D r a b) (v : V) :
    (⋃ e, D.edge e '' Icc (a e) (b e)) ∩ closedBall (D.vertex v) (r v) =
      cutPorts D a b v := by
  ext p
  constructor
  · rintro ⟨hm,hv⟩
    obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp hm
    have endpoint (w : V) (hw : D.edge e t ∈ closedBall (D.vertex w) (r w)) : w = v := by
      by_contra ne
      exact Set.disjoint_left.mp (C.separated w v ne) hw hv
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact ⟨e, Or.inl ⟨endpoint _ (mem_closedBall.mpr (C.source e).le), rfl⟩⟩
    rcases ht.2.eq_or_lt with h' | h'
    · subst t
      exact ⟨e, Or.inr ⟨endpoint _ (mem_closedBall.mpr (C.target e).le), rfl⟩⟩
    exact (C.outside e v t ⟨h,h'⟩ hv).elim
  · rintro ⟨e,⟨hs,rfl⟩ | ⟨hs,rfl⟩⟩
    · exact ⟨mem_iUnion.mpr ⟨e,a e,⟨le_rfl,(C.internal e).2.1.le⟩,rfl⟩,
        hs ▸ mem_closedBall.mpr (C.source e).le⟩
    · exact ⟨mem_iUnion.mpr ⟨e,b e,⟨(C.internal e).2.1.le,le_rfl⟩,rfl⟩,
        hs ▸ mem_closedBall.mpr (C.target e).le⟩

end FractionalPlanar.Recursion
