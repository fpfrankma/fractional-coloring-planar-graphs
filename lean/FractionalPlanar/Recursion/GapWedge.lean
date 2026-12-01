import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! The open radial wedge over a nonempty preconnected set is preconnected, accumulates at the centre and each mark, and contains the open ray segment to each mark. -/

namespace FractionalPlanar.Recursion
open Set

/-- The open radial segments from the centre to a set of perimeter points. -/
def gapWedge (c : ℝ × ℝ) (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun z : (ℝ × ℝ) × ℝ => AffineMap.lineMap c z.1 z.2) '' (A ×ˢ Ioo 0 1)

/-- “For A a gap arc: preconnected ... c ∈ closure W.” Every prescribed
perimeter mark also belongs to the closure, and its whole open radial
segment belongs to the wedge. This part requires only a nonempty
preconnected set of marks. -/
theorem gapWedge_geometry (c : ℝ × ℝ) {A : Set (ℝ × ℝ)}
    (hne : A.Nonempty) (hA : IsPreconnected A) :
    IsPreconnected (gapWedge c A) ∧ c ∈ closure (gapWedge c A) ∧
      ∀ m ∈ A, openSegment ℝ c m ⊆ gapWedge c A ∧ m ∈ closure (gapWedge c A) := by
  have ray (m : ℝ × ℝ) (hm : m ∈ A) : openSegment ℝ c m ⊆ gapWedge c A := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(m,t), ⟨hm, ht⟩, rfl⟩
  obtain ⟨m,hm⟩ := hne
  refine ⟨(hA.prod isPreconnected_Ioo).image _ ?_,
    closure_mono (ray m hm) (segment_subset_closure_openSegment (left_mem_segment ℝ c m)), ?_⟩
  · simp only [AffineMap.lineMap_apply]
    fun_prop
  · intro n hn
    exact ⟨ray n hn, closure_mono (ray n hn)
      (segment_subset_closure_openSegment (right_mem_segment ℝ c n))⟩

end FractionalPlanar.Recursion
