import FractionalPlanar.Recursion.FinitePlacement

/-! # Determinant certificates for segment separation -/

namespace FractionalPlanar.Recursion

open Set

/-- Signed determinant of the two displacements from the first point. -/
def orient {R : Type*} [Ring R] (p q z : R × R) : R :=
  (q.1 - p.1) * (z.2 - p.2) - (q.2 - p.2) * (z.1 - p.1)

private theorem orient_param (p q r s : Point) (t : ℝ) :
    orient p q ((1-t) • r + t • s) = (1-t) * orient p q r + t * orient p q s := by
  unfold orient
  change (_ - _) * ((1-t)*r.2 + t*s.2 - _) -
    (_ - _) * ((1-t)*r.1 + t*s.1 - _) = _
  ring

-- “Strict convexity excludes foreign vertices on chords.” A nonzero determinant
-- certifies avoidance by the line of the chord.
theorem orient_zero_of_mem {p q z : Point} (hz : z ∈ segment ℝ p q) :
    orient p q z = 0 := by
  rw [segment_eq_image] at hz
  obtain ⟨t, _, rfl⟩ := hz
  rw [orient_param]
  simp [orient, mul_comm]

-- “This proves disjointness of edge interiors.” Strict separation by the
-- first segment's supporting line certifies disjoint closed segments.
theorem disjoint_of_orient_sign {p q r s : Point}
    (h : 0 < orient p q r * orient p q s) :
    Disjoint (segment ℝ p q) (segment ℝ r s) := by
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  have hzero := orient_zero_of_mem hz
  rw [segment_eq_image] at hw
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hw
  rw [orient_param] at hzero
  rcases (mul_pos_iff.mp h) with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;>
    rcases eq_or_lt_of_le ht with rfl | ht
  · exact hr.ne' (by simpa using hzero)
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hr.le)
      (mul_pos ht hs)).ne' hzero
  · exact hr.ne (by simpa using hzero)
  · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ht') hr.le) (mul_neg_of_pos_of_neg ht hs)).ne hzero

-- “These slopes strictly decrease with k, so the eight spokes intersect
-- only at x.” A nonzero determinant certifies intersection only at the common end.
theorem proper_of_shared_orient {p q r s x y z : Point}
    (hp : BaseFrom p q x y) (hr : BaseFrom r s x z)
    (h : orient x y z ≠ 0) : ProperBasePair p q r s := by
  refine Or.inr ⟨x, y, z, hp, hr, ?_, ?_, ?_⟩
  · rintro rfl
    simp [orient] at h
  · rintro rfl
    simp [orient] at h
  · rintro u ⟨hu, hv⟩
    have hz := orient_zero_of_mem hu
    rw [segment_eq_image] at hv
    obtain ⟨t, _, rfl⟩ := hv
    rw [orient_param] at hz
    have hx : orient x y x = 0 := by simp [orient]
    rw [hx, mul_zero, zero_add] at hz
    have ht := (mul_eq_zero.mp hz).resolve_right h
    simp [ht]

end FractionalPlanar.Recursion
