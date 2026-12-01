import FractionalPlanar.Recursion.GapWedge

/-! For a subset of a positive-radius square perimeter, its open radial wedge consists exactly of punctured open-square points whose radial projections lie in the subset. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- Radial projection from the punctured square onto its perimeter. -/
noncomputable def projectToSquare (c : ℝ × ℝ) (r : ℝ) (x : ℝ × ℝ) :=
  c + (r / ‖x-c‖) • (x-c)

/-- “A point off the arms projects radially to a nonport perimeter point.”
For every perimeter subset, the wedge is exactly the points of the
punctured open square whose radial projections belong to that subset. -/
theorem mem_gapWedge_iff (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    {A : Set (ℝ × ℝ)} (hA : A ⊆ sphere c r) (x : ℝ × ℝ) :
    x ∈ gapWedge c A ↔ x ≠ c ∧ x ∈ ball c r ∧ projectToSquare c r x ∈ A := by
  constructor
  · rintro ⟨⟨m,t⟩, ⟨hm,ht⟩, rfl⟩
    change 0 < t ∧ t < 1 at ht
    have hd : ‖m-c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hA hm
    have diff : AffineMap.lineMap c m t - c = t • (m-c) := by
      rw [AffineMap.lineMap_apply_module']
      abel
    have radius : ‖AffineMap.lineMap c m t - c‖ = t*r := by
      rw [diff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hd]
    refine ⟨fun h => ?_, ?_, ?_⟩
    · change AffineMap.lineMap c m t = c at h
      rw [h, sub_self, norm_zero] at radius
      linarith [mul_pos ht.1 hr]
    · rw [mem_ball, dist_eq_norm, radius]
      nlinarith [mul_pos (sub_pos.mpr ht.2) hr]
    · change c + (r / ‖AffineMap.lineMap c m t - c‖) • (AffineMap.lineMap c m t - c) ∈ A
      rw [radius, diff, smul_smul,
        show r / (t*r) * t = 1 by field_simp [hr.ne',ht.1.ne'], one_smul, add_sub_cancel]
      exact hm
  · rintro ⟨hne,hx,hm⟩
    have hd : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [mem_ball, dist_eq_norm] at hx
    refine ⟨(projectToSquare c r x, ‖x-c‖ / r), ⟨hm, div_pos hd hr,
      (div_lt_one hr).mpr hx⟩, ?_⟩
    change AffineMap.lineMap c (projectToSquare c r x) (‖x-c‖ / r) = x
    simp [AffineMap.lineMap_apply_module', projectToSquare, smul_smul,
      show ‖x-c‖ / r * (r / ‖x-c‖) = 1 by field_simp [hd.ne',hr.ne']]

end FractionalPlanar.Recursion
