import FractionalPlanar.Recursion.PortComplement
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex

namespace FractionalPlanar.Recursion
open Set Metric AffineMap

private theorem radial_dist (c p : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    dist (lineMap c p s) c = s * dist p c := by
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs, dist_comm c p]

private theorem port_radius {V E : Type*} {ends : E → V × V}
    {D : PlanarArcDrawing ends} {r a b} (C : SquareCuts D r a b)
    {v p} (hp : p ∈ cutPorts D a b v) : dist p (D.vertex v) = r v := by
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hp
  · exact C.source e
  · exact C.target e

/-- “Replace the discarded tails with straight segments from each vertex to its
chosen ports.” A replacement segment meets the entire retained drawing exactly
at its port. Two replacement segments meet exactly at their common vertex if
their ports there differ, and are disjoint if their vertices differ. -/
theorem SquareCuts.radial_intersections {V E : Type*} {ends : E → V × V}
    {D : PlanarArcDrawing ends} {r a b} (C : SquareCuts D r a b)
    {v p} (hp : p ∈ cutPorts D a b v) :
    let S := fun (w : V) (q : ℝ × ℝ) => segment ℝ (D.vertex w) q
    (S v p ∩ (⋃ e, D.edge e '' Icc (a e) (b e)) = {p}) ∧
    (∀ q ∈ cutPorts D a b v, p ≠ q → S v p ∩ S v q = {D.vertex v}) ∧
    ∀ w, v ≠ w → ∀ q ∈ cutPorts D a b w, Disjoint (S v p) (S w q) := by
  dsimp only
  have inside {w q} (hq : q ∈ cutPorts D a b w) :
      segment ℝ (D.vertex w) q ⊆ closedBall (D.vertex w) (r w) :=
    (convex_closedBall _ _).segment_subset (mem_closedBall_self (C.positive w).le)
      (mem_closedBall.mpr (port_radius C hq).le)
  refine ⟨?_, ?_, fun w h q hq => (C.separated v w h).mono (inside hp) (inside hq)⟩
  · apply Subset.antisymm
    · rintro x ⟨hx, hy⟩
      have hz : x ∈ cutPorts D a b v := C.retained_inter_square v ▸ ⟨hy, inside hp hx⟩
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have h := port_radius C hz
      rw [radial_dist _ _ hs.1, port_radius C hp] at h
      have : s = 1 := by nlinarith [C.positive v]
      simp [this]
    · apply singleton_subset_iff.mpr
      exact ⟨right_mem_segment .., ((C.retained_inter_square v).symm ▸ hp :
        p ∈ (⋃ e, D.edge e '' Icc (a e) (b e)) ∩ closedBall (D.vertex v) (r v)).1⟩
  · intro q hq ne
    apply Subset.antisymm
    · rintro x ⟨hx, hy⟩
      rw [segment_eq_image_lineMap] at hx hy
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨t, ht, eq⟩ := hy
      have h := congrArg (fun z => dist z (D.vertex v)) eq
      change dist _ _ = dist _ _ at h
      rw [radial_dist _ _ ht.1, radial_dist _ _ hs.1, port_radius C hq, port_radius C hp] at h
      have ts : t = s := by nlinarith [C.positive v]
      subst t
      by_cases h0 : s = 0
      · simp [h0]
      · exfalso
        apply ne
        rw [lineMap_apply_module', lineMap_apply_module'] at eq
        exact (sub_left_inj.mp ((smul_right_injective _ h0) (add_right_cancel eq))).symm
    · exact singleton_subset_iff.mpr ⟨left_mem_segment .., left_mem_segment ..⟩

end FractionalPlanar.Recursion
