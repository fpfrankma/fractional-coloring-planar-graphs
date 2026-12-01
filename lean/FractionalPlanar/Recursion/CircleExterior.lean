import FractionalPlanar.Recursion.CirclePlacement
import Mathlib.Analysis.Complex.Convex

/-! Radial access to one unbounded complementary component of a trace in the unit disk. -/

namespace FractionalPlanar.Recursion

open Set Filter
open scoped Topology

/-- “Place the resulting order on the unit circle and draw chords.” Every such chord lies
in the closed unit disk. -/
theorem circle_chord_subset_disk (a b : ℝ) :
    segment ℝ (circlePoint a) (circlePoint b) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro z hz
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    _ ≤ ‖u • circlePoint a‖ + ‖v • circlePoint b‖ := norm_add_le _ _
    _ = 1 := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv,
        (circle_placement a).1, (circle_placement b).1] using huv

private theorem unit_sphere_pathConnected : IsPathConnected (Metric.sphere (0 : ℂ) 1) := by
  let f : ℂˣ → ℂ := fun u => ‖(u : ℂ)‖⁻¹ • (u : ℂ)
  have hf : Continuous f :=
    (Units.continuous_val.norm.inv₀ (fun u => norm_ne_zero_iff.mpr u.ne_zero)).smul
      Units.continuous_val
  have h : range f = Metric.sphere (0 : ℂ) 1 := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      have hn : 0 < ‖(u : ℂ)‖ := norm_pos_iff.mpr u.ne_zero
      simp [f, hn.ne']
    · intro hp
      have hn : ‖p‖ = 1 := by simpa using hp
      have hne : p ≠ 0 := by intro he; simp [he] at hn
      refine ⟨Units.mk0 p hne, ?_⟩
      simp [f, hn]
  rw [← h]
  exact isPathConnected_range hf

private theorem exterior_pathConnected : IsPathConnected {z : ℂ | 1 < ‖z‖} := by
  have hs := unit_sphere_pathConnected
  have hp := (convex_Ioi (1 : ℝ)).isPathConnected ⟨2, by norm_num⟩
  let f : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have image_eq :
      f '' (Ioi (1 : ℝ) ×ˢ Metric.sphere (0 : ℂ) 1) = {z : ℂ | 1 < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨r, p⟩, ⟨hr, hp⟩, rfl⟩
      have hr' : 1 < r := hr
      have hp' : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
      simpa [f, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r), hp'] using hr'
    · intro hz
      change 1 < ‖z‖ at hz
      have hn : 0 < ‖z‖ := by linarith
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, ?_⟩, ?_⟩
      · simp [hn.ne']
      · simp [f, hn.ne']
  rw [← image_eq]
  exact (hp.prod hs).image hf

/-- “All these rays therefore belong to the same unbounded complementary component,
and every vertex is on its boundary.” For any drawing contained in the closed unit disk
the component is the one containing the real point 2. Every unit point of the drawing
is on its frontier, and its open radial ray belongs to the component. -/
theorem circle_rays_same_exterior {drawing : Set ℂ}
    (hd : drawing ⊆ Metric.closedBall 0 1) :
    let exterior := connectedComponentIn drawingᶜ (2 : ℂ)
    ¬ Bornology.IsBounded exterior ∧
      ∀ p ∈ drawing, ‖p‖ = 1 →
        (∀ s : ℝ, 0 < s → (1 + s) • p ∈ exterior) ∧ p ∈ frontier exterior := by
  let E := {z : ℂ | 1 < ‖z‖}
  let exterior := connectedComponentIn drawingᶜ (2 : ℂ)
  have hsub : E ⊆ exterior := by
    apply exterior_pathConnected.isConnected.isPreconnected.subset_connectedComponentIn
    · change 1 < ‖(2 : ℂ)‖
      norm_num
    · intro z hz hz'
      exact (not_le_of_gt hz) (by simpa [Metric.mem_closedBall, dist_zero_right] using hd hz')
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp h
    let t := max 2 (r + 1)
    have ht : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hnorm : ‖(t : ℂ)‖ = t := by simp [Complex.norm_real, abs_of_pos ht]
    have he : (t : ℂ) ∈ E := by
      change 1 < ‖(t : ℂ)‖
      rw [hnorm]
      exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hle : ‖(t : ℂ)‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hr (hsub he)
    rw [hnorm] at hle
    linarith [le_max_right 2 (r + 1)]
  · intro p hp hn
    have ray (s : ℝ) (hs : 0 < s) : (1 + s) • p ∈ exterior := by
      apply hsub
      change 1 < ‖(1 + s : ℝ) • p‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn, mul_one]
      linarith
    refine ⟨ray, ?_⟩
    have hc : Continuous (fun s : ℝ => (1 + s) • p) :=
      (continuous_const.add continuous_id).smul continuous_const
    have ht : Tendsto (fun s : ℝ => (1 + s) • p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using hh
    have hm : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (1 + s) • p ∈ exterior :=
      Filter.mem_of_superset self_mem_nhdsWithin fun s hs => ray s hs
    refine ⟨mem_closure_of_tendsto ht hm, ?_⟩
    exact fun hi => connectedComponentIn_subset _ _ (interior_subset hi) hp

end FractionalPlanar.Recursion
