import FractionalPlanar.Recursion.BendSector

/-! # Open strips along a chain segment

Blueprint C2 (`segment strips`): the left and right strips along the segment
from `x` to `y`, over the longitudinal window `(μ, 1 - μ)` and of relative width
`ε`, written as intersections of open half-planes in the coordinates `dot` and
`cross` against the direction `y - x`. They are convex, lie strictly on one side
of the segment, accumulate at every interior window point of the segment, cover
a small ball around such a point together with the segment, and stay within
`ε‖y - x‖` of the segment. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- Blueprint C2 `Str^L μ ε`: the open strip on the left of the segment from `x` to
`y`, over the longitudinal window `(μ, 1 - μ)`, of relative width `ε`. -/
def leftStrip (x y : ℝ × ℝ) (μ ε : ℝ) : Set (ℝ × ℝ) :=
  {z | μ * dot (y - x) (y - x) < dot (y - x) (z - x) ∧
    dot (y - x) (z - x) < (1 - μ) * dot (y - x) (y - x) ∧
    0 < cross (y - x) (z - x) ∧ cross (y - x) (z - x) < ε * dot (y - x) (y - x)}

/-- Blueprint C2 `Str^R μ ε`: the open strip on the right of the segment. -/
def rightStrip (x y : ℝ × ℝ) (μ ε : ℝ) : Set (ℝ × ℝ) :=
  {z | μ * dot (y - x) (y - x) < dot (y - x) (z - x) ∧
    dot (y - x) (z - x) < (1 - μ) * dot (y - x) (y - x) ∧
    -(ε * dot (y - x) (y - x)) < cross (y - x) (z - x) ∧ cross (y - x) (z - x) < 0}

theorem dot_sub_right (w z x : ℝ × ℝ) : dot w (z - x) = dot w z - dot w x := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dot_add_right (w u v : ℝ × ℝ) : dot w (u + v) = dot w u + dot w v := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem cross_add_right (w u v : ℝ × ℝ) : cross w (u + v) = cross w u + cross w v := by
  simp only [cross, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_smul_right (w : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) : dot w (c • v) = c * dot w v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_self_eq (w : ℝ × ℝ) : dot w w = w.1 * w.1 + w.2 * w.2 := rfl

theorem dot_normal (w : ℝ × ℝ) : dot w (-w.2, w.1) = 0 := by
  simp only [dot]
  ring

theorem isLinearMap_dot (w : ℝ × ℝ) : IsLinearMap ℝ (dot w) :=
  ⟨fun a b => by simp only [dot, Prod.fst_add, Prod.snd_add]; ring,
   fun c a => by simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩

/-- Sup-norm bounds for the two bilinear forms. -/
theorem abs_dot_le (u v : ℝ × ℝ) : |dot u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  have h1 : |u.1| ≤ ‖u‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
  have h2 : |u.2| ≤ ‖u‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
  have k1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
  have k2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
  calc |dot u v| = |u.1 * v.1 + u.2 * v.2| := rfl
    _ ≤ |u.1 * v.1| + |u.2 * v.2| := abs_add_le _ _
    _ = |u.1| * |v.1| + |u.2| * |v.2| := by rw [abs_mul, abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by
        gcongr
    _ = 2 * ‖u‖ * ‖v‖ := by ring

theorem abs_cross_le (u v : ℝ × ℝ) : |cross u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  have h1 : |u.1| ≤ ‖u‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
  have h2 : |u.2| ≤ ‖u‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
  have k1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
  have k2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
  calc |cross u v| = |u.1 * v.2 - u.2 * v.1| := rfl
    _ ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
    _ = |u.1| * |v.2| + |u.2| * |v.1| := by rw [abs_mul, abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by
        gcongr
    _ = 2 * ‖u‖ * ‖v‖ := by ring

theorem norm_normal (w : ℝ × ℝ) : ‖((-w.2, w.1) : ℝ × ℝ)‖ = ‖w‖ := by
  rw [Prod.norm_def, Prod.norm_def, norm_neg, max_comm]

/-- Decomposition of a vector in the orthogonal frame `w, n` of a nonzero `w`. -/
theorem frame_decomposition {w : ℝ × ℝ} (hw : w ≠ 0) (v : ℝ × ℝ) :
    v = (dot w v / dot w w) • w + (cross w v / dot w w) • (-w.2, w.1) := by
  have hpos : 0 < dot w w := sq_sum_pos hw
  have hne : dot w w ≠ 0 := hpos.ne'
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
    simp only [dot, cross]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
    simp only [dot, cross]
    ring

theorem convex_leftStrip (x y : ℝ × ℝ) (μ ε : ℝ) : Convex ℝ (leftStrip x y μ ε) := by
  have e : leftStrip x y μ ε =
      ({z | μ * dot (y - x) (y - x) + dot (y - x) x < dot (y - x) z} ∩
        {z | dot (y - x) z < (1 - μ) * dot (y - x) (y - x) + dot (y - x) x}) ∩
      ({z | cross (y - x) x < cross (y - x) z} ∩
        {z | cross (y - x) z < ε * dot (y - x) (y - x) + cross (y - x) x}) := by
    ext z
    simp only [leftStrip, mem_setOf_eq, mem_inter_iff, dot_sub_right, cross_sub_right]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [e]
  exact ((convex_halfSpace_gt (isLinearMap_dot _) _).inter
    (convex_halfSpace_lt (isLinearMap_dot _) _)).inter
    ((convex_halfSpace_gt (isLinearMap_cross _) _).inter
    (convex_halfSpace_lt (isLinearMap_cross _) _))

theorem convex_rightStrip (x y : ℝ × ℝ) (μ ε : ℝ) : Convex ℝ (rightStrip x y μ ε) := by
  have e : rightStrip x y μ ε =
      ({z | μ * dot (y - x) (y - x) + dot (y - x) x < dot (y - x) z} ∩
        {z | dot (y - x) z < (1 - μ) * dot (y - x) (y - x) + dot (y - x) x}) ∩
      ({z | -(ε * dot (y - x) (y - x)) + cross (y - x) x < cross (y - x) z} ∩
        {z | cross (y - x) z < cross (y - x) x}) := by
    ext z
    simp only [rightStrip, mem_setOf_eq, mem_inter_iff, dot_sub_right, cross_sub_right]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [e]
  exact ((convex_halfSpace_gt (isLinearMap_dot _) _).inter
    (convex_halfSpace_lt (isLinearMap_dot _) _)).inter
    ((convex_halfSpace_gt (isLinearMap_cross _) _).inter
    (convex_halfSpace_lt (isLinearMap_cross _) _))

theorem leftStrip_subset_leftHalf (x y : ℝ × ℝ) (μ ε : ℝ) :
    leftStrip x y μ ε ⊆ leftHalf x (y - x) := fun _ h => h.2.2.1

theorem rightStrip_subset_rightHalf (x y : ℝ × ℝ) (μ ε : ℝ) :
    rightStrip x y μ ε ⊆ rightHalf x (y - x) := fun _ h => h.2.2.2

/-- Blueprint C2: strips are off the segment. -/
theorem leftStrip_disjoint_segment (x y : ℝ × ℝ) (μ ε : ℝ) :
    Disjoint (leftStrip x y μ ε) (segment ℝ x y) := by
  rw [disjoint_left]
  intro z hz hs
  obtain ⟨s, -, -, rfl⟩ := (mem_segment_right_iff x y z).1 hs
  have := hz.2.2.1
  simp only [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero] at this
  exact lt_irrefl _ this

theorem rightStrip_disjoint_segment (x y : ℝ × ℝ) (μ ε : ℝ) :
    Disjoint (rightStrip x y μ ε) (segment ℝ x y) := by
  rw [disjoint_left]
  intro z hz hs
  obtain ⟨s, -, -, rfl⟩ := (mem_segment_right_iff x y z).1 hs
  have := hz.2.2.2
  simp only [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero] at this
  exact lt_irrefl _ this

/-- Blueprint C2: every strip point is within `ε‖y - x‖` of an interior window point
of the segment. -/
theorem leftStrip_near_segment {x y : ℝ × ℝ} (hxy : x ≠ y) {μ ε : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ leftStrip x y μ ε) :
    ∃ t ∈ Ioo μ (1 - μ), dist z (x + t • (y - x)) < ε * ‖y - x‖ := by
  set w := y - x with hw
  have wne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hpos : 0 < dot w w := sq_sum_pos wne
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [← hw] at h1 h2 h3 h4
  refine ⟨dot w (z - x) / dot w w, ⟨by rw [lt_div_iff₀ hpos]; linarith,
    by rw [div_lt_iff₀ hpos]; linarith⟩, ?_⟩
  have dec := frame_decomposition wne (z - x)
  have e : z - (x + (dot w (z - x) / dot w w) • w) = (cross w (z - x) / dot w w) • (-w.2, w.1) := by
    generalize dot w (z - x) / dot w w = α at dec ⊢
    generalize cross w (z - x) / dot w w = β at dec ⊢
    rw [show z - (x + α • w) = (z - x) - α • w by abel, dec]
    abel
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, norm_normal, abs_div, abs_of_pos hpos,
    abs_of_pos h3, div_mul_eq_mul_div, div_lt_iff₀ hpos]
  have := norm_pos_iff.mpr wne
  nlinarith

theorem rightStrip_near_segment {x y : ℝ × ℝ} (hxy : x ≠ y) {μ ε : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ rightStrip x y μ ε) :
    ∃ t ∈ Ioo μ (1 - μ), dist z (x + t • (y - x)) < ε * ‖y - x‖ := by
  set w := y - x with hw
  have wne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hpos : 0 < dot w w := sq_sum_pos wne
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [← hw] at h1 h2 h3 h4
  refine ⟨dot w (z - x) / dot w w, ⟨by rw [lt_div_iff₀ hpos]; linarith,
    by rw [div_lt_iff₀ hpos]; linarith⟩, ?_⟩
  have dec := frame_decomposition wne (z - x)
  have e : z - (x + (dot w (z - x) / dot w w) • w) = (cross w (z - x) / dot w w) • (-w.2, w.1) := by
    generalize dot w (z - x) / dot w w = α at dec ⊢
    generalize cross w (z - x) / dot w w = β at dec ⊢
    rw [show z - (x + α • w) = (z - x) - α • w by abel, dec]
    abel
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, norm_normal, abs_div, abs_of_pos hpos,
    abs_of_neg h4, div_mul_eq_mul_div, div_lt_iff₀ hpos]
  have := norm_pos_iff.mpr wne
  nlinarith

/-- Blueprint C2/C4(iii): an interior window point of the segment lies in the closure
of both strips, and a small ball around it is covered by the two strips and the
segment. -/
theorem segment_point_strips {x y : ℝ × ℝ} (hxy : x ≠ y) {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Ioo μ (1 - μ)) :
    x + t • (y - x) ∈ closure (leftStrip x y μ ε) ∧
    x + t • (y - x) ∈ closure (rightStrip x y μ ε) ∧
    ∃ ρ > 0, ball (x + t • (y - x)) ρ ⊆ leftStrip x y μ ε ∪ rightStrip x y μ ε ∪ segment ℝ x y := by
  set w := y - x with hw
  set z := x + t • w with hz
  have wne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hpos : 0 < dot w w := sq_sum_pos wne
  have wnorm : 0 < ‖w‖ := norm_pos_iff.mpr wne
  have zsub : z - x = t • w := by rw [hz]; abel
  -- steps along the normal
  have stepDot (s : ℝ) : dot w (z + s • (-w.2, w.1) - x) = t * dot w w := by
    rw [add_sub_right_comm, dot_add_right, zsub, dot_smul_right, dot_smul_right, dot_normal]
    ring
  have stepCross (s : ℝ) : cross w (z + s • (-w.2, w.1) - x) = s * dot w w := by
    rw [add_sub_right_comm, cross_add_right, zsub, cross_smul_right, cross_self,
      cross_smul_right, cross_normal, dot_self_eq]
    ring
  have inL (s : ℝ) (hs0 : 0 < s) (hs1 : s < ε) : z + s • (-w.2, w.1) ∈ leftStrip x y μ ε := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [← hw, stepDot, stepCross]
    · nlinarith [ht.1]
    · nlinarith [ht.2]
    · positivity
    · nlinarith
  have inR (s : ℝ) (hs0 : s < 0) (hs1 : -ε < s) : z + s • (-w.2, w.1) ∈ rightStrip x y μ ε := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [← hw, stepDot, stepCross]
    · nlinarith [ht.1]
    · nlinarith [ht.2]
    · nlinarith
    · nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨s, hs, hb⟩ := base_add_smul_mem_ball z (-w.2, w.1) (lt_min hδ (mul_pos hε wnorm))
    have hb' := hb
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, norm_normal] at hb'
    have hsε : s < ε := by
      have := lt_of_lt_of_le hb' (min_le_right _ _)
      exact lt_of_mul_lt_mul_right this wnorm.le
    refine ⟨_, inL s hs hsε, ?_⟩
    rw [dist_comm]
    exact ball_subset_ball (min_le_left _ _) hb
  · rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨s, hs, hb⟩ := base_add_smul_mem_ball z (-(-w.2, w.1)) (lt_min hδ (mul_pos hε wnorm))
    rw [smul_neg, ← neg_smul] at hb
    have hb' := hb
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hs, norm_normal] at hb'
    have hsε : s < ε := by
      have := lt_of_lt_of_le hb' (min_le_right _ _)
      exact lt_of_mul_lt_mul_right this wnorm.le
    refine ⟨_, inR (-s) (by linarith) (by linarith), ?_⟩
    rw [dist_comm]
    exact ball_subset_ball (min_le_left _ _) hb
  · -- the covering ball
    set m := min (min (t - μ) (1 - μ - t)) ε with hm
    have mpos : 0 < m := lt_min (lt_min (by linarith [ht.1]) (by linarith [ht.2])) hε
    refine ⟨m * dot w w / (2 * ‖w‖), by positivity, ?_⟩
    intro z' hz'
    rw [mem_ball, dist_eq_norm] at hz'
    have bd : 2 * ‖w‖ * ‖z' - z‖ < m * dot w w := by
      rw [lt_div_iff₀ (by positivity)] at hz'
      linarith
    have hdot : dot w (z' - x) = t * dot w w + dot w (z' - z) := by
      rw [show z' - x = (z' - z) + (z - x) by abel, dot_add_right, zsub, dot_smul_right]
      ring
    have hcross : cross w (z' - x) = cross w (z' - z) := by
      rw [show z' - x = (z' - z) + (z - x) by abel, cross_add_right, zsub, cross_smul_right,
        cross_self, mul_zero, add_zero]
    have ad := abs_dot_le w (z' - z)
    have ac := abs_cross_le w (z' - z)
    rw [abs_le] at ad ac
    have m1 : m ≤ t - μ := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : m ≤ 1 - μ - t := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : m ≤ ε := min_le_right _ _
    have d1 : μ * dot w w < dot w (z' - x) := by rw [hdot]; nlinarith
    have d2 : dot w (z' - x) < (1 - μ) * dot w w := by rw [hdot]; nlinarith
    rcases lt_trichotomy 0 (cross w (z' - x)) with hc | hc | hc
    · exact Or.inl (Or.inl ⟨d1, d2, hc, by rw [hcross]; nlinarith⟩)
    · right
      obtain ⟨c, hc'⟩ := exists_smul_of_cross_eq_zero wne hc.symm
      refine (mem_segment_right_iff x y z').2 ⟨c, ?_, ?_, ?_⟩
      · rw [hc', dot_smul_right] at d1
        have := lt_of_mul_lt_mul_right d1 hpos.le
        linarith
      · rw [hc', dot_smul_right] at d2
        have := lt_of_mul_lt_mul_right d2 hpos.le
        linarith
      · rw [← hw, ← hc']
        abel
    · exact Or.inl (Or.inr ⟨d1, d2, by rw [hcross]; nlinarith, hc⟩)

end FractionalPlanar.Recursion
