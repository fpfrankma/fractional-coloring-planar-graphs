import FractionalPlanar.Recursion.SegmentStrip

/-! # Approaching a bend sector from the adjacent segments

Blueprint C3 (overlaps) and the near-bend part of C4(iii): a point of the
outgoing or incoming segment close to a bend, displaced slightly to the right
(left), lies in the right (left) sector of the bend. The same displaced point
lies in the right (left) strip of that segment when its parameter is in the
strip window, which gives the strip–sector overlaps, and letting the
displacement tend to zero puts near-bend segment points in the closures of the
sectors. The module also records sufficient conditions for sector membership
and the reversal identity between left and right sectors. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- Sufficient condition for the right sector: the point is near the bend, right of
the outgoing direction, and right of the incoming direction unless the bend turns
strictly left. -/
theorem mem_rightSector_of {p x q z : ℝ × ℝ} {ε : ℝ} (hz : z ∈ ball x ε)
    (hw : z ∈ rightHalf x (q - x))
    (hu : cross (x - p) (q - x) ≤ 0 → z ∈ rightHalf x (x - p)) : z ∈ rightSector p x q ε := by
  unfold rightSector
  refine ⟨hz, ?_⟩
  split_ifs with h1 h2
  · exact Or.inr hw
  · exact ⟨hu h2.le, hw⟩
  · exact hu (not_lt.mp h1)

/-- Sufficient condition for the right sector: the point is near the bend, right of
the incoming direction, and right of the outgoing direction if the bend turns
strictly right. -/
theorem mem_rightSector_of' {p x q z : ℝ × ℝ} {ε : ℝ} (hz : z ∈ ball x ε)
    (hu : z ∈ rightHalf x (x - p))
    (hw : cross (x - p) (q - x) < 0 → z ∈ rightHalf x (q - x)) : z ∈ rightSector p x q ε := by
  unfold rightSector
  refine ⟨hz, ?_⟩
  split_ifs with h1 h2
  · exact Or.inl hu
  · exact ⟨hu, hw h2⟩
  · exact hu

/-- Sufficient condition for the left sector, mirror of `mem_rightSector_of`. -/
theorem mem_leftSector_of {p x q z : ℝ × ℝ} {ε : ℝ} (hz : z ∈ ball x ε)
    (hw : z ∈ leftHalf x (q - x))
    (hu : 0 ≤ cross (x - p) (q - x) → z ∈ leftHalf x (x - p)) : z ∈ leftSector p x q ε := by
  unfold leftSector
  refine ⟨hz, ?_⟩
  split_ifs with h1 h2
  · exact ⟨hu h1.le, hw⟩
  · exact Or.inr hw
  · exact hu (not_lt.mp h2)

/-- Sufficient condition for the left sector, mirror of `mem_rightSector_of'`. -/
theorem mem_leftSector_of' {p x q z : ℝ × ℝ} {ε : ℝ} (hz : z ∈ ball x ε)
    (hu : z ∈ leftHalf x (x - p))
    (hw : 0 < cross (x - p) (q - x) → z ∈ leftHalf x (q - x)) : z ∈ leftSector p x q ε := by
  unfold leftSector
  refine ⟨hz, ?_⟩
  split_ifs with h1 h2
  · exact ⟨hu, hw h1⟩
  · exact Or.inl hu
  · exact hu

theorem cross_reverse (p x q : ℝ × ℝ) : cross (x - q) (p - x) = -cross (x - p) (q - x) := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem dot_reverse (p x q : ℝ × ℝ) : dot (x - q) (p - x) = dot (x - p) (q - x) := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

theorem dot_comm (u v : ℝ × ℝ) : dot u v = dot v u := by
  simp only [dot]; ring

theorem cross_smul_left (c : ℝ) (u v : ℝ × ℝ) : cross (c • u) v = c * cross u v := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem leftHalf_neg (x w : ℝ × ℝ) : leftHalf x (-w) = rightHalf x w := by
  ext z
  simp only [leftHalf, rightHalf, mem_setOf_eq]
  rw [show cross (-w) (z - x) = -cross w (z - x) by
    simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring]
  exact neg_pos

/-- Reversal: the right sector of a bend traversed one way is the left sector of
the same bend traversed the other way (no fold-back). -/
theorem rightSector_eq_leftSector_reverse (p x q : ℝ × ℝ) (ε : ℝ)
    (nofold : cross (x - p) (q - x) ≠ 0 ∨ 0 < dot (x - p) (q - x)) :
    rightSector p x q ε = leftSector q x p ε := by
  have hL1 : leftHalf x (x - q) = rightHalf x (q - x) := by
    rw [← leftHalf_neg, neg_sub]
  have hL2 : leftHalf x (p - x) = rightHalf x (x - p) := by
    rw [← leftHalf_neg, neg_sub]
  unfold rightSector leftSector
  rw [cross_reverse p x q, hL1, hL2]
  rcases lt_trichotomy 0 (cross (x - p) (q - x)) with h | h | h
  · rw [if_pos h, if_neg (by linarith), if_pos (by linarith), union_comm]
  · rw [if_neg (by rw [← h]; exact lt_irrefl 0), if_neg (by rw [← h]; exact lt_irrefl 0),
      if_neg (by rw [← h, neg_zero]; exact lt_irrefl 0),
      if_neg (by rw [← h, neg_zero]; exact lt_irrefl 0)]
    have hdot : 0 < dot (x - p) (q - x) := nofold.resolve_left (fun h' => h' h.symm)
    have une : x - p ≠ 0 := by
      intro h0
      rw [h0] at hdot
      simp [dot] at hdot
    obtain ⟨c, hc'⟩ := exists_smul_of_cross_eq_zero une h.symm
    have cpos : 0 < c := by
      rw [hc', dot_smul_self] at hdot
      exact pos_of_mul_pos_left hdot (sq_sum_pos une).le
    congr 1
    ext z
    simp only [rightHalf, mem_setOf_eq]
    rw [hc', cross_smul_left]
    constructor
    · intro hz; exact mul_neg_of_pos_of_neg cpos hz
    · intro hz; exact neg_of_mul_neg_right hz cpos.le
  · rw [if_neg (not_lt.mpr h.le), if_pos h, if_pos (by linarith),
      inter_comm (rightHalf x (x - p)) (rightHalf x (q - x))]

theorem leftSector_eq_rightSector_reverse (p x q : ℝ × ℝ) (ε : ℝ)
    (nofold : cross (x - p) (q - x) ≠ 0 ∨ 0 < dot (x - p) (q - x)) :
    leftSector p x q ε = rightSector q x p ε := by
  have nofold' : cross (x - q) (p - x) ≠ 0 ∨ 0 < dot (x - q) (p - x) := by
    rw [cross_reverse, dot_reverse, neg_ne_zero]
    exact nofold
  rw [rightSector_eq_leftSector_reverse q x p ε nofold']

/-- The left normal of `w`. -/
def normal (w : ℝ × ℝ) : ℝ × ℝ := (-w.2, w.1)

theorem cross_normal' (w : ℝ × ℝ) : cross w (normal w) = dot w w := by
  simp only [normal, cross, dot]; ring

theorem cross_normal_other (u w : ℝ × ℝ) : cross u (normal w) = dot u w := by
  simp only [normal, cross, dot]; ring

theorem dot_normal' (w : ℝ × ℝ) : dot w (normal w) = 0 := by
  simp only [normal, dot]; ring

theorem norm_normal' (w : ℝ × ℝ) : ‖normal w‖ = ‖w‖ := norm_normal w

/-- The right strip contains the right offsets of interior window points. -/
theorem offset_mem_rightStrip {x q : ℝ × ℝ} (hxq : x ≠ q) {μ ε t s : ℝ} (ht : t ∈ Ioo μ (1 - μ))
    (hs : 0 < s) (hsε : s < ε) :
    x + t • (q - x) - s • normal (q - x) ∈ rightStrip x q μ ε := by
  have hpos : 0 < dot (q - x) (q - x) := sq_sum_pos (sub_ne_zero.mpr (Ne.symm hxq))
  have e : x + t • (q - x) - s • normal (q - x) - x = t • (q - x) + (-s) • normal (q - x) := by
    rw [neg_smul]; abel
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [e, dot_add_right, cross_add_right, dot_smul_right,
    cross_smul_right, dot_normal', cross_normal', cross_self, mul_zero, add_zero, zero_add]
  · nlinarith [ht.1]
  · nlinarith [ht.2]
  · nlinarith
  · nlinarith

/-- The left strip contains the left offsets of interior window points. -/
theorem offset_mem_leftStrip {x q : ℝ × ℝ} (hxq : x ≠ q) {μ ε t s : ℝ} (ht : t ∈ Ioo μ (1 - μ))
    (hs : 0 < s) (hsε : s < ε) :
    x + t • (q - x) + s • normal (q - x) ∈ leftStrip x q μ ε := by
  have hpos : 0 < dot (q - x) (q - x) := sq_sum_pos (sub_ne_zero.mpr (Ne.symm hxq))
  have e : x + t • (q - x) + s • normal (q - x) - x = t • (q - x) + s • normal (q - x) := by
    abel
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [e, dot_add_right, cross_add_right, dot_smul_right,
    cross_smul_right, dot_normal', cross_normal', cross_self, mul_zero, add_zero, zero_add]
  · nlinarith [ht.1]
  · nlinarith [ht.2]
  · exact mul_pos hs hpos
  · nlinarith

/-- The displacement radius used to approach a sector from a segment point at
parameter `t`, with `η` the room left inside the sector ball. -/
noncomputable def approachRadius (u w : ℝ × ℝ) (t η : ℝ) : ℝ :=
  min (η / (‖u‖ + ‖w‖ + 1)) (if cross u w = 0 then 1 else t * |cross u w| / (|dot u w| + 1))

theorem approachRadius_pos {u w : ℝ × ℝ} {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    0 < approachRadius u w t η := by
  unfold approachRadius
  apply lt_min (by positivity)
  split_ifs with h
  · exact one_pos
  · have : 0 < |cross u w| := abs_pos.mpr h
    positivity

theorem approachRadius_norm {u w : ℝ × ℝ} {t η s : ℝ} (hs : 0 < s)
    (h : s < approachRadius u w t η) : s * ‖u‖ < η ∧ s * ‖w‖ < η := by
  have h1 : s < η / (‖u‖ + ‖w‖ + 1) := lt_of_lt_of_le h (min_le_left _ _)
  rw [lt_div_iff₀ (by positivity)] at h1
  constructor <;> nlinarith [norm_nonneg u, norm_nonneg w]

/-- Below the approach radius, a displacement times `|dot u w|` stays below
`t |cross u w|` whenever the bend is a genuine turn. -/
theorem approachRadius_turn {u w : ℝ × ℝ} {t η s : ℝ} (hs : 0 < s)
    (h : s < approachRadius u w t η) (hc : cross u w ≠ 0) : s * |dot u w| < t * |cross u w| := by
  have h2 : s < if cross u w = 0 then 1 else t * |cross u w| / (|dot u w| + 1) :=
    lt_of_lt_of_le h (min_le_right _ _)
  rw [if_neg hc, lt_div_iff₀ (by positivity)] at h2
  nlinarith [abs_nonneg (dot u w)]

theorem neg_abs_mul_le {s a : ℝ} (hs : 0 ≤ s) : -(s * |a|) ≤ s * a := by
  have := mul_le_mul_of_nonneg_left (neg_abs_le a) hs
  linarith

/-- Blueprint C3/C4(iii), outgoing side, right: a point `x + t w` of the outgoing
segment inside the sector ball, displaced to the right by less than the approach
radius, lies in the right sector. -/
theorem outgoing_offset_mem_rightSector {p x q : ℝ × ℝ} (hxq : x ≠ q)
    (nofold : cross (x - p) (q - x) ≠ 0 ∨ 0 < dot (x - p) (q - x)) {ε t : ℝ}
    {s : ℝ} (hs : 0 < s)
    (hsr : s < approachRadius (x - p) (q - x) t (ε - dist (x + t • (q - x)) x)) :
    x + t • (q - x) - s • normal (q - x) ∈ rightSector p x q ε := by
  have wpos : 0 < dot (q - x) (q - x) := sq_sum_pos (sub_ne_zero.mpr (Ne.symm hxq))
  have e : x + t • (q - x) - s • normal (q - x) - x = t • (q - x) + (-s) • normal (q - x) := by
    rw [neg_smul]; abel
  obtain ⟨-, hnorm⟩ := approachRadius_norm hs hsr
  refine mem_rightSector_of ?_ ?_ ?_
  · rw [mem_ball, dist_eq_norm, show x + t • (q - x) - s • normal (q - x) - x =
      (x + t • (q - x) - x) + (-s) • normal (q - x) by rw [neg_smul]; abel]
    calc ‖(x + t • (q - x) - x) + (-s) • normal (q - x)‖
        ≤ ‖x + t • (q - x) - x‖ + ‖(-s) • normal (q - x)‖ := norm_add_le _ _
      _ = dist (x + t • (q - x)) x + s * ‖q - x‖ := by
          rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs, norm_normal']
      _ < ε := by linarith
  · simp only [rightHalf, mem_setOf_eq, e, cross_add_right, cross_smul_right, cross_self,
      cross_normal', mul_zero, zero_add]
    nlinarith
  · intro hle
    simp only [rightHalf, mem_setOf_eq, e, cross_add_right, cross_smul_right, cross_normal_other]
    rcases hle.lt_or_eq with hlt | heq
    · have hb := approachRadius_turn hs hsr hlt.ne
      rw [abs_of_neg hlt] at hb
      have := neg_abs_mul_le (a := dot (x - p) (q - x)) hs.le
      linarith
    · have hdot : 0 < dot (x - p) (q - x) := nofold.resolve_left (fun h => h heq)
      rw [heq]
      nlinarith

/-- Blueprint C3/C4(iii), outgoing side, left. -/
theorem outgoing_offset_mem_leftSector {p x q : ℝ × ℝ} (hxq : x ≠ q)
    (nofold : cross (x - p) (q - x) ≠ 0 ∨ 0 < dot (x - p) (q - x)) {ε t : ℝ}
    {s : ℝ} (hs : 0 < s)
    (hsr : s < approachRadius (x - p) (q - x) t (ε - dist (x + t • (q - x)) x)) :
    x + t • (q - x) + s • normal (q - x) ∈ leftSector p x q ε := by
  have wpos : 0 < dot (q - x) (q - x) := sq_sum_pos (sub_ne_zero.mpr (Ne.symm hxq))
  have e : x + t • (q - x) + s • normal (q - x) - x = t • (q - x) + s • normal (q - x) := by
    abel
  obtain ⟨-, hnorm⟩ := approachRadius_norm hs hsr
  refine mem_leftSector_of ?_ ?_ ?_
  · rw [mem_ball, dist_eq_norm, show x + t • (q - x) + s • normal (q - x) - x =
      (x + t • (q - x) - x) + s • normal (q - x) by abel]
    calc ‖(x + t • (q - x) - x) + s • normal (q - x)‖
        ≤ ‖x + t • (q - x) - x‖ + ‖s • normal (q - x)‖ := norm_add_le _ _
      _ = dist (x + t • (q - x)) x + s * ‖q - x‖ := by
          rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_normal']
      _ < ε := by linarith
  · simp only [leftHalf, mem_setOf_eq, e, cross_add_right, cross_smul_right, cross_self,
      cross_normal', mul_zero, zero_add]
    exact mul_pos hs wpos
  · intro hle
    simp only [leftHalf, mem_setOf_eq, e, cross_add_right, cross_smul_right, cross_normal_other]
    rcases hle.lt_or_eq with hlt | heq
    · have hb := approachRadius_turn hs hsr hlt.ne'
      rw [abs_of_pos hlt] at hb
      have := neg_abs_mul_le (a := dot (x - p) (q - x)) hs.le
      linarith
    · have hdot : 0 < dot (x - p) (q - x) := nofold.resolve_left (fun h => h heq.symm)
      rw [← heq]
      nlinarith

/-- Blueprint C3/C4(iii), incoming side, right: a point `x - t u` of the incoming
segment inside the sector ball, displaced to the right, lies in the right sector. -/
theorem incoming_offset_mem_rightSector {p x q : ℝ × ℝ} (hpx : p ≠ x) {ε t : ℝ}
    {s : ℝ} (hs : 0 < s)
    (hsr : s < approachRadius (x - p) (q - x) t (ε - dist (x - t • (x - p)) x)) :
    x - t • (x - p) - s • normal (x - p) ∈ rightSector p x q ε := by
  have upos : 0 < dot (x - p) (x - p) := sq_sum_pos (sub_ne_zero.mpr (Ne.symm hpx))
  have e : x - t • (x - p) - s • normal (x - p) - x =
      (-t) • (x - p) + (-s) • normal (x - p) := by
    rw [neg_smul, neg_smul]; abel
  obtain ⟨hnorm, -⟩ := approachRadius_norm hs hsr
  refine mem_rightSector_of' ?_ ?_ ?_
  · rw [mem_ball, dist_eq_norm, show x - t • (x - p) - s • normal (x - p) - x =
      (x - t • (x - p) - x) + (-s) • normal (x - p) by rw [neg_smul]; abel]
    calc ‖(x - t • (x - p) - x) + (-s) • normal (x - p)‖
        ≤ ‖x - t • (x - p) - x‖ + ‖(-s) • normal (x - p)‖ := norm_add_le _ _
      _ = dist (x - t • (x - p)) x + s * ‖x - p‖ := by
          rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs, norm_normal']
      _ < ε := by linarith
  · simp only [rightHalf, mem_setOf_eq, e, cross_add_right, cross_smul_right, cross_self,
      cross_normal', mul_zero, zero_add]
    nlinarith
  · intro hlt
    simp only [rightHalf, mem_setOf_eq, e, cross_add_right, cross_smul_right, cross_normal_other,
      cross_comm (q - x) (x - p), dot_comm (q - x) (x - p)]
    have hb := approachRadius_turn hs hsr hlt.ne
    rw [abs_of_neg hlt] at hb
    have := neg_abs_mul_le (a := dot (x - p) (q - x)) hs.le
    linarith

/-- Blueprint C3/C4(iii), incoming side, left. -/
theorem incoming_offset_mem_leftSector {p x q : ℝ × ℝ} (hpx : p ≠ x) {ε t : ℝ}
    {s : ℝ} (hs : 0 < s)
    (hsr : s < approachRadius (x - p) (q - x) t (ε - dist (x - t • (x - p)) x)) :
    x - t • (x - p) + s • normal (x - p) ∈ leftSector p x q ε := by
  have upos : 0 < dot (x - p) (x - p) := sq_sum_pos (sub_ne_zero.mpr (Ne.symm hpx))
  have e : x - t • (x - p) + s • normal (x - p) - x = (-t) • (x - p) + s • normal (x - p) := by
    rw [neg_smul]; abel
  obtain ⟨hnorm, -⟩ := approachRadius_norm hs hsr
  refine mem_leftSector_of' ?_ ?_ ?_
  · rw [mem_ball, dist_eq_norm, show x - t • (x - p) + s • normal (x - p) - x =
      (x - t • (x - p) - x) + s • normal (x - p) by abel]
    calc ‖(x - t • (x - p) - x) + s • normal (x - p)‖
        ≤ ‖x - t • (x - p) - x‖ + ‖s • normal (x - p)‖ := norm_add_le _ _
      _ = dist (x - t • (x - p)) x + s * ‖x - p‖ := by
          rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_normal']
      _ < ε := by linarith
  · simp only [leftHalf, mem_setOf_eq, e, cross_add_right, cross_smul_right, cross_self,
      cross_normal', mul_zero, zero_add]
    exact mul_pos hs upos
  · intro hlt
    simp only [leftHalf, mem_setOf_eq, e, cross_add_right, cross_smul_right, cross_normal_other,
      cross_comm (q - x) (x - p), dot_comm (q - x) (x - p)]
    have hb := approachRadius_turn hs hsr hlt.ne'
    rw [abs_of_pos hlt] at hb
    have := neg_abs_mul_le (a := dot (x - p) (q - x)) hs.le
    linarith

end FractionalPlanar.Recursion
