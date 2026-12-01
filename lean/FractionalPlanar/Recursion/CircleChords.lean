import FractionalPlanar.CyclicOrder
import FractionalPlanar.Recursion.CirclePlacement
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.LinearCombination

/-! Chord separation for the ranked unit-circle placement. -/

namespace FractionalPlanar.Recursion

open Set

private noncomputable def chordSide (a b : ℝ) (z : ℂ) : ℝ :=
  (1 + z.im) * a * b - (a + b) * z.re + (1 - z.im)

private theorem chordSide_point (a b t : ℝ) :
    chordSide a b (circlePoint t) = 2 * (t - a) * (t - b) / (1 + t ^ 2) := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  unfold chordSide circlePoint
  dsimp
  field_simp
  ring

private theorem chordSide_blend (a b u v : ℝ) (x y : ℂ) (h : u + v = 1) :
    chordSide a b (u • x + v • y) = u * chordSide a b x + v * chordSide a b y := by
  simp only [chordSide, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im]
  linear_combination (-(a * b + 1)) * h

private theorem chordSide_zero {a b : ℝ} {z : ℂ}
    (hz : z ∈ segment ℝ (circlePoint a) (circlePoint b)) : chordSide a b z = 0 := by
  obtain ⟨u, v, _, _, huv, rfl⟩ := hz
  rw [chordSide_blend a b u v _ _ huv, chordSide_point, chordSide_point]
  simp

private theorem disjoint_of_side {a b c d : ℝ}
    (hs : ∀ z ∈ segment ℝ (circlePoint c) (circlePoint d), chordSide a b z ≠ 0) :
    Disjoint (segment ℝ (circlePoint a) (circlePoint b))
      (segment ℝ (circlePoint c) (circlePoint d)) :=
  Set.disjoint_left.mpr fun _ hz hw => hs _ hw (chordSide_zero hz)

private theorem disjoint_of_pos {a b c d : ℝ}
    (hc : 0 < chordSide a b (circlePoint c)) (hd : 0 < chordSide a b (circlePoint d)) :
    Disjoint (segment ℝ (circlePoint a) (circlePoint b))
      (segment ℝ (circlePoint c) (circlePoint d)) := by
  apply disjoint_of_side
  rintro z ⟨u, v, hu, hv, huv, rfl⟩
  rw [chordSide_blend a b u v _ _ huv]
  have : 0 < u ∨ 0 < v := by by_contra! h; linarith
  exact (this.elim
    (fun h => add_pos_of_pos_of_nonneg (mul_pos h hc) (mul_nonneg hv hd.le))
    (fun h => add_pos_of_nonneg_of_pos (mul_nonneg hu hc.le) (mul_pos h hd))).ne'

private theorem disjoint_of_neg {a b c d : ℝ}
    (hc : chordSide a b (circlePoint c) < 0) (hd : chordSide a b (circlePoint d) < 0) :
    Disjoint (segment ℝ (circlePoint a) (circlePoint b))
      (segment ℝ (circlePoint c) (circlePoint d)) := by
  apply disjoint_of_side
  rintro z ⟨u, v, hu, hv, huv, rfl⟩
  rw [chordSide_blend a b u v _ _ huv]
  have : 0 < u ∨ 0 < v := by by_contra! h; linarith
  exact (this.elim
    (fun h => add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hc)
      (mul_nonpos_of_nonneg_of_nonpos hv hd.le))
    (fun h => add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu hc.le)
      (mul_neg_of_pos_of_neg h hd))).ne

private theorem side_right {a b t : ℝ} (ha : a < t) (hb : b < t) :
    0 < chordSide a b (circlePoint t) := by
  rw [chordSide_point]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ha)) (sub_pos.mpr hb))
    (by positivity)

private theorem side_inside {a b t : ℝ} (ha : a < t) (hb : t < b) :
    chordSide a b (circlePoint t) < 0 := by
  rw [chordSide_point]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr ha)) (sub_neg.mpr hb))
    (by positivity)

private theorem ordered_chords {V : Type} {edge : V → V → Prop} {rank : V → Int}
    (h : CyclicOrder.Nonalternating edge rank) {a b c d : V}
    (_hab : rank a < rank b) (hcd : rank c < rank d)
    (hac : rank a < rank c) (hbc : rank b ≠ rank c) (hbd : rank b ≠ rank d)
    (he : edge a b ∨ edge b a) (hf : edge c d ∨ edge d c) :
    Disjoint (segment ℝ (circlePoint (rank a)) (circlePoint (rank b)))
      (segment ℝ (circlePoint (rank c)) (circlePoint (rank d))) := by
  rcases lt_or_gt_of_ne hbc with hbc | hcb
  · exact disjoint_of_pos
      (side_right (by exact_mod_cast hac) (by exact_mod_cast hbc))
      (side_right (by exact_mod_cast hac.trans hcd) (by exact_mod_cast hbc.trans hcd))
  rcases lt_or_gt_of_ne hbd with hbd | hdb
  · exact False.elim (h hac hcb hbd he hf)
  · exact disjoint_of_neg
      (side_inside (by exact_mod_cast hac) (by exact_mod_cast hcb))
      (side_inside (by exact_mod_cast hac.trans hcd) (by exact_mod_cast hdb))

/-- “Place the resulting order on the unit circle and draw chords. Strict convexity again
proves avoidance.” For edges with four distinct endpoint ranks, nonalternation implies
disjoint closed chords. -/
theorem nonalternating_chords_disjoint {V : Type} {edge : V → V → Prop} {rank : V → Int}
    (h : CyclicOrder.Nonalternating edge rank) {a b c d : V}
    (hab : rank a ≠ rank b) (hac : rank a ≠ rank c) (had : rank a ≠ rank d)
    (hbc : rank b ≠ rank c) (hbd : rank b ≠ rank d) (hcd : rank c ≠ rank d)
    (he : edge a b) (hf : edge c d) :
    Disjoint (segment ℝ (circlePoint (rank a)) (circlePoint (rank b)))
      (segment ℝ (circlePoint (rank c)) (circlePoint (rank d))) := by
  rcases lt_or_gt_of_ne hab with ab | ba <;>
    rcases lt_or_gt_of_ne hcd with cd | dc
  · rcases lt_or_gt_of_ne hac with ac | ca
    · exact ordered_chords h ab cd ac hbc hbd (Or.inl he) (Or.inl hf)
    · exact (ordered_chords h cd ab ca had.symm hbd.symm (Or.inl hf) (Or.inl he)).symm
  · rw [segment_symm ℝ (circlePoint (rank c))]
    rcases lt_or_gt_of_ne had with ad | da
    · exact ordered_chords h ab dc ad hbd hbc (Or.inl he) (Or.inr hf)
    · exact (ordered_chords h dc ab da hac.symm hbc.symm (Or.inr hf) (Or.inl he)).symm
  · rw [segment_symm ℝ (circlePoint (rank a))]
    rcases lt_or_gt_of_ne hbc with bc | cb
    · exact ordered_chords h ba cd bc hac had (Or.inr he) (Or.inl hf)
    · exact (ordered_chords h cd ba cb hbd.symm had.symm (Or.inl hf) (Or.inr he)).symm
  · rw [segment_symm ℝ (circlePoint (rank a)), segment_symm ℝ (circlePoint (rank c))]
    rcases lt_or_gt_of_ne hbd with bd | db
    · exact ordered_chords h ba dc bd had hac (Or.inr he) (Or.inr hf)
    · exact (ordered_chords h dc ba db hbc.symm hac.symm (Or.inr hf) (Or.inr he)).symm

/-- “Strict convexity again proves avoidance.” A vertex of a different rank from both
endpoints does not belong to their closed chord. -/
theorem foreign_point_off_chord {a b t : ℝ} (ha : t ≠ a) (hb : t ≠ b) :
    circlePoint t ∉ segment ℝ (circlePoint a) (circlePoint b) := by
  intro hz
  have hs := chordSide_zero hz
  rw [chordSide_point] at hs
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha))
    (sub_ne_zero.mpr hb)) (by positivity)) hs

/-- “Strict convexity again proves avoidance.” Chords with one common endpoint and two
distinct other endpoints intersect only at the common endpoint. -/
theorem incident_chords_inter {a b c : ℝ} (hca : c ≠ a) (hcb : c ≠ b) :
    segment ℝ (circlePoint a) (circlePoint b) ∩ segment ℝ (circlePoint a) (circlePoint c) =
      {circlePoint a} := by
  apply Set.Subset.antisymm
  · rintro z ⟨hz, u, v, _, _, huv, rfl⟩
    have hs := chordSide_zero hz
    rw [chordSide_blend a b u v _ _ huv] at hs
    have ha : chordSide a b (circlePoint a) = 0 := by rw [chordSide_point]; simp
    have hc : chordSide a b (circlePoint c) ≠ 0 := by
      rw [chordSide_point]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hca))
        (sub_ne_zero.mpr hcb)) (by positivity)
    simp only [ha, mul_zero, zero_add] at hs
    have hv : v = 0 := (mul_eq_zero.mp hs).resolve_right hc
    have hu : u = 1 := by linarith
    simp [hu, hv]
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨left_mem_segment _ _ _, left_mem_segment _ _ _⟩

end FractionalPlanar.Recursion
