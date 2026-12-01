import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! # Left and right sectors at a bend of a polygonal chain

Blueprint C1 (`bend sectors`): at a bend `x` between the incoming segment from
`p` and the outgoing segment to `q`, the left and right sectors are built from
the open half-planes of the two directions, intersected on the convex side and
united on the reflex side, cut by a ball of radius at most both segment
lengths. Both sectors are preconnected, miss the two segments, accumulate at
`x`, and together with the two segments cover the ball. Fold-backs are
excluded, as they are for simple chains. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- The planar cross product. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The planar dot product. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The open half-plane strictly to the left of the ray from `x` in direction `w`. -/
def leftHalf (x w : ℝ × ℝ) : Set (ℝ × ℝ) := {z | 0 < cross w (z - x)}

/-- The open half-plane strictly to the right of the ray from `x` in direction `w`. -/
def rightHalf (x w : ℝ × ℝ) : Set (ℝ × ℝ) := {z | cross w (z - x) < 0}

/-- Blueprint C1 `Sec_L x ε`: the left sector at the bend `x` between the segment
from `p` and the segment to `q`. -/
noncomputable def leftSector (p x q : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  ball x ε ∩ (if 0 < cross (x - p) (q - x) then leftHalf x (x - p) ∩ leftHalf x (q - x)
    else if cross (x - p) (q - x) < 0 then leftHalf x (x - p) ∪ leftHalf x (q - x)
    else leftHalf x (x - p))

/-- Blueprint C1 `Sec_R x ε`: the right sector at the bend `x`. -/
noncomputable def rightSector (p x q : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  ball x ε ∩ (if 0 < cross (x - p) (q - x) then rightHalf x (x - p) ∪ rightHalf x (q - x)
    else if cross (x - p) (q - x) < 0 then rightHalf x (x - p) ∩ rightHalf x (q - x)
    else rightHalf x (x - p))

theorem cross_sub_right (w z x : ℝ × ℝ) : cross w (z - x) = cross w z - cross w x := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  ring

theorem cross_smul_right (w : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) : cross w (c • v) = c * cross w v := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem cross_neg_right (w v : ℝ × ℝ) : cross w (-v) = -cross w v := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]
  ring

theorem cross_self (w : ℝ × ℝ) : cross w w = 0 := by
  simp only [cross]
  ring

theorem cross_comm (u v : ℝ × ℝ) : cross u v = -cross v u := by
  simp only [cross]
  ring

theorem cross_normal (w : ℝ × ℝ) : cross w (-w.2, w.1) = w.1 * w.1 + w.2 * w.2 := by
  simp only [cross]
  ring

theorem dot_smul_self (w : ℝ × ℝ) (c : ℝ) : dot w (c • w) = c * (w.1 * w.1 + w.2 * w.2) := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem sq_sum_pos {w : ℝ × ℝ} (hw : w ≠ 0) : 0 < w.1 * w.1 + w.2 * w.2 := by
  by_contra h
  push Not at h
  have h1 : w.1 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
  have h2 : w.2 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
  exact hw (Prod.ext h1 h2)

theorem isLinearMap_cross (w : ℝ × ℝ) : IsLinearMap ℝ (cross w) :=
  ⟨fun a b => by simp only [cross, Prod.fst_add, Prod.snd_add]; ring,
   fun c a => by simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩

theorem convex_leftHalf (x w : ℝ × ℝ) : Convex ℝ (leftHalf x w) := by
  have : leftHalf x w = {z | cross w x < cross w z} := by
    ext z
    simp only [leftHalf, mem_setOf_eq, cross_sub_right, sub_pos]
  rw [this]
  exact convex_halfSpace_gt (isLinearMap_cross w) _

theorem convex_rightHalf (x w : ℝ × ℝ) : Convex ℝ (rightHalf x w) := by
  have : rightHalf x w = {z | cross w z < cross w x} := by
    ext z
    simp only [rightHalf, mem_setOf_eq, cross_sub_right, sub_neg]
  rw [this]
  exact convex_halfSpace_lt (isLinearMap_cross w) _

/-- A vector with zero cross product against a nonzero vector is a scalar
multiple of it. -/
theorem exists_smul_of_cross_eq_zero {u v : ℝ × ℝ} (hu : u ≠ 0) (h : cross u v = 0) :
    ∃ c : ℝ, v = c • u := by
  simp only [cross] at h
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [h1] at h ⊢
      have : u.2 * v.1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact (h2 h').elim
      · rw [h']; ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith

/-- Points of the segment from `p` to `x` are `x - s • (x - p)` with `s ∈ [0, 1]`. -/
theorem mem_segment_left_iff (p x z : ℝ × ℝ) :
    z ∈ segment ℝ p x ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = x - s • (x - p) := by
  rw [segment_symm, segment_eq_image_lineMap]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨s, hs0, hs1, ?_⟩
    rw [AffineMap.lineMap_apply_module']
    simp only [smul_sub]
    abel
  · rintro ⟨s, hs0, hs1, rfl⟩
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module']
    simp only [smul_sub]
    abel

/-- Points of the segment from `x` to `q` are `x + s • (q - x)` with `s ∈ [0, 1]`. -/
theorem mem_segment_right_iff (x q z : ℝ × ℝ) :
    z ∈ segment ℝ x q ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = x + s • (q - x) := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨s, hs0, hs1, by rw [AffineMap.lineMap_apply_module']; abel⟩
  · rintro ⟨s, hs0, hs1, rfl⟩
    exact ⟨s, ⟨hs0, hs1⟩, by rw [AffineMap.lineMap_apply_module']; abel⟩

/-- Small multiples of a direction lie in a ball around the base point. -/
theorem base_add_smul_mem_ball (x w : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ x + t • w ∈ ball x ε := by
  refine ⟨ε / (2 * (‖w‖ + 1)), by positivity, ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hw : 0 ≤ ‖w‖ := norm_nonneg w
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- If every small step from `x` in direction `w` lands in `A`, then `x` is in the
closure of the part of `A` inside any ball around `x`. -/
theorem mem_closure_ball_inter_of_direction (x w : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε)
    (A : Set (ℝ × ℝ)) (h : ∀ t : ℝ, 0 < t → x + t • w ∈ A) :
    x ∈ closure (ball x ε ∩ A) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨t, ht, hb⟩ := base_add_smul_mem_ball x w (lt_min hε hδ)
  refine ⟨x + t • w, ⟨ball_subset_ball (min_le_left _ _) hb, h t ht⟩, ?_⟩
  rw [dist_comm]
  exact ball_subset_ball (min_le_right _ _) hb

theorem leftHalf_add_smul {x w v : ℝ × ℝ} (h : 0 < cross w v) {t : ℝ} (ht : 0 < t) :
    x + t • v ∈ leftHalf x w := by
  simp only [leftHalf, mem_setOf_eq, add_sub_cancel_left, cross_smul_right]
  positivity

theorem rightHalf_add_smul {x w v : ℝ × ℝ} (h : cross w v < 0) {t : ℝ} (ht : 0 < t) :
    x + t • v ∈ rightHalf x w := by
  simp only [rightHalf, mem_setOf_eq, add_sub_cancel_left, cross_smul_right]
  nlinarith

/-- Blueprint C1 (`bend sectors`): “both preconnected ...; both disjoint from
`seg_i ∪ seg_{i+1}` ...; `x` in both closures; `ball x ε \ (seg_i ∪ seg_{i+1}) ⊆
Sec_L ∪ Sec_R`.” The fold-back case is excluded (`nofold`); the radius is at
most both segment lengths. -/
theorem bendSector_spec (p x q : ℝ × ℝ) (hp : p ≠ x) (hq : x ≠ q)
    (nofold : cross (x - p) (q - x) ≠ 0 ∨ 0 < dot (x - p) (q - x)) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ ‖x - p‖) (hε₂ : ε ≤ ‖q - x‖) :
    IsPreconnected (leftSector p x q ε) ∧ IsPreconnected (rightSector p x q ε) ∧
    Disjoint (leftSector p x q ε) (segment ℝ p x ∪ segment ℝ x q) ∧
    Disjoint (rightSector p x q ε) (segment ℝ p x ∪ segment ℝ x q) ∧
    x ∈ closure (leftSector p x q ε) ∧ x ∈ closure (rightSector p x q ε) ∧
    ball x ε \ (segment ℝ p x ∪ segment ℝ x q) ⊆ leftSector p x q ε ∪ rightSector p x q ε := by
  unfold leftSector rightSector
  set w₁ := x - p with hw₁
  set w₂ := q - x with hw₂
  have w₁ne : w₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have w₂ne : w₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have w₁pos : 0 < ‖w₁‖ := norm_pos_iff.mpr w₁ne
  have w₂pos : 0 < ‖w₂‖ := norm_pos_iff.mpr w₂ne
  -- the two segments in terms of the directions
  have seg₁ {z : ℝ × ℝ} (hz : z ∈ segment ℝ p x) :
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z - x = -(s • w₁) := by
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_segment_left_iff p x z).1 hz
    exact ⟨s, hs0, hs1, by abel⟩
  have seg₂ {z : ℝ × ℝ} (hz : z ∈ segment ℝ x q) :
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z - x = s • w₂ := by
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_segment_right_iff x q z).1 hz
    exact ⟨s, hs0, hs1, by abel⟩
  -- a ball point on the backward line is on the incoming segment, on the forward line
  -- on the outgoing segment
  have back {z : ℝ × ℝ} (hz : z ∈ ball x ε) {c : ℝ} (hc : c ≤ 0) (hzc : z - x = c • w₁) :
      z ∈ segment ℝ p x := by
    refine (mem_segment_left_iff p x z).2 ⟨-c, by linarith, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hzc, norm_smul, Real.norm_eq_abs, abs_of_nonpos hc] at hz
      by_contra h
      push Not at h
      nlinarith
    · rw [neg_smul, sub_neg_eq_add, ← hzc]
      abel
  have forward {z : ℝ × ℝ} (hz : z ∈ ball x ε) {c : ℝ} (hc : 0 ≤ c) (hzc : z - x = c • w₂) :
      z ∈ segment ℝ x q := by
    refine (mem_segment_right_iff x q z).2 ⟨c, hc, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hzc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at hz
      by_contra h
      push Not at h
      nlinarith
    · rw [← hzc]
      abel
  -- convexity of the pieces
  have cL₁ := convex_leftHalf x w₁
  have cL₂ := convex_leftHalf x w₂
  have cR₁ := convex_rightHalf x w₁
  have cR₂ := convex_rightHalf x w₂
  have cB := convex_ball x ε
  -- a union of two convex sets meeting in a common cone is preconnected inside the ball
  have unionPre {A B : Set (ℝ × ℝ)} (hA : Convex ℝ A) (hB : Convex ℝ B) {v : ℝ × ℝ}
      (hv : ∀ t : ℝ, 0 < t → x + t • v ∈ A ∩ B) :
      IsPreconnected (ball x ε ∩ (A ∪ B)) := by
    rw [inter_union_distrib_left]
    obtain ⟨t, ht, hb⟩ := base_add_smul_mem_ball x v hε
    exact IsPreconnected.union (x + t • v) ⟨hb, (hv t ht).1⟩ ⟨hb, (hv t ht).2⟩
      (cB.inter hA).isPreconnected (cB.inter hB).isPreconnected
  -- cross products of segment points
  have crossSeg₁ {z : ℝ × ℝ} (hs : z ∈ segment ℝ p x) :
      cross w₁ (z - x) = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ cross w₂ (z - x) = s * cross w₁ w₂ := by
    obtain ⟨s, hs0, -, e⟩ := seg₁ hs
    refine ⟨by rw [e, cross_neg_right, cross_smul_right, cross_self, mul_zero, neg_zero],
      s, hs0, ?_⟩
    rw [e, cross_neg_right, cross_smul_right, cross_comm w₂ w₁]
    ring
  have crossSeg₂ {z : ℝ × ℝ} (hs : z ∈ segment ℝ x q) :
      cross w₂ (z - x) = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ cross w₁ (z - x) = s * cross w₁ w₂ := by
    obtain ⟨s, hs0, -, e⟩ := seg₂ hs
    exact ⟨by rw [e, cross_smul_right, cross_self, mul_zero], s, hs0, by rw [e, cross_smul_right]⟩
  have offL₁ {z : ℝ × ℝ} (hz : z ∈ leftHalf x w₁) : z ∉ segment ℝ p x := fun hs => by
    have := (crossSeg₁ hs).1
    simp only [leftHalf, mem_setOf_eq] at hz
    linarith
  have offR₁ {z : ℝ × ℝ} (hz : z ∈ rightHalf x w₁) : z ∉ segment ℝ p x := fun hs => by
    have := (crossSeg₁ hs).1
    simp only [rightHalf, mem_setOf_eq] at hz
    linarith
  have offL₂ {z : ℝ × ℝ} (hz : z ∈ leftHalf x w₂) : z ∉ segment ℝ x q := fun hs => by
    have := (crossSeg₂ hs).1
    simp only [leftHalf, mem_setOf_eq] at hz
    linarith
  have offR₂ {z : ℝ × ℝ} (hz : z ∈ rightHalf x w₂) : z ∉ segment ℝ x q := fun hs => by
    have := (crossSeg₂ hs).1
    simp only [rightHalf, mem_setOf_eq] at hz
    linarith
  -- a ball point with zero cross product against `w₁` is on the incoming segment when
  -- its `w₂`-cross product has the sign forcing it backwards, and similarly forwards
  have line₁ {z : ℝ × ℝ} (hz : z ∈ ball x ε) (h0 : cross w₁ (z - x) = 0) :
      ∃ c : ℝ, z - x = c • w₁ ∧ cross w₂ (z - x) = -(c * cross w₁ w₂) := by
    obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero w₁ne h0
    exact ⟨c, hc, by rw [hc, cross_smul_right, cross_comm w₂ w₁]; ring⟩
  have line₂ {z : ℝ × ℝ} (hz : z ∈ ball x ε) (h0 : cross w₂ (z - x) = 0) :
      ∃ c : ℝ, z - x = c • w₂ ∧ cross w₁ (z - x) = c * cross w₁ w₂ := by
    obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero w₂ne h0
    exact ⟨c, hc, by rw [hc, cross_smul_right]⟩
  rcases lt_trichotomy 0 (cross w₁ w₂) with turnL | turn0 | turnR
  · -- left turn: convex left sector, reflex right sector
    rw [if_pos turnL, if_pos turnL]
    have c₁ : 0 < cross w₁ (w₂ - w₁) := by
      rw [cross_sub_right, cross_self, sub_zero]
      exact turnL
    have c₂ : 0 < cross w₂ (w₂ - w₁) := by
      rw [cross_sub_right, cross_self, zero_sub, cross_comm w₂ w₁, neg_neg]
      exact turnL
    have c₃ : cross w₁ (w₁ - w₂) < 0 := by
      rw [cross_sub_right, cross_self, zero_sub]
      linarith
    have c₄ : cross w₂ (w₁ - w₂) < 0 := by
      rw [cross_sub_right, cross_self, sub_zero, cross_comm w₂ w₁]
      linarith
    have dirL : ∀ t : ℝ, 0 < t → x + t • (w₂ - w₁) ∈ leftHalf x w₁ ∩ leftHalf x w₂ :=
      fun t ht => ⟨leftHalf_add_smul c₁ ht, leftHalf_add_smul c₂ ht⟩
    have dirR : ∀ t : ℝ, 0 < t → x + t • (w₁ - w₂) ∈ rightHalf x w₁ ∩ rightHalf x w₂ :=
      fun t ht => ⟨rightHalf_add_smul c₃ ht, rightHalf_add_smul c₄ ht⟩
    refine ⟨(cB.inter (cL₁.inter cL₂)).isPreconnected, unionPre cR₁ cR₂ dirR, ?_, ?_,
      mem_closure_ball_inter_of_direction x _ hε _ dirL,
      mem_closure_ball_inter_of_direction x _ hε _ (fun t ht => Or.inl (dirR t ht).1), ?_⟩
    · rw [disjoint_left]
      rintro z ⟨-, hz₁, hz₂⟩ (hs | hs)
      · exact offL₁ hz₁ hs
      · exact offL₂ hz₂ hs
    · rw [disjoint_left]
      rintro z ⟨-, hz⟩ (hs | hs)
      · rcases hz with hz | hz
        · exact offR₁ hz hs
        · obtain ⟨-, s, hs0, e⟩ := crossSeg₁ hs
          simp only [rightHalf, mem_setOf_eq, e] at hz
          nlinarith
      · rcases hz with hz | hz
        · obtain ⟨-, s, hs0, e⟩ := crossSeg₂ hs
          simp only [rightHalf, mem_setOf_eq, e] at hz
          nlinarith
        · exact offR₂ hz hs
    · rintro z ⟨hz, hzs⟩
      simp only [mem_union, not_or] at hzs
      by_cases h₁ : cross w₁ (z - x) < 0
      · exact Or.inr ⟨hz, Or.inl h₁⟩
      by_cases h₂ : cross w₂ (z - x) < 0
      · exact Or.inr ⟨hz, Or.inr h₂⟩
      push Not at h₁ h₂
      rcases h₁.lt_or_eq with h₁ | h₁
      · rcases h₂.lt_or_eq with h₂ | h₂
        · exact Or.inl ⟨hz, h₁, h₂⟩
        · exfalso
          obtain ⟨c, hc, hcross⟩ := line₂ hz h₂.symm
          rw [hcross] at h₁
          exact hzs.2 (forward hz (by nlinarith) hc)
      · exfalso
        obtain ⟨c, hc, hcross⟩ := line₁ hz h₁.symm
        rw [hcross] at h₂
        exact hzs.1 (back hz (by nlinarith) hc)
  · -- collinear continuation
    have h0 : cross w₁ w₂ = 0 := turn0.symm
    have hdot : 0 < dot w₁ w₂ := nofold.resolve_left (fun h => h h0)
    obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero w₁ne h0
    have cpos : 0 < c := by
      rw [hc, dot_smul_self] at hdot
      exact pos_of_mul_pos_left hdot (sq_sum_pos w₁ne).le
    rw [if_neg (by rw [← turn0]; exact lt_irrefl 0), if_neg (by rw [← turn0]; exact lt_irrefl 0),
      if_neg (by rw [← turn0]; exact lt_irrefl 0), if_neg (by rw [← turn0]; exact lt_irrefl 0)]
    have npos : 0 < cross w₁ (-w₁.2, w₁.1) := by rw [cross_normal]; exact sq_sum_pos w₁ne
    have nneg : cross w₁ (-(-w₁.2, w₁.1)) < 0 := by rw [cross_neg_right]; linarith
    have offL₂' {z : ℝ × ℝ} (hz : z ∈ leftHalf x w₁) : z ∉ segment ℝ x q := fun hs => by
      obtain ⟨s, -, -, e⟩ := seg₂ hs
      simp only [leftHalf, mem_setOf_eq, e, hc, smul_smul, cross_smul_right, cross_self,
        mul_zero] at hz
      exact lt_irrefl _ hz
    have offR₂' {z : ℝ × ℝ} (hz : z ∈ rightHalf x w₁) : z ∉ segment ℝ x q := fun hs => by
      obtain ⟨s, -, -, e⟩ := seg₂ hs
      simp only [rightHalf, mem_setOf_eq, e, hc, smul_smul, cross_smul_right, cross_self,
        mul_zero] at hz
      exact lt_irrefl _ hz
    refine ⟨(cB.inter cL₁).isPreconnected, (cB.inter cR₁).isPreconnected, ?_, ?_,
      mem_closure_ball_inter_of_direction x _ hε _ (fun t ht => leftHalf_add_smul npos ht),
      mem_closure_ball_inter_of_direction x _ hε _ (fun t ht => rightHalf_add_smul nneg ht), ?_⟩
    · rw [disjoint_left]
      rintro z ⟨-, hz⟩ (hs | hs)
      · exact offL₁ hz hs
      · exact offL₂' hz hs
    · rw [disjoint_left]
      rintro z ⟨-, hz⟩ (hs | hs)
      · exact offR₁ hz hs
      · exact offR₂' hz hs
    · rintro z ⟨hz, hzs⟩
      simp only [mem_union, not_or] at hzs
      by_cases h₁ : cross w₁ (z - x) < 0
      · exact Or.inr ⟨hz, h₁⟩
      by_cases h₂ : 0 < cross w₁ (z - x)
      · exact Or.inl ⟨hz, h₂⟩
      exfalso
      push Not at h₁ h₂
      obtain ⟨c', hc'⟩ := exists_smul_of_cross_eq_zero w₁ne (le_antisymm h₂ h₁)
      rcases le_or_gt c' 0 with hneg | hpos
      · exact hzs.1 (back hz hneg hc')
      · refine hzs.2 (forward hz (c := c' / c) (by positivity) ?_)
        rw [hc', hc, smul_smul, div_mul_cancel₀ _ cpos.ne']
  · -- right turn: reflex left sector, convex right sector
    rw [if_neg (not_lt.mpr turnR.le), if_pos turnR, if_neg (not_lt.mpr turnR.le), if_pos turnR]
    have c₁ : 0 < cross w₁ (w₁ - w₂) := by
      rw [cross_sub_right, cross_self, zero_sub]
      linarith
    have c₂ : 0 < cross w₂ (w₁ - w₂) := by
      rw [cross_sub_right, cross_self, sub_zero, cross_comm w₂ w₁]
      linarith
    have c₃ : cross w₁ (w₂ - w₁) < 0 := by
      rw [cross_sub_right, cross_self, sub_zero]
      exact turnR
    have c₄ : cross w₂ (w₂ - w₁) < 0 := by
      rw [cross_sub_right, cross_self, zero_sub, cross_comm w₂ w₁, neg_neg]
      exact turnR
    have dirL : ∀ t : ℝ, 0 < t → x + t • (w₁ - w₂) ∈ leftHalf x w₁ ∩ leftHalf x w₂ :=
      fun t ht => ⟨leftHalf_add_smul c₁ ht, leftHalf_add_smul c₂ ht⟩
    have dirR : ∀ t : ℝ, 0 < t → x + t • (w₂ - w₁) ∈ rightHalf x w₁ ∩ rightHalf x w₂ :=
      fun t ht => ⟨rightHalf_add_smul c₃ ht, rightHalf_add_smul c₄ ht⟩
    refine ⟨unionPre cL₁ cL₂ dirL, (cB.inter (cR₁.inter cR₂)).isPreconnected, ?_, ?_,
      mem_closure_ball_inter_of_direction x _ hε _ (fun t ht => Or.inl (dirL t ht).1),
      mem_closure_ball_inter_of_direction x _ hε _ dirR, ?_⟩
    · rw [disjoint_left]
      rintro z ⟨-, hz⟩ (hs | hs)
      · rcases hz with hz | hz
        · exact offL₁ hz hs
        · obtain ⟨-, s, hs0, e⟩ := crossSeg₁ hs
          simp only [leftHalf, mem_setOf_eq, e] at hz
          nlinarith
      · rcases hz with hz | hz
        · obtain ⟨-, s, hs0, e⟩ := crossSeg₂ hs
          simp only [leftHalf, mem_setOf_eq, e] at hz
          nlinarith
        · exact offL₂ hz hs
    · rw [disjoint_left]
      rintro z ⟨-, hz₁, hz₂⟩ (hs | hs)
      · exact offR₁ hz₁ hs
      · exact offR₂ hz₂ hs
    · rintro z ⟨hz, hzs⟩
      simp only [mem_union, not_or] at hzs
      by_cases h₁ : 0 < cross w₁ (z - x)
      · exact Or.inl ⟨hz, Or.inl h₁⟩
      by_cases h₂ : 0 < cross w₂ (z - x)
      · exact Or.inl ⟨hz, Or.inr h₂⟩
      push Not at h₁ h₂
      rcases h₁.lt_or_eq with h₁ | h₁
      · rcases h₂.lt_or_eq with h₂ | h₂
        · exact Or.inr ⟨hz, h₁, h₂⟩
        · exfalso
          obtain ⟨c, hc, hcross⟩ := line₂ hz h₂
          rw [hcross] at h₁
          exact hzs.2 (forward hz (by nlinarith) hc)
      · exfalso
        obtain ⟨c, hc, hcross⟩ := line₁ hz h₁
        rw [hcross] at h₂
        exact hzs.1 (back hz (by nlinarith) hc)

end FractionalPlanar.Recursion
