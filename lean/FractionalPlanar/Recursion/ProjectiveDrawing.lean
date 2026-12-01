import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Projective placement of a supported drawing -/

namespace FractionalPlanar.Recursion

abbrev Point := ℝ × ℝ

/-- The closed supporting half-plane in coordinates with horizontal terminal line. -/
def upperHalfPlane : Set Point := {p | 0 ≤ p.2}

/-- The open interior of the triangle with corners (0,0), (1,0), and (1/2,1).
The three inequalities describe the inward sides of its three edge lines. -/
def openTriangle : Set Point :=
  {p | 0 < p.2 ∧ p.2 / 2 < p.1 ∧ p.1 < 1 - p.2 / 2}

def denominator (K : ℝ) (p : Point) : ℝ := 1 + K * p.2

/-- The construction's coordinate map. Its geometric domain is the closed supporting half-plane. -/
noncomputable def project (K : ℝ) (p : Point) : Point :=
  ((p.1 + K * p.2 / 2) / denominator K p, p.2 / denominator K p)

private theorem denominator_pos {K : ℝ} (hK : 0 ≤ K) {p : Point}
    (hp : p ∈ upperHalfPlane) : 0 < denominator K p :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hK hp)

-- “Both terminals stay fixed.”
theorem project_fixes_base (K u : ℝ) : project K (u, 0) = (u, 0) := by
  simp [project, denominator]

-- “The map is injective on v ≥ 0.”
theorem project_injOn {K : ℝ} (hK : 0 ≤ K) :
    Set.InjOn (project K) upperHalfPlane := by
  intro p hp q hq h
  have dp := (denominator_pos hK hp).ne'
  have dq := (denominator_pos hK hq).ne'
  have hy := congrArg Prod.snd h
  change p.2 / denominator K p = q.2 / denominator K q at hy
  have hy' := (div_eq_div_iff dp dq).mp hy
  unfold denominator at hy'
  have hv : p.2 = q.2 := by linear_combination hy'
  have hx := congrArg Prod.fst h
  change (p.1 + K * p.2 / 2) / denominator K p =
    (q.1 + K * q.2 / 2) / denominator K q at hx
  unfold denominator at hx
  rw [hv] at hx
  have hu := (div_left_inj₀ dq).mp hx
  exact Prod.ext (by linarith only [hu]) hv

private theorem project_blend (K a b : ℝ) (p q : Point)
    (hab : a + b = 1) (dp : denominator K p ≠ 0) (dq : denominator K q ≠ 0)
    (ds : a * denominator K p + b * denominator K q ≠ 0) :
    project K (a • p + b • q) =
      (a * denominator K p / (a * denominator K p + b * denominator K q)) • project K p +
      (b * denominator K q / (a * denominator K p + b * denominator K q)) • project K q := by
  have hd : denominator K (a • p + b • q) =
      a * denominator K p + b * denominator K q := by
    change 1 + K * (a * p.2 + b * q.2) = _
    unfold denominator
    linear_combination -hab
  apply Prod.ext
  · change (a * p.1 + b * q.1 + K * (a * p.2 + b * q.2) / 2) /
        denominator K (a • p + b • q) =
      a * denominator K p / _ * ((p.1 + K * p.2 / 2) / denominator K p) +
      b * denominator K q / _ * ((q.1 + K * q.2 / 2) / denominator K q)
    rw [hd]
    field_simp
    ring
  · change (a * p.2 + b * q.2) / denominator K (a • p + b • q) =
      a * denominator K p / _ * (p.2 / denominator K p) +
      b * denominator K q / _ * (q.2 / denominator K q)
    rw [hd]
    field_simp

private theorem weighted_sum_pos {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : 0 < x) (hy : 0 < y) :
    0 < a * x + b * y := by
  rcases ha.eq_or_lt with h | h
  · have : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos this hy)
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

-- “The map ... maps each segment onto its endpoint segment.”
theorem project_image_segment {K : ℝ} (hK : 0 ≤ K) {p q : Point}
    (hp : p ∈ upperHalfPlane) (hq : q ∈ upperHalfPlane) :
    project K '' segment ℝ p q = segment ℝ (project K p) (project K q) := by
  have dp := denominator_pos hK hp
  have dq := denominator_pos hK hq
  ext z
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    let s := a * denominator K p + b * denominator K q
    have hs : 0 < s := weighted_sum_pos ha hb hab dp dq
    refine ⟨a * denominator K p / s, b * denominator K q / s,
      div_nonneg (mul_nonneg ha dp.le) hs.le, div_nonneg (mul_nonneg hb dq.le) hs.le, ?_, ?_⟩
    · rw [← add_div, div_self hs.ne']
    · exact (project_blend K a b p q hab dp.ne' dq.ne' hs.ne').symm
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let s := a / denominator K p + b / denominator K q
    have hs : 0 < s := by
      simpa [s, div_eq_mul_inv] using weighted_sum_pos ha hb hab (inv_pos.mpr dp) (inv_pos.mpr dq)
    let A := a / denominator K p / s
    let B := b / denominator K q / s
    have hA : 0 ≤ A := div_nonneg (div_nonneg ha dp.le) hs.le
    have hB : 0 ≤ B := div_nonneg (div_nonneg hb dq.le) hs.le
    have hAB : A + B = 1 := by
      dsimp only [A, B]
      rw [← add_div, div_self hs.ne']
    have hAp : A * denominator K p = a / s := by
      dsimp only [A]
      field_simp [hs.ne', dp.ne']
    have hBq : B * denominator K q = b / s := by
      dsimp only [B]
      field_simp [hs.ne', dq.ne']
    have hsum : A * denominator K p + B * denominator K q = 1 / s := by
      rw [hAp, hBq, ← add_div, hab]
    refine ⟨A • p + B • q, ⟨A, B, hA, hB, hAB, rfl⟩, ?_⟩
    rw [project_blend K A B p q hAB dp.ne' dq.ne' (by rw [hsum]; exact one_div_ne_zero hs.ne'),
      hsum, hAp, hBq]
    have cancel (x : ℝ) : (x / s) / (1 / s) = x := by field_simp [hs.ne']
    rw [cancel, cancel]

private theorem finite_positive_upper_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ i ∈ S, f i < K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨K, hK, hbound⟩ := ih
    refine ⟨max K (f i + 1), hK.trans_le (le_max_left ..), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (lt_add_one _).trans_le (le_max_right ..)
    · exact (hbound j hj).trans_le (le_max_left ..)

-- “Every other vertex ... lies inside the triangle with apex (1/2,1).
-- One K > 0 works for the finite vertex set.”
theorem project_finite_into_triangle {ι : Type*} (S : Finset ι) (p : ι → Point)
    {x a : ι} (hx : p x = (0, 0)) (ha : p a = (1, 0))
    (hs : ∀ i ∈ S, i ≠ x → i ≠ a → 0 < (p i).2) :
    ∃ K : ℝ, 0 < K ∧ project K (p x) = (0, 0) ∧ project K (p a) = (1, 0) ∧
      ∀ i ∈ S, i ≠ x → i ≠ a → project K (p i) ∈ openTriangle := by
  obtain ⟨K, hK, hbound⟩ := finite_positive_upper_bound S
    (fun i => 1 + (2 * |(p i).1| + 2) / (p i).2)
  refine ⟨K, hK, by rw [hx, project_fixes_base], by rw [ha, project_fixes_base], ?_⟩
  intro i hi hix hia
  have hv := hs i hi hix hia
  have hd := denominator_pos hK.le (p := p i) hv.le
  have hb : 2 * |(p i).1| + 2 < (K - 1) * (p i).2 := by
    apply (div_lt_iff₀ hv).mp
    linarith only [hbound i hi]
  change 0 < (p i).2 / denominator K (p i) ∧
    (p i).2 / denominator K (p i) / 2 <
      ((p i).1 + K * (p i).2 / 2) / denominator K (p i) ∧
    ((p i).1 + K * (p i).2 / 2) / denominator K (p i) <
      1 - (p i).2 / denominator K (p i) / 2
  have hone : (1 : ℝ) = denominator K (p i) / denominator K (p i) := (div_self hd.ne').symm
  rw [div_right_comm (p i).2 (denominator K (p i)) 2, hone,
    ← sub_div, div_lt_div_iff_of_pos_right hd, div_lt_div_iff_of_pos_right hd]
  refine ⟨div_pos hv hd, ?_, ?_⟩
  · nlinarith only [hb, neg_abs_le (p i).1]
  · unfold denominator
    nlinarith only [hb, le_abs_self (p i).1]

end FractionalPlanar.Recursion
