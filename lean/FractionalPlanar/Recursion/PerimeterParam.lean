import FractionalPlanar.Recursion.SquareKey
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

/-! # Arclength parametrization of a square perimeter

Blueprint block B uses the counterclockwise perimeter key `squareKey`. This
module parametrizes the perimeter of the sup-metric square by arclength from
the bottom-left corner and shows the key is strictly increasing along it. The
parametrization is continuous, hits every perimeter point exactly once on
`[0, 8r)`, and returns to the corner at `8r`. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- Counterclockwise arclength parametrization of the perimeter of the square
with centre `c` and radius `r` in the sup metric, starting at the bottom-left
corner: bottom side, right side, top side, left side. -/
noncomputable def perimeterPoint (c : ℝ × ℝ) (r : ℝ) (s : ℝ) : ℝ × ℝ :=
  if s ≤ 2 * r then (c.1 - r + s, c.2 - r)
  else if s ≤ 4 * r then (c.1 + r, c.2 - r + (s - 2 * r))
  else if s ≤ 6 * r then (c.1 + r - (s - 4 * r), c.2 + r)
  else (c.1 - r, c.2 + r - (s - 6 * r))

/-- The perimeter key read off along the parametrization. -/
noncomputable def perimeterKey (c : ℝ × ℝ) (r : ℝ) (s : ℝ) : ℕ ×ₗ (ℝ ×ₗ ℝ) :=
  if s ≤ 2 * r then toLex (0, toLex (c.1 - r + s, c.2 - r))
  else if s ≤ 4 * r then toLex (1, toLex (c.2 - r + (s - 2 * r), c.1 + r))
  else if s ≤ 6 * r then toLex (2, toLex (-(c.1 + r - (s - 4 * r)), c.2 + r))
  else toLex (3, toLex (-(c.2 + r - (s - 6 * r)), c.1 - r))

variable {c : ℝ × ℝ} {r : ℝ}

theorem perimeterPoint_continuous (c : ℝ × ℝ) (hr : 0 < r) :
    Continuous (perimeterPoint c r) := by
  unfold perimeterPoint
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      intro s hs
      change s = 6 * r at hs
      subst hs
      ext <;> simp <;> ring
    · intro s hs
      change s = 4 * r at hs
      subst hs
      rw [if_pos (by linarith)]
      ext <;> simp <;> ring
  · intro s hs
    change s = 2 * r at hs
    subst hs
    rw [if_pos (by linarith)]
    ext <;> simp <;> ring

theorem perimeterPoint_zero (c : ℝ × ℝ) (hr : 0 < r) :
    perimeterPoint c r 0 = (c.1 - r, c.2 - r) := by
  simp [perimeterPoint, hr.le]

theorem perimeterPoint_period (c : ℝ × ℝ) (hr : 0 < r) :
    perimeterPoint c r (8 * r) = (c.1 - r, c.2 - r) := by
  have h1 : ¬ (8 * r ≤ 2 * r) := by linarith
  have h2 : ¬ (8 * r ≤ 4 * r) := by linarith
  have h3 : ¬ (8 * r ≤ 6 * r) := by linarith
  simp only [perimeterPoint, h1, h2, h3, if_false]
  ext <;> simp <;> ring

theorem perimeterPoint_mem_sphere (c : ℝ × ℝ) (hr : 0 < r) {s : ℝ}
    (hs : s ∈ Icc 0 (8 * r)) : perimeterPoint c r s ∈ sphere c r := by
  obtain ⟨h0, h8⟩ := hs
  have mx (u v : ℝ) : max u v = r ↔ (u = r ∧ v ≤ r) ∨ (v = r ∧ u ≤ r) := by
    rw [max_eq_iff]
    grind only
  rw [mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq, mx]
  unfold perimeterPoint
  split_ifs <;> simp only [Prod.fst, Prod.snd] <;> rw [abs_eq hr.le, abs_le, abs_eq hr.le, abs_le]
    <;> grind only

theorem squareKey_perimeterPoint (c : ℝ × ℝ) (hr : 0 < r) {s : ℝ}
    (hs : s ∈ Ico 0 (8 * r)) :
    squareKey c r (perimeterPoint c r s) = perimeterKey c r s := by
  obtain ⟨h0, h8⟩ := hs
  unfold perimeterPoint perimeterKey
  split_ifs with h1 h2 h3 <;> simp only [squareKey, Prod.fst, Prod.snd] <;> split_ifs <;>
    first | rfl | (exfalso; grind only)

theorem perimeterKey_lt (c : ℝ × ℝ) (hr : 0 < r) {s t : ℝ} (hs : s ∈ Ico 0 (8 * r))
    (ht : t ∈ Ico 0 (8 * r)) (hst : s < t) : perimeterKey c r s < perimeterKey c r t := by
  obtain ⟨hs0, hs8⟩ := hs
  obtain ⟨ht0, ht8⟩ := ht
  unfold perimeterKey
  split_ifs <;> simp only [Prod.Lex.toLex_lt_toLex, Prod.fst, Prod.snd, Nat.reduceLT,
    true_and, false_and, or_false, false_or, or_true, true_or] <;> first | linarith | grind only

/-- The key is strictly increasing along the parametrization on one period. -/
theorem squareKey_perimeterPoint_lt_iff (c : ℝ × ℝ) (hr : 0 < r) {s t : ℝ}
    (hs : s ∈ Ico 0 (8 * r)) (ht : t ∈ Ico 0 (8 * r)) :
    squareKey c r (perimeterPoint c r s) < squareKey c r (perimeterPoint c r t) ↔ s < t := by
  rw [squareKey_perimeterPoint c hr hs, squareKey_perimeterPoint c hr ht]
  constructor
  · intro h
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · exact lt_asymm h (perimeterKey_lt c hr ht hs hlt)
    · subst heq
      exact lt_irrefl _ h
  · exact perimeterKey_lt c hr hs ht

theorem perimeterPoint_injOn (c : ℝ × ℝ) (hr : 0 < r) :
    InjOn (perimeterPoint c r) (Ico 0 (8 * r)) := by
  intro s hs t ht h
  by_contra ne
  rcases lt_or_gt_of_ne ne with hlt | hlt
  · have := (squareKey_perimeterPoint_lt_iff c hr hs ht).2 hlt
    rw [h] at this
    exact lt_irrefl _ this
  · have := (squareKey_perimeterPoint_lt_iff c hr ht hs).2 hlt
    rw [h] at this
    exact lt_irrefl _ this

/-- Every perimeter point is reached once per period. -/
theorem perimeterPoint_surj (c : ℝ × ℝ) (hr : 0 < r) {m : ℝ × ℝ} (hm : m ∈ sphere c r) :
    ∃ s ∈ Ico 0 (8 * r), perimeterPoint c r s = m := by
  have mx (u v : ℝ) : max u v = r ↔ (u = r ∧ v ≤ r) ∨ (v = r ∧ u ≤ r) := by
    rw [max_eq_iff]
    grind only
  rw [mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq, mx, abs_eq hr.le, abs_le,
    abs_eq hr.le, abs_le] at hm
  by_cases bottom : m.2 = c.2 - r
  · refine ⟨m.1 - (c.1 - r), ⟨by grind only, by grind only⟩, ?_⟩
    have : m.1 - (c.1 - r) ≤ 2 * r := by grind only
    simp only [perimeterPoint, this, if_true]
    ext <;> simp [bottom]
  by_cases right : m.1 = c.1 + r
  · refine ⟨2 * r + (m.2 - (c.2 - r)), ⟨by grind only, by grind only⟩, ?_⟩
    have h1 : ¬ (2 * r + (m.2 - (c.2 - r)) ≤ 2 * r) := by grind only
    have h2 : 2 * r + (m.2 - (c.2 - r)) ≤ 4 * r := by grind only
    simp only [perimeterPoint, h1, h2, if_true, if_false]
    ext <;> simp [right] <;> ring
  by_cases top : m.2 = c.2 + r
  · refine ⟨4 * r + (c.1 + r - m.1), ⟨by grind only, by grind only⟩, ?_⟩
    have h1 : ¬ (4 * r + (c.1 + r - m.1) ≤ 2 * r) := by grind only
    have h2 : ¬ (4 * r + (c.1 + r - m.1) ≤ 4 * r) := by grind only
    have h3 : 4 * r + (c.1 + r - m.1) ≤ 6 * r := by grind only
    simp only [perimeterPoint, h1, h2, h3, if_true, if_false]
    ext <;> simp [top] <;> ring
  have left : m.1 = c.1 - r := by grind only
  refine ⟨6 * r + (c.2 + r - m.2), ⟨by grind only, by grind only⟩, ?_⟩
  have h1 : ¬ (6 * r + (c.2 + r - m.2) ≤ 2 * r) := by grind only
  have h2 : ¬ (6 * r + (c.2 + r - m.2) ≤ 4 * r) := by grind only
  have h3 : ¬ (6 * r + (c.2 + r - m.2) ≤ 6 * r) := by grind only
  simp only [perimeterPoint, h1, h2, h3, if_false]
  ext <;> simp [left] <;> ring

/-- Local inverse continuity of the parametrization: perimeter points close to
`perimeterPoint s₀` have parameters close to `s₀` modulo the period. -/
theorem perimeterPoint_local (c : ℝ × ℝ) (hr : 0 < r) {s₀ : ℝ} (hs₀ : s₀ ∈ Ico 0 (8 * r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ m ∈ sphere c r, dist m (perimeterPoint c r s₀) < η →
      ∃ s ∈ Ico 0 (8 * r), perimeterPoint c r s = m ∧
        (|s - s₀| < ε ∨ |s - s₀ - 8 * r| < ε ∨ |s - s₀ + 8 * r| < ε) := by
  let J : Set ℝ := Icc 0 (8 * r) ∩ ({s | ε ≤ |s - s₀|} ∩ ({s | ε ≤ |s - s₀ - 8 * r|} ∩
    {s | ε ≤ |s - s₀ + 8 * r|}))
  have closedJ : IsCompact J := by
    apply isCompact_Icc.inter_right
    refine (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le continuous_const (by fun_prop)))
  have compactK : IsCompact (perimeterPoint c r '' J) :=
    closedJ.image (perimeterPoint_continuous c hr)
  have notin : perimeterPoint c r s₀ ∉ perimeterPoint c r '' J := by
    rintro ⟨s, ⟨hs, h1, h2, h3⟩, heq⟩
    simp only [mem_setOf_eq] at h1 h2 h3
    rcases hs.2.lt_or_eq with hlt | h8
    · have := perimeterPoint_injOn c hr ⟨hs.1, hlt⟩ hs₀ heq
      subst this
      simp at h1
      linarith
    · subst h8
      rw [perimeterPoint_period c hr, ← perimeterPoint_zero c hr] at heq
      have := perimeterPoint_injOn c hr ⟨le_rfl, by linarith⟩ hs₀ heq
      rw [← this] at h2
      simp at h2
      linarith
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp compactK.isClosed.isOpen_compl _ notin
  refine ⟨η, hη, fun m hm hd => ?_⟩
  obtain ⟨s, hs, rfl⟩ := perimeterPoint_surj c hr hm
  refine ⟨s, hs, rfl, ?_⟩
  by_contra hfar
  push_neg at hfar
  exact hball (mem_ball.mpr hd) ⟨s, ⟨⟨hs.1, hs.2.le⟩, hfar.1, hfar.2.1, hfar.2.2⟩, rfl⟩

end FractionalPlanar.Recursion
