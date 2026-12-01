import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinates for a cyclic order cut at the omitted point. -/

namespace FractionalPlanar.Recursion

/-- Inverse stereographic parametrization of the unit circle in the Euclidean plane ℂ.
The omitted point is (0, -1). Reading increasing parameters traverses the circle
clockwise from the omitted point, so integer ranks can be used directly. -/
noncomputable def circlePoint (t : ℝ) : ℂ :=
  ⟨2 * t / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2)⟩

private theorem denom_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

/-- “Place the resulting order on the unit circle.” The inverse chart recovers the rank
and certifies the order and distinctness of the placement. -/
theorem circle_placement (t : ℝ) :
    ‖circlePoint t‖ = 1 ∧ 0 < 1 + (circlePoint t).im ∧
      (circlePoint t).re / (1 + (circlePoint t).im) = t := by
  have hd := denom_pos t
  have hy : 1 + (circlePoint t).im = 2 / (1 + t ^ 2) := by
    change 1 + (1 - t ^ 2) / (1 + t ^ 2) = _
    field_simp
    ring
  refine ⟨?_, hy ▸ div_pos (by norm_num) hd, ?_⟩
  · have hn : ‖circlePoint t‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change (2 * t / (1 + t ^ 2)) * (2 * t / (1 + t ^ 2)) +
        ((1 - t ^ 2) / (1 + t ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2)) = 1
      field_simp
      ring
    nlinarith [norm_nonneg (circlePoint t)]
  · rw [hy]
    change (2 * t / (1 + t ^ 2)) / (2 / (1 + t ^ 2)) = _
    field_simp

/-- “Place the resulting order on the unit circle.” Distinct parameters have distinct images. -/
theorem circlePoint_injective : Function.Injective circlePoint := by
  intro a b h
  simpa only [(circle_placement a).2.2, (circle_placement b).2.2] using
    congrArg (fun z : ℂ => z.re / (1 + z.im)) h

/-- “Place the resulting order on the unit circle.” For any injective integer ranking,
the circle placement is injective and the chart gives back the rank order. This applies
in particular to any finite order with the bounded ranks of `CyclicOrder`. -/
theorem ranked_circle_placement {V : Type} (rank : V → Int) (hr : Function.Injective rank) :
    Function.Injective (fun v => circlePoint (rank v)) ∧
      (∀ v, ‖circlePoint (rank v)‖ = 1) ∧
      (∀ v w, rank v < rank w ↔
        (circlePoint (rank v)).re / (1 + (circlePoint (rank v)).im) <
          (circlePoint (rank w)).re / (1 + (circlePoint (rank w)).im)) := by
  refine ⟨fun _ _ h => hr (Int.cast_injective (circlePoint_injective h)),
    fun v => (circle_placement (rank v)).1, ?_⟩
  intro v w
  rw [(circle_placement (rank v)).2.2, (circle_placement (rank w)).2.2, Int.cast_lt]

end FractionalPlanar.Recursion
