import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.SplitIfs

namespace FractionalPlanar.Recursion

/-- Counterclockwise perimeter key, starting at the bottom left. The bottom
owns both its corners; the right owns the top right; the top owns the top left.
The last coordinate makes the key injective even off the boundary. -/
noncomputable def squareKey (c : ℝ × ℝ) (r : ℝ) (p : ℝ × ℝ) :
    ℕ ×ₗ (ℝ ×ₗ ℝ) :=
  if p.2 = c.2 - r then toLex (0, toLex (p.1, p.2))
  else if p.1 = c.1 + r then toLex (1, toLex (p.2, p.1))
  else if p.2 = c.2 + r then toLex (2, toLex (-p.1, p.2))
  else toLex (3, toLex (-p.2, p.1))

/-- "Derive local cyclic orders ... on the max-metric squares": wrapping
the perimeter keys distinguishes every pair of different points. -/
theorem squareKey_injective (c : ℝ × ℝ) (r : ℝ) :
    Function.Injective (squareKey c r) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  unfold squareKey at h
  split_ifs at h <;> simp_all [toLex_inj, Prod.mk.injEq]

end FractionalPlanar.Recursion
