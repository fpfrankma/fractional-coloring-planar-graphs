import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum
import FractionalPlanar.WeightedIndependence

namespace FractionalPlanar.FractionalColoring

variable {V : Type*}
open scoped BigOperators

abbrev Color (V : Type*) := ℝ × (V → Bool)

def paletteCost (colors : List (Color V)) : ℝ := (colors.map Prod.fst).sum

def vertexCover (colors : List (Color V)) (v : V) : ℝ :=
  (colors.map fun c => if c.2 v then c.1 else 0).sum

/-- Feasible values of the standard independent-set LP for the fractional
chromatic number of a graph on finite support. Each vertex needs at least one
unit of coverage. Repeated classes can be combined by adding coefficients.
If adjacency is supported on the listed vertices, restricting each Boolean
indicator to those vertices preserves all constraints and the objective.
The equivalence with ordinary multicoloring is in `FractionalPlanar.Multicoloring`. -/
def costs (vertices : List V) (adj : V → V → Bool) : Set ℝ :=
  {r | ∃ colors : List (Color V),
    (∀ c ∈ colors, 0 ≤ c.1 ∧
      WeightedIndependence.Independent adj c.2) ∧
    (∀ v ∈ vertices, 1 ≤ vertexCover colors v) ∧ paletteCost colors = r}

noncomputable def number (vertices : List V) (adj : V → V → Bool) : ℝ :=
  sInf (costs vertices adj)

variable [DecidableEq V]

theorem weighted_cover (vertices : List V) (weight : V → Nat) (colors : List (Color V)) :
    (∑ v ∈ vertices.toFinset, (weight v : ℝ) * vertexCover colors v) =
      (colors.map fun c => c.1 * (WeightedIndependence.weightOf vertices weight c.2 : ℝ)).sum := by
  calc
    _ = ∑ v ∈ vertices.toFinset, (colors.map fun c =>
      if c.2 v then c.1 * (weight v : ℝ) else 0).sum := by
      apply Finset.sum_congr rfl
      intro v _
      induction colors with
      | nil => simp [vertexCover]
      | cons c cs ih =>
        simp only [vertexCover, List.map_cons, List.sum_cons] at ih ⊢
        rw [mul_add, ih]
        cases c.2 v <;> simp [mul_comm]
    _ = _ := by
      rw [WeightedIndependence.sum_list_swap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c _
      unfold WeightedIndependence.weightOf
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      cases c.2 v <;> simp

/-- A vertex weighting of total W with independent weight at most M gives
a lower bound of W/M on every feasible fractional coloring. -/
theorem costs_lower (vertices : List V) (adj : V → V → Bool) (weight : V → Nat)
    (M : Nat) (hM : 0 < M)
    (cap : ∀ f, WeightedIndependence.Independent adj f →
      WeightedIndependence.weightOf vertices weight f ≤ M)
    {r : ℝ} (hr : r ∈ costs vertices adj) :
    (WeightedIndependence.totalWeight vertices weight : ℝ) / M ≤ r := by
  obtain ⟨colors, hc, hv, hcost⟩ := hr
  have hweight : (∑ v ∈ vertices.toFinset, (weight v : ℝ)) =
      (WeightedIndependence.totalWeight vertices weight : ℝ) := by
    simp [WeightedIndependence.totalWeight, Nat.cast_sum]
  have hcover : (WeightedIndependence.totalWeight vertices weight : ℝ) ≤
      ∑ v ∈ vertices.toFinset, (weight v : ℝ) * vertexCover colors v := by
    rw [← hweight]
    apply Finset.sum_le_sum
    intro v h
    simpa using mul_le_mul_of_nonneg_left (hv v (List.mem_toFinset.mp h))
      (Nat.cast_nonneg (α := ℝ) (weight v))
  have hsum : (colors.map fun c => c.1 * (WeightedIndependence.weightOf vertices weight c.2 : ℝ)).sum ≤
      (M : ℝ) * paletteCost colors := by
    clear hv hcost hcover
    induction colors with
    | nil => simp [paletteCost]
    | cons c cs ih =>
      have hcur := hc c List.mem_cons_self
      have hcap : (WeightedIndependence.weightOf vertices weight c.2 : ℝ) ≤ M := by
        exact_mod_cast cap c.2 hcur.2
      have hstep := mul_le_mul_of_nonneg_left hcap hcur.1
      simp only [paletteCost, List.map_cons, List.sum_cons] at ih ⊢
      rw [mul_add]
      exact add_le_add (by simpa [mul_comm] using hstep) (ih fun a ha => hc a (by simp [ha]))
  rw [weighted_cover vertices weight] at hcover
  rw [hcost] at hsum
  apply (div_le_iff₀ (by exact_mod_cast hM : (0 : ℝ) < M)).2
  simpa [mul_comm] using hcover.trans hsum

/-- The weight bound also applies to the LP infimum when there is a
feasible coloring. -/
theorem number_lower (vertices : List V) (adj : V → V → Bool) (weight : V → Nat)
    (M : Nat) (hM : 0 < M) (feasible : (costs vertices adj).Nonempty)
    (cap : ∀ f, WeightedIndependence.Independent adj f →
      WeightedIndependence.weightOf vertices weight f ≤ M) :
    (WeightedIndependence.totalWeight vertices weight : ℝ) / M ≤ number vertices adj :=
  le_csInf feasible fun _ hr => costs_lower vertices adj weight M hM cap hr

end FractionalPlanar.FractionalColoring
