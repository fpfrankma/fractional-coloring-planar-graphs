import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace FractionalPlanar.Recursion

open Filter
open scoped Topology

noncomputable def ratio (j : Nat) : ℝ :=
  (33 * 4^j - 27 * 3^j) / (10 * 4^j - 8 * 3^j)

private theorem ratio_normalized (j : Nat) :
    ratio j = (33 - 27 * (3 / 4 : ℝ)^j) / (10 - 8 * (3 / 4 : ℝ)^j) := by
  have h4 : (4 : ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  have heq (a b : ℝ) :
      (a - b * (3 / 4 : ℝ)^j) * 4^j = a * 4^j - b * 3^j := by
    rw [div_pow, sub_mul, mul_assoc, div_mul_cancel₀ _ h4]
  unfold ratio
  rw [← heq 33 27, ← heq 10 8, mul_div_mul_right _ _ h4]

/-- “33/10 is the supremum for this particular sequence.” Each finite-depth
ratio is strictly below the limit. -/
theorem ratio_lt_limit (j : ℕ) : ratio j < (33 / 10 : ℝ) := by
  rw [ratio_normalized]
  have hpow : 0 < (3 / 4 : ℝ)^j := by positivity
  have hpow' : (3 / 4 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hden : 0 < 10 - 8 * (3 / 4 : ℝ)^j := by linarith
  apply (div_lt_iff₀ hden).mpr
  linarith

/-- C4 and C5, limit part: the ratios
“(33·4^j−27·3^j)/(10·4^j−8·3^j)” tend to 33/10. -/
theorem ratio_tendsto : Tendsto ratio atTop (𝓝 (33 / 10 : ℝ)) := by
  have h : Tendsto (fun j : Nat => (3 / 4 : ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnum : Tendsto (fun j : Nat => 33 - 27 * (3 / 4 : ℝ)^j) atTop (𝓝 33) := by
    simpa using tendsto_const_nhds.sub (h.const_mul 27)
  have hden : Tendsto (fun j : Nat => 10 - 8 * (3 / 4 : ℝ)^j) atTop (𝓝 10) := by
    simpa using tendsto_const_nhds.sub (h.const_mul 8)
  rw [show ratio = (fun j : Nat =>
    (33 - 27 * (3 / 4 : ℝ)^j) / (10 - 8 * (3 / 4 : ℝ)^j)) from
    funext ratio_normalized]
  exact hnum.div hden (by norm_num)

/-- C5, conditional supremum inference: a bounded-above set of values
containing a member above each claimed ratio has supremum at least 33/10. -/
theorem ratio_le_sSup (values : Set ℝ) (bounded : BddAbove values)
    (witness : ∀ j, ∃ r ∈ values, ratio j ≤ r) : (33 / 10 : ℝ) ≤ sSup values := by
  apply le_of_tendsto ratio_tendsto
  exact Filter.Eventually.of_forall fun j =>
    let ⟨_, hr, hle⟩ := witness j
    hle.trans (le_csSup bounded hr)

/-- “33/10 is the supremum for this particular sequence.” The real supremum of
the exact ratios exists because they are bounded above by 33/10. -/
theorem ratio_supremum : sSup (Set.range ratio) = (33 / 10 : ℝ) := by
  have upper : ∀ r ∈ Set.range ratio, r ≤ (33 / 10 : ℝ) := by
    rintro _ ⟨j, rfl⟩
    exact (ratio_lt_limit j).le
  exact le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ upper)
    (ratio_le_sSup _ ⟨_, upper⟩ fun j => ⟨_, ⟨j, rfl⟩, le_rfl⟩)

end FractionalPlanar.Recursion
