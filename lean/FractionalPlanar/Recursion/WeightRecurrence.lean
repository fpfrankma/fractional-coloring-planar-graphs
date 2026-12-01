import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FractionalPlanar.Recursion

/-- The scalar certificate data from the recursion. At each lift there
are four copies and the added contributions are 8d to the cap and 27d to the
total. These recurrences alone do not assert graph certificate validity. -/
noncomputable def certificateData : Nat → ℝ × ℝ × ℝ
  | 0 => (1, 2, 6)
  | j+1 =>
    let (d, cap, total) := certificateData j
    (3*d, 4*cap + 8*d, 4*total + 27*d)

/-- C5, arithmetic of the lower-bound formula: the proposed certificate
recurrences yield “(33·4^j−27·3^j)/(10·4^j−8·3^j)” as total divided by cap. -/
theorem certificateData_closed (j : Nat) :
    certificateData j =
      (3^j, 10*4^j - 8*3^j, 33*4^j - 27*3^j) := by
  induction j with
  | zero => norm_num [certificateData]
  | succ j ih =>
    simp only [certificateData, ih, pow_succ]
    congr 1
    · ring
    · congr 1 <;> ring

/-- Numeric step of the weighted proof. The aggregate inequalities summarize
the two path computations and the four smaller weighted certificates.
This lemma is independent of the derivation of those inequalities in a graph. -/
theorem lift_weight_bound (d cap overlap added copies oldWeight : ℝ)
    (hd : 0 ≤ d) (paths : 3*overlap + added ≤ 8 + copies)
    (subcertificates : oldWeight + d*copies ≤ 4*cap) :
    oldWeight + d*added + (3*d)*overlap ≤ 4*cap + 8*d := by
  have hlift := mul_le_mul_of_nonneg_left paths hd
  linarith only [hlift, subcertificates]

end FractionalPlanar.Recursion
