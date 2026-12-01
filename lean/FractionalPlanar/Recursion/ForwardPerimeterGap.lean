import FractionalPlanar.Recursion.PerimeterOrbit

namespace FractionalPlanar.Recursion
open Set Metric

private theorem stepSize (s : Finset ℝ) : ∃ e : ℝ, 0 < e ∧ ∀ z ∈ s, 0 < z → e < z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | insert z s _ ih =>
    obtain ⟨e, he, hs⟩ := ih
    by_cases hz : 0 < z
    · refine ⟨min e (z/2), lt_min he (by positivity), ?_⟩
      intro w hw hw'
      rcases Finset.mem_insert.mp hw with rfl | h
      · exact lt_of_le_of_lt (min_le_right ..) (by linarith)
      · exact lt_of_le_of_lt (min_le_left ..) (hs _ h hw')
    · refine ⟨e, he, ?_⟩
      intro w hw hw'
      rcases Finset.mem_insert.mp hw with rfl | h
      · contradiction
      · exact hs _ h hw'

set_option maxHeartbeats 250000 in
/-- “Construct marks in the actual perimeter gaps.” From any port go strictly
forward on its square, staying before every port of larger key. At the last
port this chooses the part of the wrapping gap before the cut in the order.
With a single port the same strict inequality separates the mark from it. -/
theorem exists_forward_perimeter_mark {A : Type} [Finite A] (c : ℝ × ℝ) {r : ℝ}
    (hr : 0 < r) (p : A → ℝ × ℝ) (rad : ∀ i, p i ∈ sphere c r) (i : A) :
    ∃ m ∈ sphere c r, squareKey c r (p i) < squareKey c r m ∧
      (∀ j, squareKey c r (p i) < squareKey c r (p j) → squareKey c r m < squareKey c r (p j)) ∧
      m ∉ range p := by
  classical
  letI := Fintype.ofFinite A
  let x := (p i).1
  let y := (p i).2
  let L := c.1 - r
  let R := c.1 + r
  let B := c.2 - r
  let T := c.2 + r
  let S : Finset ℝ := {R-x, T-y, x-L, y-B}
  let f (j : A) : Finset ℝ := {(p j).1-x, (p j).2-y, x-(p j).1, y-(p j).2}
  obtain ⟨e, he, small⟩ := stepSize (S ∪ Finset.univ.biUnion f)
  have lim (z) (h : z ∈ S) := small z (Finset.mem_union_left _ h)
  have sep (j : A) (z) (h : z ∈ f j) := small z (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩))
  have mx (u v : ℝ) : max u v = r ↔ (u = r ∧ v ≤ r) ∨ (v = r ∧ u ≤ r) := by
    rw [max_eq_iff]
    grind only
  have box (j : A) := rad j
  simp only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, mx, abs_le,
    abs_eq (le_of_lt hr)] at box
  have bi := box i
  simp only [← show x = (p i).1 from rfl, ← show y = (p i).2 from rfl] at bi
  let m : ℝ × ℝ := if y = B ∧ x < R then (x+e,y)
    else if x = R ∧ y < T then (x,y+e)
    else if y = T ∧ L < x then (x-e,y) else (x,y-e)
  have h₁ := lim (R-x) (by simp [S])
  have h₂ := lim (T-y) (by simp [S])
  have h₃ := lim (x-L) (by simp [S])
  have h₄ := lim (y-B) (by simp [S])
  dsimp [L,R,T,B] at h₁ h₂ h₃ h₄
  have mi : m ∈ sphere c r := by
    simp only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, mx, abs_le, abs_eq hr.le]
    simp only [m,L,R,T,B]
    split_ifs <;> simp only [Prod.fst, Prod.snd] <;> grind only
  have later : squareKey c r (p i) < squareKey c r m := by
    simp only [squareKey, m, L,R,T,B, ← show x = (p i).1 from rfl, ← show y = (p i).2 from rfl]
    grind only [= Prod.Lex.toLex_lt_toLex]
  have before (j) (h : squareKey c r (p i) < squareKey c r (p j)) :
      squareKey c r m < squareKey c r (p j) := by
    have bj := box j
    have a := sep j ((p j).1-x) (by simp [f])
    have b := sep j ((p j).2-y) (by simp [f])
    have d := sep j (x-(p j).1) (by simp [f])
    have g := sep j (y-(p j).2) (by simp [f])
    have key : squareKey c r m =
        (if y = B ∧ x < R then toLex (0, toLex (x+e,y))
         else if x = R ∧ y < T then toLex (1, toLex (y+e,x))
         else if y = T ∧ L < x then toLex (2, toLex (-(x-e),y))
         else toLex (3, toLex (-(y-e),x))) := by
      clear h a b d g bj later mi small lim sep rad box
      simp only [m,L,R,T,B]
      split_ifs <;> simp only [squareKey, Prod.fst, Prod.snd] <;>
        split_ifs <;> first | rfl | exfalso; grind only
    clear later mi small lim sep rad box
    rw [key]
    clear key
    simp only [L,R,T,B]
    split_ifs <;>
      simp only [squareKey, ← show x = (p i).1 from rfl,
        ← show y = (p i).2 from rfl] at h ⊢ <;>
      split_ifs at h ⊢ <;>
      simp only [Prod.Lex.toLex_lt_toLex, Prod.fst, Prod.snd,
        Nat.reduceLT, true_and, false_and, or_false, false_or, or_true] at h ⊢ <;>
      grind only
  refine ⟨m, mi, later, before, ?_⟩
  rintro ⟨j, hj⟩
  rw [← hj] at later
  simpa [hj] using before j later

end FractionalPlanar.Recursion
