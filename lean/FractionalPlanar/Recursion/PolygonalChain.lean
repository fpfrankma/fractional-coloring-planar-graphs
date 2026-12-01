import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic

/-! # Polygonal chains given by vertex lists

The trace of a polygonal chain is the union of the closed segments between
consecutive vertices of its list. -/

namespace FractionalPlanar.Recursion
open Set

/-- Blueprint notation `chainSet L := ⋃ i, segment ℝ L[i] L[i+1]` over
consecutive pairs, as a structural recursion on the vertex list. -/
def chainSet : List (ℝ × ℝ) → Set (ℝ × ℝ)
  | [] => ∅
  | [_] => ∅
  | x :: y :: rest => segment ℝ x y ∪ chainSet (y :: rest)

@[simp] theorem chainSet_nil : chainSet [] = ∅ := rfl

@[simp] theorem chainSet_singleton (x : ℝ × ℝ) : chainSet [x] = ∅ := rfl

@[simp] theorem chainSet_cons_cons (x y : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    chainSet (x :: y :: rest) = segment ℝ x y ∪ chainSet (y :: rest) := rfl

/-- Prepending a vertex adds the segment to the former head. -/
theorem chainSet_cons (x : ℝ × ℝ) (L : List (ℝ × ℝ)) (h : L ≠ []) :
    chainSet (x :: L) = segment ℝ x (L.head h) ∪ chainSet L := by
  cases L with
  | nil => exact (h rfl).elim
  | cons y rest => rfl

/-- Appending a vertex adds the segment from the former last vertex. -/
theorem chainSet_append_singleton (L : List (ℝ × ℝ)) (h : L ≠ []) (z : ℝ × ℝ) :
    chainSet (L ++ [z]) = chainSet L ∪ segment ℝ (L.getLast h) z := by
  induction L with
  | nil => exact (h rfl).elim
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y rest' =>
      have ih' := ih (List.cons_ne_nil _ _)
      simp only [List.cons_append] at ih' ⊢
      rw [chainSet_cons_cons, chainSet_cons_cons, ih', List.getLast_cons_cons, union_assoc]

/-- The chain of a two-element list is a single segment. -/
theorem chainSet_pair (x y : ℝ × ℝ) : chainSet [x, y] = segment ℝ x y := by
  simp

/-- Every vertex of a chain with at least two vertices lies on the chain. -/
theorem mem_chainSet_of_mem {L : List (ℝ × ℝ)} (hL : 2 ≤ L.length) {x : ℝ × ℝ}
    (hx : x ∈ L) : x ∈ chainSet L := by
  induction L with
  | nil => simp at hx
  | cons y rest ih =>
    cases rest with
    | nil => simp at hL
    | cons z rest' =>
      rw [chainSet_cons_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl (left_mem_segment ℝ _ _)
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact Or.inl (right_mem_segment ℝ _ _)
        · cases rest' with
          | nil => simp at hx''
          | cons w rest'' =>
            exact Or.inr (ih (by simp) hx')

end FractionalPlanar.Recursion
