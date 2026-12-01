import Mathlib.Analysis.Complex.Convex
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace FractionalPlanar

open Set

/-- The trace of a straight-line graph drawing, including isolated vertices. -/
def straightLineTrace {V : Type} (G : SimpleGraph V) (point : V → ℂ) : Set ℂ :=
  range point ∪ {z | ∃ u v, G.Adj u v ∧ z ∈ segment ℝ (point u) (point v)}

/-- A straight-line realization with every vertex on the frontier of an unbounded
complementary component. The chord conditions express a plane drawing: vertex
images are distinct, edges avoid other vertices, and any two different edges
meet only at a common endpoint. This witnesses outerplanarity in the standard
geometric sense. The converse, that an arbitrary outerplane embedding admits
such a straight-line drawing, is not proved here. -/
def HasOuterplaneDrawing {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (point : V → ℂ) (outside : ℂ),
    Function.Injective point ∧
    (∀ ⦃u v w⦄, G.Adj u v → w ≠ u → w ≠ v →
      point w ∉ segment ℝ (point u) (point v)) ∧
    (∀ ⦃u v w z⦄, G.Adj u v → G.Adj w z →
      u ≠ w → u ≠ z → v ≠ w → v ≠ z →
      Disjoint (segment ℝ (point u) (point v)) (segment ℝ (point w) (point z))) ∧
    (∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → v ≠ w →
      segment ℝ (point u) (point v) ∩ segment ℝ (point u) (point w) = {point u}) ∧
    outside ∉ straightLineTrace G point ∧
    (let exterior := connectedComponentIn (straightLineTrace G point)ᶜ outside
     ¬ Bornology.IsBounded exterior ∧ ∀ v, point v ∈ frontier exterior)

end FractionalPlanar
