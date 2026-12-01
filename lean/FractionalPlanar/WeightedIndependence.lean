import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace FractionalPlanar.WeightedIndependence

open scoped BigOperators

variable {V : Type*}

def Independent (adj : V → V → Bool) (f : V → Bool) : Prop :=
  ∀ u v, adj u v = true → f u = true → f v = false

def weightOf [DecidableEq V] (vertices : List V) (weight : V → Nat) (f : V → Bool) : Nat :=
  ∑ v ∈ vertices.toFinset, if f v then weight v else 0

def totalWeight [DecidableEq V] (vertices : List V) (weight : V → Nat) : Nat :=
  ∑ v ∈ vertices.toFinset, weight v

theorem sum_list_swap {ι M : Type*} [AddCommMonoid M] (vs : Finset ι)
    {α : Type*} (rows : List α) (F : α → ι → M) :
    (∑ v ∈ vs, (rows.map fun r => F r v).sum) =
      (rows.map fun r => ∑ v ∈ vs, F r v).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

end FractionalPlanar.WeightedIndependence
