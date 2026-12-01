import FractionalPlanar.WeightedIndependence
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import FractionalPlanar.Recursion.Data
import FractionalPlanar.IndexMask

namespace FractionalPlanar.Recursion

set_option maxRecDepth 8192

def vertices : List Nat := List.range 218

def edgeKey (u v : Nat) : Nat := 218 * u + v

theorem encodedEdges_eq : encodedEdges = indexMask (edges.map fun (u,v) => edgeKey u v) := by
  decide +kernel

theorem edges_valid :
    (edges.all fun (u,v) => decide (u < v ∧ v < 218)) = true := by
  decide +kernel

def adj (u v : Nat) : Bool :=
  if max u v < 218 then encodedEdges.testBit (edgeKey (min u v) (max u v)) else false

theorem adj_iff (u v : Nat) :
    adj u v = true ↔ (min u v, max u v) ∈ edges := by
  unfold adj
  split
  · rename_i hmax
    rw [encodedEdges_eq, testBit_indexMask, List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩, hm, hk⟩
      have hv := of_decide_eq_true (List.all_eq_true.mp edges_valid (a,b) hm)
      change 218 * a + b = 218 * min u v + max u v at hk
      have h₁ : a = min u v := by omega
      have h₂ : b = max u v := by omega
      simpa [h₁,h₂] using hm
    · intro hm
      exact ⟨_, hm, rfl⟩
  · rename_i hmax
    constructor
    · simp
    · intro hm
      exact False.elim (hmax (of_decide_eq_true
        (List.all_eq_true.mp edges_valid _ hm)).2)

abbrev independent := WeightedIndependence.Independent adj

def weight (v : Nat) : Nat := weightData[v]?.getD 0

def capRowOK (selected : Bool) (row : Nat × Nat × List Nat) : Bool :=
  row.2.2.sublists.all fun s =>
    !(s.all fun u => (!adj u apex || !selected) &&
      (u != apex || selected) && s.all fun v => !adj u v) ||
    decide (s.length ≤ row.2.1)

theorem capRow_sound (selected : Bool) (f : Nat → Bool)
    (hf : independent f) (hx : f apex = selected)
    (row : Nat × Nat × List Nat) (h : capRowOK selected row = true) :
    (row.2.2.toFinset.filter fun v => f v = true).card ≤ row.2.1 := by
  let s := row.2.2.filter f
  have hs : s ∈ row.2.2.sublists := List.mem_sublists.mpr List.filter_sublist
  have hm : ∀ v ∈ s, f v = true := fun _ hv => (List.mem_filter.mp hv).2
  have ha : (s.all fun u => (!adj u apex || !selected) &&
      (u != apex || selected) && s.all fun v => !adj u v) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    have hu' := hm u hu
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Bool.and_eq_true_iff.mpr
      constructor
      · cases he : adj u apex <;> simp
        have := hf u apex he hu'
        simp [← hx, this]
      · by_cases he : u = apex
        · simp [he, ← hx, he ▸ hu']
        · simp [he]
    · apply List.all_eq_true.mpr
      intro v hv
      cases he : adj u v
      · rfl
      · exact Bool.noConfusion ((hf u v he hu').symm.trans (hm v hv))
  have hh := List.all_eq_true.mp h s hs
  simp only [ha, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hh
  calc
    _ = s.toFinset.card := by
      congr 1
      ext v
      simp [s]
    _ ≤ s.length := List.toFinset_card_le s
    _ ≤ _ := hh

def rowCoeff (row : Nat × Nat × List Nat) (v : Nat) : Nat :=
  if row.2.2.contains v then row.1 else 0

def capOK (selected : Bool) (rows : List (Nat × Nat × List Nat)) (bound : Nat) : Bool :=
  rows.all (capRowOK selected) &&
    vertices.all (fun v => decide (weight v ≤ (rows.map fun r => rowCoeff r v).sum)) &&
    decide ((rows.map fun r => r.1 * r.2.1).sum ≤ bound)

abbrev independentWeight := WeightedIndependence.weightOf vertices weight

theorem cap_sound (selected : Bool) (f : Nat → Bool) (hf : independent f)
    (hx : f apex = selected) (rows : List (Nat × Nat × List Nat)) (bound : Nat)
    (h : capOK selected rows bound = true) : independentWeight f ≤ bound := by
  have ⟨hpair, htotal⟩ := Bool.and_eq_true_iff.mp h
  have ⟨hrows, hcoef⟩ := Bool.and_eq_true_iff.mp hpair
  let vs := vertices.toFinset
  calc
    independentWeight f ≤ ∑ v ∈ vs, (rows.map fun r => if f v then rowCoeff r v else 0).sum := by
      apply Finset.sum_le_sum
      intro v hv
      have hc := of_decide_eq_true (List.all_eq_true.mp hcoef v (List.mem_toFinset.mp hv))
      cases hv' : f v
      · simp
      · simpa [hv'] using hc
    _ = (rows.map fun r => ∑ v ∈ vs, if f v then rowCoeff r v else 0).sum :=
      WeightedIndependence.sum_list_swap vs rows _
    _ ≤ (rows.map fun r => r.1 * r.2.1).sum := by
      have each : ∀ r ∈ rows, (∑ v ∈ vs, if f v then rowCoeff r v else 0) ≤ r.1 * r.2.1 := by
        intro r hr
        have hs := capRow_sound selected f hf hx r (List.all_eq_true.mp hrows r hr)
        let support := r.2.2.toFinset.filter fun v => f v = true
        calc
          _ = ∑ v ∈ vs, if v ∈ support then r.1 else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            cases hv : f v <;> simp [support, rowCoeff, hv]
          _ = (vs.filter fun v => v ∈ support).card * r.1 := by
            rw [← Finset.sum_filter]
            simp
          _ ≤ _ := by
            rw [Nat.mul_comm _ r.1]
            exact Nat.mul_le_mul_left _ ((Finset.card_le_card
              (fun _ hv => (Finset.mem_filter.mp hv).2)).trans hs)
      clear hpair htotal hcoef hrows h
      induction rows with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (each r (by simp)) (ih fun t ht => each t (by simp [ht]))
    _ ≤ bound := of_decide_eq_true htotal

end FractionalPlanar.Recursion
