import Mathlib.Topology.Connected.Basic

/-! # Reading component frontiers from local side neighborhoods -/

namespace FractionalPlanar
open Set

/-- Suppose the complement near a trace point is covered by preconnected
sides accumulating there, each with a mark. The incident components are
exactly the components of these marks. Several sides may have the same
component, as happens on the two sides of a bridge. -/
theorem frontier_iff_local_side_mark {X ι : Type*} [TopologicalSpace X]
    {F N : Set X} {y x : X} (outside : y ∉ F) (hN : IsOpen N) (hy : y ∈ N)
    (side : ι → Set X) (mark : ι → X) (cover : N ∩ F ⊆ ⋃ i, side i)
    (free : ∀ i, side i ⊆ F) (conn : ∀ i, IsPreconnected (side i))
    (marked : ∀ i, mark i ∈ side i) (acc : ∀ i, y ∈ closure (side i)) :
    y ∈ frontier (connectedComponentIn F x) ↔ ∃ i, mark i ∈ connectedComponentIn F x := by
  have pin i := (conn i).subset_connectedComponentIn (marked i) (free i)
  constructor
  · intro h
    obtain ⟨z, hzN, hz⟩ := mem_closure_iff.mp (frontier_subset_closure h) N hN hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cover ⟨hzN, connectedComponentIn_subset _ _ hz⟩)
    have eq := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq (pin i hi)).symm
    exact ⟨i, eq.symm ▸ pin i (marked i)⟩
  · rintro ⟨i, hi⟩
    have near := closure_mono (pin i) (acc i)
    rw [← connectedComponentIn_eq hi] at near
    exact ⟨near, fun h => outside (connectedComponentIn_subset _ _ (interior_subset h))⟩

end FractionalPlanar
