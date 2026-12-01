import Mathlib.Topology.Connected.LocallyConnected

namespace FractionalPlanar
open Set

/-- In a locally connected space, the frontier of a component of the
complement of a closed set is contained in that closed set. -/
theorem frontier_component_subset_closed {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {S : Set X} (hS : IsClosed S) (x : X) :
    frontier (connectedComponentIn Sᶜ x) ⊆ S := by
  intro y hy
  by_contra h
  have mem := mem_connectedComponentIn (show y ∈ Sᶜ from h)
  obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.mp (frontier_subset_closure hy)
    _ hS.isOpen_compl.connectedComponentIn mem
  have eq := (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
  exact hy.2 (hS.isOpen_compl.connectedComponentIn.interior_eq.symm ▸ (eq.symm ▸ mem))

end FractionalPlanar
