import FractionalPlanar.Recursion.PortSuccessor
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace FractionalPlanar.Recursion

open Classical in
/-- “Its orbits give incidence-respecting closed walks partitioning the darts.”
An orbit is named by its quotient class. Its list, starting at any representative,
has no repeated dart and the cyclic next operation includes the closing step. -/
theorem dartSuccessor_orbit_walks {V : Type} [Finite V] {G : SimpleGraph V}
    (rot : ∀ v, Equiv.Perm (Based G v)) :
    let s := dartSuccessor rot
    ∀ d : G.Dart, ∃ L : List G.Dart, L.Nodup ∧
      (∀ e, e ∈ L ↔ Quotient.mk (Equiv.Perm.SameCycle.setoid s) d = Quotient.mk _ e) ∧
      ∀ e (he : e ∈ L), L.next e he = s e ∧ (L.next e he).fst = e.snd := by
  classical
  letI := Fintype.ofFinite G.Dart
  let s := dartSuccessor rot
  have inc (e : G.Dart) : (s e).fst = e.snd :=
    (rot e.snd (⟨e.symm,rfl⟩ : Based G e.snd)).property
  intro _ d
  have hd : d ∈ s.support := Equiv.Perm.mem_support.mpr (fun eq =>
    d.fst_ne_snd ((congrArg (fun x : G.Dart => x.fst) eq).symm.trans (inc d)))
  refine ⟨s.toList d, s.nodup_toList d, ?_, ?_⟩
  · intro e
    exact Equiv.Perm.mem_toList_iff.trans
      ⟨fun h => Quotient.sound h.1, fun h => ⟨Quotient.exact h, hd⟩⟩
  · intro e he
    exact ⟨s.next_toList_eq_apply d e he, (s.next_toList_eq_apply d e he) ▸ inc e⟩

end FractionalPlanar.Recursion
