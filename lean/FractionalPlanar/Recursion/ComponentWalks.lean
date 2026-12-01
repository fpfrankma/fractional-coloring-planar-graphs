import FractionalPlanar.Recursion.PerimeterOrbit

namespace FractionalPlanar.Recursion
open Set
open Classical

/-- “Treat multiple boundary walks ... explicitly.” Given orbit transport, the
darts marked in a specified complement component split into complete successor
walks. The indexing set is a fiber and may contain several orbits or be empty.
This describes marks, without asserting that their edges exhaust the frontier. -/
theorem component_walk_fiber {V : Type} [Finite V] {G : SimpleGraph V}
    (rot : ∀ v, Equiv.Perm (Based G v)) (F : Set (ℝ × ℝ)) (mark : G.Dart → ℝ × ℝ)
    (transport : ∀ d e, (dartSuccessor rot).SameCycle d e →
      mark e ∈ connectedComponentIn F (mark d)) (x : ℝ × ℝ) :
    ∃ walks : Set (Quotient (Equiv.Perm.SameCycle.setoid (dartSuccessor rot))),
      (∀ d, Quotient.mk _ d ∈ walks ↔ mark d ∈ connectedComponentIn F x) ∧
      ∀ q ∈ walks, ∃ L : List G.Dart, L.Nodup ∧
        (∀ e, e ∈ L ↔ Quotient.mk _ e = q) ∧
        ∀ e (he : e ∈ L), L.next e he = dartSuccessor rot e ∧ (L.next e he).fst = e.snd := by
  let walks := (Quotient.mk (Equiv.Perm.SameCycle.setoid (dartSuccessor rot))) ''
    {d | mark d ∈ connectedComponentIn F x}
  refine ⟨walks,fun d => ⟨?_,fun hd => ⟨d,hd,rfl⟩⟩,?_⟩
  · rintro ⟨e,he,eq⟩
    have same := transport e d (Quotient.exact eq)
    exact (connectedComponentIn_eq he).symm ▸ same
  · rintro _ ⟨d,_,rfl⟩
    obtain ⟨L,nd,mem,step⟩ := dartSuccessor_orbit_walks rot d
    exact ⟨L,nd,fun e => (mem e).trans eq_comm,step⟩

end FractionalPlanar.Recursion
