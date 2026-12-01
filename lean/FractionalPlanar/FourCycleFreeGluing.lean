import FractionalPlanar.FourCycleFree

namespace FractionalPlanar.FourCycleFree

variable {V : Type*}

/-- A four-cycle cannot cross a two-terminal interface if any terminal-to-terminal
path in the first piece has length at least three and any such path in the
second piece has length at least two. The overlap condition concerns vertices
incident with an edge of each piece, allowing the use of a common ambient type. -/
theorem sup_of_twoTerminals {G H : SimpleGraph V} {x a : V}
    (hG : FourCycleFree G) (hH : FourCycleFree H)
    (overlap : ∀ v, (∃ w, G.Adj v w) → (∃ w, H.Adj v w) → v = x ∨ v = a)
    (gx : ¬ G.Adj x a) (hx : ¬ H.Adj x a)
    (g₂ : ∀ v, G.Adj x v → ¬ G.Adj v a) :
    FourCycleFree (G ⊔ H) := by
  have terminalPair {u v : V} (hu : u = x ∨ u = a) (hv : v = x ∨ v = a)
      (hne : u ≠ v) : (u = x ∧ v = a) ∨ (u = a ∧ v = x) := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne rfl).elim
  have noG {u v p q : V} (e : G.Adj u v) (ep : H.Adj u p) (eq : H.Adj v q) :
      False := by
    rcases terminalPair (overlap u ⟨v, e⟩ ⟨p, ep⟩)
        (overlap v ⟨u, e.symm⟩ ⟨q, eq⟩) e.ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact gx e
    · exact gx e.symm
  have noH {u v p q : V} (e : H.Adj u v) (ep : G.Adj u p) (eq : G.Adj v q) :
      False := by
    rcases terminalPair (overlap u ⟨p, ep⟩ ⟨v, e⟩)
        (overlap v ⟨q, eq⟩ ⟨u, e.symm⟩) e.ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx e
    · exact hx e.symm
  have noGG {u v w p q : V} (e : G.Adj u v) (e' : G.Adj v w)
      (hne : u ≠ w) (ep : H.Adj u p) (eq : H.Adj w q) : False := by
    rcases terminalPair (overlap u ⟨v, e⟩ ⟨p, ep⟩)
        (overlap w ⟨v, e'.symm⟩ ⟨q, eq⟩) hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact g₂ v e e'
    · exact g₂ v e'.symm e.symm
  intro u v w z huw hvz euv evw ewz ezu
  -- Each union edge lies in one of the two pieces. A mixed pattern contains
  -- a single edge with both endpoints shared, or a two-edge path in G with
  -- distinct shared terminals.
  rcases euv with euv | euv <;> rcases evw with evw | evw <;>
    rcases ewz with ewz | ewz <;> rcases ezu with ezu | ezu
  · exact hG u v w z huw hvz euv evw ewz ezu
  · exact noH ezu ewz.symm euv
  · exact noH ewz evw.symm ezu
  · exact noGG euv evw huw ezu.symm ewz
  · exact noH evw euv.symm ewz
  · exact noG euv ezu.symm evw
  · exact noGG ezu euv hvz.symm ewz.symm evw
  · exact noG euv ezu.symm evw
  · exact noH euv ezu.symm evw
  · exact noGG evw ewz hvz euv.symm ezu
  · exact noG evw euv.symm ewz
  · exact noG evw euv.symm ewz
  · exact noGG ewz ezu huw.symm evw.symm euv
  · exact noG ewz evw.symm ezu
  · exact noG ezu ewz.symm euv
  · exact hH u v w z huw hvz euv evw ewz ezu

end FractionalPlanar.FourCycleFree
