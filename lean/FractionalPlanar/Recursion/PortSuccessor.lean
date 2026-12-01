import FractionalPlanar.Recursion.GraphDartPortOrder
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate

namespace FractionalPlanar.Recursion

abbrev Based {V : Type} (G : SimpleGraph V) (v : V) := {d : G.Dart // d.fst = v}

/-- Sort by the injective perimeter key and advance one rank with wraparound. -/
noncomputable def perimeterRotation {A : Type} [Finite A] (c : ℝ × ℝ) (r : ℝ)
    (p : A ↪ ℝ × ℝ) : Equiv.Perm A := by
  classical
  letI := Fintype.ofFinite A
  letI := LinearOrder.lift' (fun x => squareKey c r (p x))
    ((squareKey_injective c r).comp p.injective)
  let rank := (Fintype.orderIsoFinOfCardEq A rfl).toEquiv
  exact rank.symm.trans ((finRotate _).trans rank)

/-- Reverse the arriving dart, then take the next outgoing dart at that vertex. -/
def dartSuccessor {V : Type} {G : SimpleGraph V}
    (rot : ∀ v, Equiv.Perm (Based G v)) : Equiv.Perm G.Dart :=
  let fibers := Equiv.sigmaFiberEquiv (fun d : G.Dart => d.fst)
  SimpleGraph.Dart.symm_involutive.toPerm.trans
    (fibers.symm.trans ((Equiv.sigmaCongrRight rot).trans fibers))

open Classical in
/-- “Construct the successor on actual darts from reversal and the local perimeter
orders.” The ports are the cuts on the respective edges of one drawing. -/
theorem HasPlanarArcDrawing.exists_port_successor {V : Type} [Finite V]
    {G : SimpleGraph V} (h : HasPlanarArcDrawing G) :
    ∃ (ends : G.edgeSet → V × V) (D : PlanarArcDrawing ends) (r : V → ℝ)
      (a b : G.edgeSet → unitInterval)
      (p : ∀ v, Based G v ≃ ↥(cutPorts D a b v)) (s : Equiv.Perm G.Dart),
      (∀ e, s((ends e).1, (ends e).2) = e.val) ∧ SquareCuts D r a b ∧
      (∀ v (d : Based G v), let e : G.edgeSet := ⟨d.val.edge, d.val.edge_mem⟩
        (p v d).val = if (ends e).1 = v then D.edge e (a e) else D.edge e (b e)) ∧
      ∀ d, s d = (perimeterRotation (D.vertex d.snd) (r d.snd)
        ((p d.snd).toEmbedding.trans (Function.Embedding.subtype _))
        (⟨d.symm, rfl⟩ : Based G d.snd)).val := by
  classical
  obtain ⟨ends,D,r,a,b,norm,cuts,hp⟩ := h.exists_dart_port_orders
  choose p O spec rad ord using hp
  let rot v := perimeterRotation (D.vertex v) (r v)
    ((p v).toEmbedding.trans (Function.Embedding.subtype _))
  exact ⟨ends,D,r,a,b,p,dartSuccessor rot,norm,cuts,spec,fun _ => rfl⟩

end FractionalPlanar.Recursion
