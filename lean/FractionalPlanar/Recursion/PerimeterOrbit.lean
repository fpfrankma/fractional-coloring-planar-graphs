import FractionalPlanar.Recursion.PerimeterTrace
import FractionalPlanar.Recursion.DartOrbitWalk

/-! # Transport from perimeter gaps along a dart orbit -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- "Connect perimeter successor steps and orbits to complementary components."
At the arrival vertex of d, the incoming side mark and the outgoing mark of its
successor must belong to the same component of the punctured perimeter.
Along each dart a preconnected set in the complement must join its two marks.
Then all outgoing marks of each orbit lie in one component of the full complement. -/
theorem perimeterOrbit_component {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} {D D' : PlanarArcDrawing ends} {r : V → ℝ}
    {a b : G.edgeSet → unitInterval}
    (trace : ∀ v, arcTrace D' ∩ sphere (D.vertex v) (r v) = cutPorts D a b v)
    (ports : ∀ v, Based G v ≃ ↥(cutPorts D a b v))
    (outMark inMark : G.Dart → ℝ × ℝ) :
    let s := dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
      ((ports v).toEmbedding.trans (Function.Embedding.subtype _)))
    let gap := fun v => sphere (D.vertex v) (r v) \ cutPorts D a b v
    (∀ d, outMark (s d) ∈ connectedComponentIn (gap d.snd) (inMark d)) →
    (∀ d, ∃ K ⊆ (arcTrace D')ᶜ, IsPreconnected K ∧ outMark d ∈ K ∧ inMark d ∈ K) →
    ∀ d e, s.SameCycle d e →
      outMark e ∈ connectedComponentIn (arcTrace D')ᶜ (outMark d) := by
  intro s gap corner side
  let F := (arcTrace D')ᶜ
  have free (v : V) : gap v ⊆ F := by
    intro x hx ht
    exact hx.2 (trace v ▸ ⟨ht,hx.1⟩)
  have step (d : G.Dart) : connectedComponentIn F (outMark d) =
      connectedComponentIn F (outMark (s d)) := by
    obtain ⟨K,sub,pre,ho,hi⟩ := side d
    have h₁ := connectedComponentIn_eq (pre.subset_connectedComponentIn ho sub hi)
    have h₂ := connectedComponentIn_mono (inMark d) (free d.snd) (corner d)
    exact h₁.trans (connectedComponentIn_eq h₂)
  intro d e cycle
  obtain ⟨n,rfl⟩ := cycle.exists_nat_pow_eq
  clear cycle
  have eq : connectedComponentIn F (outMark d) = connectedComponentIn F (outMark ((s^n) d)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step _)
  rw [show (arcTrace D')ᶜ = F from rfl, eq]
  obtain ⟨K,sub,_,ho,_⟩ := side ((s^n) d)
  exact mem_connectedComponentIn (sub ho)

end FractionalPlanar.Recursion
