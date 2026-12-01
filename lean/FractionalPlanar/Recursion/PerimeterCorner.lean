import FractionalPlanar.Recursion.ForwardPerimeterGap

namespace FractionalPlanar.Recursion
open Set Metric

/-- “Prove the vertex-side premise of perimeterOrbit_component.” Choose one
marked point immediately after the reversed arrival port and use it also for
the successor departure. The along-dart complement connection remains a premise. -/
theorem exists_perimeter_corner_marks {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} {D D' : PlanarArcDrawing ends} {r : V → ℝ}
    {a b : G.edgeSet → unitInterval} (hr : ∀ v, 0 < r v)
    (trace : ∀ v, arcTrace D' ∩ sphere (D.vertex v) (r v) = cutPorts D a b v)
    (ports : ∀ v, Based G v ≃ ↥(cutPorts D a b v)) :
    let s := dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
      ((ports v).toEmbedding.trans (Function.Embedding.subtype _)))
    let gap := fun v => sphere (D.vertex v) (r v) \ cutPorts D a b v
    ∃ outMark inMark : G.Dart → ℝ × ℝ,
      (∀ d, let k := squareKey (D.vertex d.snd) (r d.snd)
            let u := (ports d.snd ⟨d.symm,rfl⟩).val
            k u < k (inMark d) ∧ ∀ q ∈ cutPorts D a b d.snd, k u < k q → k (inMark d) < k q) ∧
      (∀ d, outMark (s d) = inMark d) ∧
      (∀ d, outMark (s d) ∈ connectedComponentIn (gap d.snd) (inMark d)) ∧
      ((∀ d, ∃ K ⊆ (arcTrace D')ᶜ, IsPreconnected K ∧ outMark d ∈ K ∧ inMark d ∈ K) →
       ∀ d e, s.SameCycle d e →
         outMark e ∈ connectedComponentIn (arcTrace D')ᶜ (outMark d)) := by
  classical
  intro s gap
  let p v (i : Based G v) := (ports v i).val
  have rad v (i : Based G v) : p v i ∈ sphere (D.vertex v) (r v) :=
    ((trace v).symm ▸ (ports v i).property : p v i ∈ arcTrace D' ∩ _).2
  choose mark hm later before free using fun (d : G.Dart) =>
    exists_forward_perimeter_mark _ (hr d.snd) _ (rad d.snd) (⟨d.symm,rfl⟩ : Based G d.snd)
  let outMark d := mark (s.symm d)
  have matchMark d : outMark (s d) = mark d := by simp [outMark]
  have corner d : outMark (s d) ∈ connectedComponentIn (gap d.snd) (mark d) := by
    rw [matchMark]
    apply mem_connectedComponentIn
    refine ⟨hm d, fun h => free d ?_⟩
    exact ⟨(ports _).symm ⟨_,h⟩, congrArg Subtype.val ((ports _).apply_symm_apply _)⟩
  refine ⟨outMark,mark,?_,matchMark,corner,
    perimeterOrbit_component trace ports outMark mark corner⟩
  intro d
  refine ⟨later d, ?_⟩
  intro q hq h
  let j := (ports d.snd).symm ⟨q,hq⟩
  have eq : p d.snd j = q := congrArg Subtype.val ((ports _).apply_symm_apply _)
  exact eq ▸ before d j (eq ▸ h)

end FractionalPlanar.Recursion