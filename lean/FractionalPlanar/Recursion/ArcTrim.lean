import FractionalPlanar.PlanarArcDrawing
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

namespace FractionalPlanar.Recursion
open Set Metric

/-- "Trim each arc at its last source exit and first subsequent target entry."
The extrema use closed balls, so all intermediate points miss both boundaries. -/
theorem PlanarArcDrawing.exists_trim
    {V E : Type*} {ends : E → V × V} (D : PlanarArcDrawing ends) (e : E)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hd : Disjoint (closedBall (D.vertex (ends e).1) r) (closedBall (D.vertex (ends e).2) s)) :
    ∃ a b : unitInterval, 0 < a ∧ a < b ∧ b < 1 ∧
      dist (D.edge e a) (D.vertex (ends e).1) = r ∧
      dist (D.edge e b) (D.vertex (ends e).2) = s ∧
      IsGreatest {t | dist (D.edge e t) (D.vertex (ends e).1) ≤ r} a ∧
      IsLeast {t | a ≤ t ∧ dist (D.edge e t) (D.vertex (ends e).2) ≤ s} b := by
  let f := fun t => dist (D.edge e t) (D.vertex (ends e).1)
  let g := fun t => dist (D.edge e t) (D.vertex (ends e).2)
  have hf : Continuous f := (D.edge_embedding e).continuous.dist continuous_const
  have hg : Continuous g := (D.edge_embedding e).continuous.dist continuous_const
  have h₀ : f 0 = 0 := dist_eq_zero.mpr (D.at_zero e)
  have h₁ : g 1 = 0 := dist_eq_zero.mpr (D.at_one e)
  have excl (t : unitInterval) (h : f t ≤ r) : s < g t :=
    lt_of_not_ge fun k => Set.disjoint_left.mp hd
      (show D.edge e t ∈ closedBall (D.vertex (ends e).1) r from h) k
  obtain ⟨a, ha⟩ := (isClosed_le hf continuous_const).isCompact.exists_isGreatest
    ⟨0, show f 0 ≤ r from h₀.trans_le hr.le⟩
  have ga := excl a ha.1
  obtain ⟨b, hb⟩ := (isClosed_Ici.inter (isClosed_le hg continuous_const)).isCompact.exists_isLeast
    ⟨1, show a ≤ 1 ∧ g 1 ≤ s from ⟨le_top, by linarith⟩⟩
  have ab : a ≤ b := hb.1.1
  have gb : g b ≤ s := hb.1.2
  have fb : r < f b := lt_of_not_ge fun k => (excl b k).not_ge gb
  have fa : f a = r := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc ab hf.continuousOn
      (show r ∈ Icc (f a) (f b) from ⟨ha.1, fb.le⟩)
    exact (le_antisymm (ha.2 he.le) ht.1) ▸ he
  have gb' : g b = s := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' ab hg.continuousOn
      (show s ∈ Icc (g b) (g a) from ⟨gb, ga.le⟩)
    exact (le_antisymm ht.2 (hb.2 ⟨ht.1, he.le⟩)) ▸ he
  refine ⟨a, b, lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne ab ?_,
    lt_of_le_of_ne le_top ?_, fa, gb', ha, hb⟩
  · intro h
    exact hr.ne (h₀.symm.trans ((congrArg f h).trans fa))
  · intro h
    exact ga.ne ((congrArg g h).trans gb').symm
  · intro h
    exact hs.ne (h₁.symm.trans ((congrArg g h).symm.trans gb'))

end FractionalPlanar.Recursion
