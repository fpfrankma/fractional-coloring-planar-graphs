import FractionalPlanar.OuterplaneDrawing
import FractionalPlanar.Recursion.CircleChords
import FractionalPlanar.Recursion.CircleExterior
import FractionalPlanar.Recursion.RecursiveDeletionOrder
import FractionalPlanar.Recursion.RecursiveGraph

namespace FractionalPlanar.Recursion

open Set

/-- C4/C5, outerplanar vertex deletion. “Removing x leaves outerplanar pieces attached
at single vertices to the outerplane core.” For every depth and prefix the exact
apex-deleted graph has a straight-line outerplane drawing. -/
theorem recursive_deletion_outerplane (j : Nat) (p : String) :
    HasOuterplaneDrawing (recursiveDeletion j p) := by
  obtain ⟨_, rank, hinj, _, halt⟩ := recursive_deletion_order j p
  let V := {v : vertexSupport j p // v.val ≠ "x"}
  let r : V → Int := fun v => rank v.val.val
  have incident (v : V) : Incident (recursion j p) v.val.val := by
    have hv := v.val.property
    unfold vertexSupport at hv
    obtain ⟨⟨u, w⟩, he, hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
    exact ⟨u, w, he, by simpa using hm⟩
  have ri : Function.Injective r := by
    intro u v h
    exact Subtype.ext (Subtype.ext (hinj _ _ ⟨incident u, u.property⟩
      ⟨incident v, v.property⟩ h))
  have nonalt : CyclicOrder.Nonalternating (recursiveDeletion j p).Adj r := by
    have lift {u v : V} (h : (recursiveDeletion j p).Adj u v) :
        ((u.val.val, v.val.val) ∈ recursion j p ∧ u.val.val ≠ "x" ∧ v.val.val ≠ "x") ∨
        ((v.val.val, u.val.val) ∈ recursion j p ∧ v.val.val ≠ "x" ∧ u.val.val ≠ "x") := by
      change u.val ≠ v.val ∧
        ((u.val.val, v.val.val) ∈ recursion j p ∨ (v.val.val, u.val.val) ∈ recursion j p) at h
      exact h.2.elim (fun he => Or.inl ⟨he, u.property, v.property⟩)
        (fun he => Or.inr ⟨he, v.property, u.property⟩)
    intro a b c d hab hbc hcd hac hbd
    exact halt hab hbc hcd (hac.elim lift (fun h => (lift h).symm))
      (hbd.elim lift (fun h => (lift h).symm))
  let point : V → ℂ := fun v => circlePoint (r v)
  have rank_ne {u v : V} (h : u ≠ v) : r u ≠ r v := fun eq => h (ri eq)
  have real_ne {u v : V} (h : u ≠ v) : (r u : ℝ) ≠ (r v : ℝ) :=
    fun eq => rank_ne h (Int.cast_injective eq)
  have disk : straightLineTrace (recursiveDeletion j p) point ⊆ Metric.closedBall 0 1 := by
    rintro z (⟨v, rfl⟩ | ⟨u, v, _, hz⟩)
    · simp [point, Metric.mem_closedBall, (circle_placement (r v)).1]
    · exact circle_chord_subset_disk _ _ hz
  have outside : (2 : ℂ) ∉ straightLineTrace (recursiveDeletion j p) point := by
    intro h
    have hh : ‖(2 : ℂ)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using disk h
    norm_num at hh
  refine ⟨point, 2, (ranked_circle_placement r ri).1, ?_, ?_, ?_, outside, ?_⟩
  · intro u v w _ hwu hwv
    exact foreign_point_off_chord (real_ne hwu) (real_ne hwv)
  · intro u v w z huv hwz huw huz hvw hvz
    exact nonalternating_chords_disjoint nonalt (rank_ne huv.ne) (rank_ne huw)
      (rank_ne huz) (rank_ne hvw) (rank_ne hvz) (rank_ne hwz.ne) huv hwz
  · intro u v w _ huw hvw
    exact incident_chords_inter (real_ne huw.ne.symm) (real_ne hvw.symm)
  · obtain ⟨unbounded, frontier⟩ := circle_rays_same_exterior disk
    exact ⟨unbounded, fun v =>
      (frontier (point v) (Or.inl ⟨v, rfl⟩) (circle_placement (r v)).1).2⟩

end FractionalPlanar.Recursion
