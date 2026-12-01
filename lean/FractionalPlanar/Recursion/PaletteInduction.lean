import FractionalPlanar.Recursion.ChildJoins
import FractionalPlanar.Recursion.PrismPalette

/-! Palette induction for the actual labelled recursive edge lists. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

private theorem base_unit (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (r : ℝ) (hr : 3 ≤ r) (hr' : r ≤ 33 / 10) :
    ∃ q : UnitPools (recursion 0 p) r, vertexCover q.first.colors (p ++ "a") = 2*r-6 := by
  obtain ⟨f,s,hf,hs,vf,vs,c,_,_,ha⟩ := labelled_prism_palettes p hp r hr hr'
  refine ⟨⟨⟨f,hf,fun x hx => (vf x hx).1,fun x hx => (vf x hx).2⟩,
    ⟨s,hs,fun x hx => (vs x hx).1,fun x hx => (vs x hx).2⟩,?_⟩,ha⟩
  intro v hv
  obtain ⟨i,rfl⟩ := prism_incident_label p v hv
  exact c i

private theorem child_prefix_length (p : String) (c : Copy) :
    2 ≤ (p ++ c.prefix).toList.length := by
  have h : c.prefix.toList.length = 4 := by cases c <;> decide
  rw [String.toList_append,List.length_append,h]
  omega

-- “This constructs B_{k+1} with overlap H and completes induction.”
-- For each admissible overlap sequence through the requested depth, the actual
-- labelled graph has two pools with the prescribed terminal overlap.
theorem recursive_palette_induction (r : ℝ) (hr : 3 ≤ r) (hr' : r ≤ 33 / 10)
    (u : Nat → ℝ) (hu0 : u 0 = 2*r-6)
    (hstep : ∀ k, 3*u (k+1) = 8*r-27+4*u k)
    (j : Nat) (bounds : ∀ k ≤ j, 0 ≤ u k ∧ u k ≤ 2*r-6)
    (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length) :
    ∃ q : UnitPools (recursion j p) r, vertexCover q.first.colors (p ++ "a") = u j := by
  induction j generalizing p with
  | zero => rw [hu0]; exact base_unit p hp r hr hr'
  | succ j ih =>
    obtain ⟨hu,hu'⟩ := bounds j (Nat.le_succ _)
    obtain ⟨hH,hH'⟩ := bounds (j+1) le_rfl
    apply recursive_layer_palettes j p hp r (u j) (u (j+1)) hr hr' hu hu' hH hH' (hstep j)
    intro c
    exact ih (fun k hk => bounds k (hk.trans (Nat.le_succ _))) _
      (Or.inr (child_prefix_length p c))

end FractionalPlanar.Recursion
