import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FractionalPlanar
open Set Metric

/-- The punctured open ball in the product-metric real plane is connected. -/
theorem punctured_plane_ball_connected (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball c r ∩ ({c}ᶜ : Set (ℝ × ℝ))) := by
  let P := ball c r ∩ ({c}ᶜ : Set (ℝ × ℝ))
  let f := OpenPartialHomeomorph.univBall c r
  have img : f '' ({0}ᶜ : Set (ℝ × ℝ)) = P := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hs : z ∈ f.source := by simp [f]
      refine ⟨OpenPartialHomeomorph.univBall_target c hr ▸ f.map_source hs, ?_⟩
      intro he
      change f z = c at he
      exact hz (by simpa [he, f] using (f.left_inv hs).symm)
    · rintro ⟨hy,hne⟩
      have ht : y ∈ f.target := OpenPartialHomeomorph.univBall_target c hr ▸ hy
      refine ⟨f.symm y, ?_, f.right_inv ht⟩
      intro he
      change f.symm y = 0 at he
      exact hne (by simpa [he, f] using (f.right_inv ht).symm)
  have rank : 1 < Module.rank ℝ (ℝ × ℝ) := by simp [one_add_one_eq_two]
  have conn : IsConnected P := img ▸ (isConnected_compl_singleton_of_one_lt_rank rank 0).image
    f (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
  exact conn

end FractionalPlanar
