import Mathlib.Data.Fin.VecNotation
import FractionalPlanar.Recursion.PentagonDemand

/-! Two-pool palettes for the pentagonal rims of an recursion layer. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

/-- The overlap demands on either rim, starting at the central corner
distinct from the new terminal and following the four-edge path. -/
noncomputable def rimOverlap (r u H : ℝ) (v : Fin 5) : ℝ :=
  let A := 4 - r
  let B := (1 - H) / 2
  let L := A - u
  let Δ := 1 - L - A
  ![B, A - B, B + Δ, A - (B + Δ), H] v

-- “Each pentagon has total first-pool demand H+2A ≤ u_0+2A=2. Its
-- second-pool total 5−H−2A ≤ 2(r−1) holds since H ≥ 0 and 2A=8−2r.
-- Hence both pools satisfy the odd-cycle demand lemma.”
theorem recursive_rim_palettes (r u H : ℝ)
    (hr₃ : 3 ≤ r) (hr₄ : r ≤ 33 / 10)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 2 * r - 6)
    (hH₀ : 0 ≤ H) (hH₁ : H ≤ 2 * r - 6)
    (hrec : 3 * H = 8 * r - 27 + 4 * u) :
    ∃ first second : List (Color (Fin 5)),
      paletteCost first = 1 ∧ paletteCost second = r - 1 ∧
      (∀ c ∈ first, 0 ≤ c.1 ∧ WeightedIndependence.Independent pentagonAdj c.2) ∧
      (∀ c ∈ second, 0 ≤ c.1 ∧ WeightedIndependence.Independent pentagonAdj c.2) ∧
      ∀ v, vertexCover first v = rimOverlap r u H v ∧
        vertexCover second v = 1 - rimOverlap r u H v := by
  let f := rimOverlap r u H
  have hnonneg (v : Fin 5) : 0 ≤ f v := by
    fin_cases v <;> simp [f, rimOverlap] <;> linarith [hu₀, hH₁]
  have hone (v : Fin 5) : f v ≤ 1 := by
    fin_cases v <;> simp [f, rimOverlap] <;> linarith [hu₀, hH₁]
  obtain ⟨first, hc₁, hi₁, hv₁⟩ := pentagon_demand_palette 1 f hnonneg
    (by simp [f, rimOverlap]; linarith) (by simp [f, rimOverlap]; linarith)
    (by simp [f, rimOverlap]; linarith) (by simp [f, rimOverlap]; linarith)
    (by simp [f, rimOverlap]; linarith) (by simp [f, rimOverlap]; linarith)
  obtain ⟨second, hc₂, hi₂, hv₂⟩ :=
    pentagon_demand_palette (r - 1) (fun v => 1 - f v)
      (fun v => sub_nonneg.mpr (hone v))
      (by linarith [hnonneg 0, hnonneg 1]) (by linarith [hnonneg 1, hnonneg 2])
      (by linarith [hnonneg 2, hnonneg 3]) (by linarith [hnonneg 3, hnonneg 4])
      (by linarith [hnonneg 4, hnonneg 0]) (by simp [f, rimOverlap]; linarith)
  exact ⟨first, second, hc₁, hc₂, hi₁, hi₂, fun v => ⟨hv₁ v, hv₂ v⟩⟩

end FractionalPlanar.Recursion
