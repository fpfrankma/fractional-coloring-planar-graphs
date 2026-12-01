import FractionalPlanar.Recursion.RecursiveWeights

/-! The fractional LP lower bound for the labelled recursion. -/

namespace FractionalPlanar.Recursion

open WeightedIndependence

private theorem singleton_cover (vs : List String) (v : String) (hv : v ∈ vs) :
    1 ≤ FractionalColoring.vertexCover
      (vs.map fun w => ((1 : ℝ), fun u => u == w)) v := by
  have nonneg (ws : List String) : 0 ≤ FractionalColoring.vertexCover
      (ws.map fun w => ((1 : ℝ), fun u => u == w)) v := by
    induction ws with
    | nil => simp [FractionalColoring.vertexCover]
    | cons w ws ih =>
      by_cases h : v = w <;>
        simp [FractionalColoring.vertexCover, h] at ih ⊢ <;> linarith
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with rfl | hm
    · have hz := nonneg ws
      simpa [FractionalColoring.vertexCover] using add_le_add_left hz (1 : ℝ)
    · have h := ih hm
      by_cases he : v = w <;>
        simp [FractionalColoring.vertexCover, he] at h ⊢ <;> linarith

/-- C5, “χ_f(B_j) ≥ (33·4^j−27·3^j)/(10·4^j−8·3^j)” for the pinned
recursive graph, expressed using the independent-set LP. -/
theorem recursive_fractional_lower (j : Nat) :
    (33 * 4^j - 27 * 3^j : ℝ) / (10 * 4^j - 8 * 3^j) ≤
      FractionalColoring.number (vertexSupport j).toList (recursiveAdj j) := by
  let vs := (vertexSupport j).toList
  let colors : List (FractionalColoring.Color String) :=
    vs.map fun w => (1, fun u => u == w)
  have feasible : (FractionalColoring.costs vs (recursiveAdj j)).Nonempty := by
    refine ⟨FractionalColoring.paletteCost colors, colors, ?_, singleton_cover vs, rfl⟩
    intro c hc
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
    refine ⟨zero_le_one, ?_⟩
    intro u v huv hu
    have hn := (of_decide_eq_true huv).1
    have hw : u = w := beq_iff_eq.mp hu
    have hv : v ≠ w := fun h => hn (hw.trans h.symm)
    simpa using hv
  have hp : (3 : Nat)^j ≤ (4 : Nat)^j := Nat.pow_le_pow_left (by decide) _
  have hpos : 0 < (3 : Nat)^j := by positivity
  let M : Nat := 10 * 4^j - 8 * 3^j
  have hM : 0 < M := by dsimp [M]; omega
  have hcast : (M : ℝ) = 10 * 4^j - 8 * 3^j := by
    dsimp [M]
    rw [Nat.cast_sub (by omega)]
    norm_cast
  have hc (f : String → Bool) (hf : Independent (recursiveAdj j) f) :
      weightOf vs (recursiveWeight j) f ≤ M := by
    exact_mod_cast (show (weightOf vs (recursiveWeight j) f : ℝ) ≤ (M : ℝ) by
      rw [hcast]
      exact recursive_independent_cap j f fun u v huv =>
        hf u.val v.val ((recursiveAdj_iff j u v).mpr huv))
  have hl := FractionalColoring.number_lower vs (recursiveAdj j) (recursiveWeight j)
    M hM feasible hc
  rwa [show vs = (vertexSupport j).toList from rfl, recursive_total_weight, hcast] at hl

end FractionalPlanar.Recursion
