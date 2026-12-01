import FractionalPlanar.Recursion.PaletteInduction
import FractionalPlanar.Recursion.RecursiveFractional
import FractionalPlanar.Recursion.Limit

/-! Specialize the palette induction to the prescribed fractional ratio. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

private theorem ratio_params (j : Nat) :
    3 ≤ ratio j ∧ ratio j ≤ 33 / 10 ∧
    ∃ u : Nat → ℝ, u 0 = 2 * ratio j - 6 ∧
      (∀ k, 3 * u (k+1) = 8 * ratio j - 27 + 4 * u k) ∧
      (∀ k ≤ j, 0 ≤ u k ∧ u k ≤ 2 * ratio j - 6) ∧ u j = 0 := by
  let q : ℝ := 4/3
  let s := q^j
  have hq : 1 ≤ q := by norm_num [q]
  have hs : 1 ≤ s := one_le_pow₀ hq
  have hd : 0 < 10*s-8 := by linarith
  have hpow : s*(3:ℝ)^j = (4:ℝ)^j := by
    dsimp [s,q]
    rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
  have h3 : (3:ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hratio : ratio j = (33*s-27)/(10*s-8) := by
    unfold ratio
    rw [← hpow]
    have factor (a b : ℝ) : a * (s * 3^j) - b * 3^j = (a*s-b) * 3^j := by ring
    rw [factor 33 27, factor 10 8, mul_div_mul_right _ _ h3]
  let r := ratio j
  have he : r*(10*s-8) = 33*s-27 :=
    (eq_div_iff hd.ne').mp hratio
  have hlow : 3 ≤ r := by
    rw [show r = ratio j from rfl,hratio,le_div_iff₀ hd]
    linarith
  have hhigh : r ≤ 33/10 := by
    rw [show r = ratio j from rfl,hratio,div_le_iff₀ hd]
    linarith
  let u (k : Nat) := 27-8*r+(10*r-33)*q^k
  have hzero : u j = 0 := by
    change 27-8*r+(10*r-33)*s = 0
    nlinarith only [he]
  have hbase : u 0 = 2*r-6 := by simp [u]; ring
  refine ⟨hlow,hhigh,u,hbase,?_,?_,hzero⟩
  · intro k
    simp only [u,pow_succ,q]
    ring
  · intro k hk
    have hks : q^k ≤ s := pow_le_pow_right₀ hq hk
    have h1 : 1 ≤ q^k := one_le_pow₀ hq
    have hn : 10*r-33 ≤ 0 := by linarith
    have hl := mul_le_mul_of_nonpos_left hks hn
    have hu := mul_le_mul_of_nonpos_left h1 hn
    dsimp [u] at hzero ⊢
    change 27-8*r+(10*r-33)*s = 0 at hzero
    constructor <;> linarith

private theorem support_incident (j : Nat) (v : String) :
    v ∈ vertexSupport j ↔ Incident (recursion j "") v := by
  simp only [vertexSupport, List.mem_toFinset, List.mem_flatMap, Prod.exists, Incident,
    List.mem_cons, List.not_mem_nil, or_false]

-- “We construct an r-coloring of B_j.” The exact ratio is feasible in
-- the independent-set LP for the pinned finite graph at every depth.
theorem recursive_palette_feasible (j : Nat) :
    ratio j ∈ costs (vertexSupport j).toList (recursiveAdj j) := by
  obtain ⟨hr,hr',u,h0,hs,hb,_⟩ := ratio_params j
  obtain ⟨p,_⟩ := recursive_palette_induction _ hr hr' u h0 hs j hb "" (Or.inl rfl)
  refine ⟨p.first.colors ++ p.second.colors,?_,?_,?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (p.first.valid c) (p.second.valid c)
  · intro v hv
    have h := p.unit v ((support_incident j v).mp (Finset.mem_toList.mp hv))
    simpa only [vertexCover, List.map_append, List.sum_append] using h.ge
  · calc
      paletteCost (p.first.colors ++ p.second.colors) =
          paletteCost p.first.colors + paletteCost p.second.colors := by simp [paletteCost]
      _ = ratio j := by rw [p.first.cost, p.second.cost]; ring

-- “χ_f(B_j) = (33·4^j−27·3^j)/(10·4^j−8·3^j).”
-- The fractional number of the pinned recursive graph, using its finite LP.
theorem recursive_fractional_eq (j : Nat) :
    number (vertexSupport j).toList (recursiveAdj j) = ratio j := by
  apply le_antisymm
  · have hb : BddBelow (costs (vertexSupport j).toList (recursiveAdj j)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨cs,valid,_,rfl⟩
      exact List.sum_nonneg (by
        intro w hw
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
        exact (valid c hc).1)
    exact csInf_le hb (recursive_palette_feasible j)
  · exact recursive_fractional_lower j

end FractionalPlanar.Recursion
