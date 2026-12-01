import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import FractionalPlanar.FractionalColoring

/-! Exact fractional palettes for nonuniform demands on a pentagon. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

private def Feasible (P a b c d e : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
  a + b ≤ P ∧ b + c ≤ P ∧ c + d ≤ P ∧ d + e ≤ P ∧ e + a ≤ P ∧
  a + b + c + d + e ≤ 2 * P

private theorem Feasible.rotate {P a b c d e : ℝ} (h : Feasible P a b c d e) :
    Feasible P b c d e a := by
  obtain ⟨ha, hb, hc, hd, he, hab, hbc, hcd, hde, hea, hs⟩ := h
  exact ⟨hb, hc, hd, he, ha, hbc, hcd, hde, hea, hab, by linarith⟩

private theorem boost {P a b c d e : ℝ} (h : Feasible P a b c d e) :
    ∃ A, a ≤ A ∧ Feasible P A b c d e ∧
      (A + b = P ∨ e + A = P ∨ A + b + c + d + e = 2 * P) := by
  obtain ⟨ha, hb, hc, hd, he, hab, hbc, hcd, hde, hea, hs⟩ := h
  let A := min (P - b) (min (P - e) (2 * P - b - c - d - e))
  have hA : a ≤ A := le_min (by linarith) (le_min (by linarith) (by linarith))
  have hbA : A ≤ P - b := min_le_left _ _
  have heA : A ≤ P - e := (min_le_right _ _).trans (min_le_left _ _)
  have hsA : A ≤ 2 * P - b - c - d - e :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨A, hA, ⟨ha.trans hA, hb, hc, hd, he, by linarith, hbc, hcd, hde,
    by linarith, by linarith⟩, ?_⟩
  dsimp [A]
  simp only [min_def]
  split_ifs <;> first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

private theorem saturate {P a b c d e : ℝ} (h : Feasible P a b c d e) :
    ∃ A B C D E, a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ d ≤ D ∧ e ≤ E ∧
      Feasible P A B C D E ∧ A + B + C + D + E = 2 * P := by
  obtain ⟨A, ha, hA, ta⟩ := boost h
  obtain ⟨B, hb, hB, _⟩ := boost hA.rotate
  obtain ⟨C, hc, hC, tc⟩ := boost hB.rotate
  obtain ⟨D, hd, hD, td⟩ := boost hC.rotate
  obtain ⟨E, he, hE, _⟩ := boost hD.rotate
  have hf := hE.rotate
  refine ⟨A, B, C, D, E, ha, hb, hc, hd, he, hf, ?_⟩
  obtain ⟨hA0, hB0, hC0, hD0, hE0, hAB, hBC, hCD, hDE, hEA, hsum⟩ := hf
  -- Once tight, an edge or the total stays tight as the coordinates increase.
  have ea : A + B = P ∨ E + A = P ∨ A + B + C + D + E = 2 * P := by
    rcases ta with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  have ec : C + D = P ∨ B + C = P ∨ A + B + C + D + E = 2 * P := by
    rcases tc with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  have ed : D + E = P ∨ C + D = P ∨ A + B + C + D + E = 2 * P := by
    rcases td with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  -- Tight edges covering the pentagon include two disjoint edges.
  rcases ea with ab | ea | done
  · rcases ed with de | cd | done <;> first | exact done | linarith
  · rcases ec with cd | bc | done <;> first | exact done | linarith
  · exact done

/-- Adjacency around the five-vertex rim in cyclic order. -/
def pentagonAdj (u v : Fin 5) : Bool :=
  decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)

private def pairPalette (i j : Fin 5) (w p q : ℝ) : List (Color (Fin 5)) :=
  [(w*p*q, fun v => v == i || v == j),
   (w*p*(1-q), fun v => v == i),
   (w*(1-p)*q, fun v => v == j),
   (w*(1-p)*(1-q), fun _ => false)]

private theorem pair_cost (i j : Fin 5) (w p q : ℝ) :
    paletteCost (pairPalette i j w p q) = w := by
  simp [paletteCost, pairPalette]
  ring

private theorem pair_cover (i j v : Fin 5) (w p q : ℝ) (hij : i ≠ j) :
    vertexCover (pairPalette i j w p q) v =
      (if v = i then w*p else 0) + (if v = j then w*q else 0) := by
  by_cases hi : v = i
  · subst v
    simp [vertexCover, pairPalette, hij]
    ring
  · by_cases hj : v = j
    · subst v
      simp [vertexCover, pairPalette, hi]
      ring
    · simp [vertexCover, pairPalette, hi, hj]

private theorem pair_valid (i j : Fin 5) (w p q : ℝ) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hind : WeightedIndependence.Independent pentagonAdj (fun v => v == i || v == j)) :
    ∀ c ∈ pairPalette i j w p q, 0 ≤ c.1 ∧
      WeightedIndependence.Independent pentagonAdj c.2 := by
  have hi : WeightedIndependence.Independent pentagonAdj (fun v => v == i) := by
    intro u v huv hu
    have hv := hind u v huv (by simp [hu])
    simpa using (Bool.or_eq_false_iff.mp hv).1
  have hj : WeightedIndependence.Independent pentagonAdj (fun v => v == j) := by
    intro u v huv hu
    have hv := hind u v huv (by simp [hu])
    simpa using (Bool.or_eq_false_iff.mp hv).2
  intro c hc
  simp only [pairPalette, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨mul_nonneg (mul_nonneg hw hp) hq, hind⟩
  · exact ⟨mul_nonneg (mul_nonneg hw hp) (sub_nonneg.mpr hq'), hi⟩
  · exact ⟨mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hp')) hq, hj⟩
  · exact ⟨mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hp')) (sub_nonneg.mpr hq'),
      fun _ _ _ _ => rfl⟩

private theorem thinning {a A : ℝ} (ha : 0 ≤ a) (h : a ≤ A) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ A * p = a := by
  by_cases hA : 0 < A
  · exact ⟨a / A, div_nonneg ha hA.le, (div_le_iff₀ hA).2 (by simpa using h),
      mul_div_cancel₀ _ hA.ne'⟩
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩

-- “On a cycle of length k, rational nonnegative demands f(v) can be supplied
-- from a pool of size C>0 if and only if adjacent demands sum to at most C
-- and, for k=2m+1, their total is at most mC.”
-- The sufficiency direction for k=5, in the real independent-set LP.
theorem pentagon_demand_palette (P : ℝ) (f : Fin 5 → ℝ)
    (hn : ∀ v, 0 ≤ f v)
    (h01 : f 0 + f 1 ≤ P) (h12 : f 1 + f 2 ≤ P) (h23 : f 2 + f 3 ≤ P)
    (h34 : f 3 + f 4 ≤ P) (h40 : f 4 + f 0 ≤ P)
    (hs : f 0 + f 1 + f 2 + f 3 + f 4 ≤ 2 * P) :
    ∃ colors : List (Color (Fin 5)), paletteCost colors = P ∧
      (∀ c ∈ colors, 0 ≤ c.1 ∧ WeightedIndependence.Independent pentagonAdj c.2) ∧
      ∀ v, vertexCover colors v = f v := by
  obtain ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hf, ht⟩ :=
    saturate ⟨hn 0, hn 1, hn 2, hn 3, hn 4, h01, h12, h23, h34, h40, hs⟩
  obtain ⟨_, _, _, _, _, hAB, hBC, hCD, hDE, hEA, _⟩ := hf
  obtain ⟨p, hp, hp', pa⟩ := thinning (hn 0) hA
  obtain ⟨q, hq, hq', qb⟩ := thinning (hn 1) hB
  obtain ⟨r, hr, hr', rc⟩ := thinning (hn 2) hC
  obtain ⟨s, hs₀, hs', sd⟩ := thinning (hn 3) hD
  obtain ⟨t, ht₀, ht', te⟩ := thinning (hn 4) hE
  let ab := pairPalette 0 2 (P - D - E) p r
  let bc := pairPalette 1 3 (P - E - A) q s
  let cd := pairPalette 2 4 (P - A - B) r t
  let de := pairPalette 3 0 (P - B - C) s p
  let ea := pairPalette 4 1 (P - C - D) t q
  have cost_append (l m : List (Color (Fin 5))) :
      paletteCost (l ++ m) = paletteCost l + paletteCost m := by
    simp [paletteCost, List.sum_append]
  have cover_append (l m : List (Color (Fin 5))) (v : Fin 5) :
      vertexCover (l ++ m) v = vertexCover l v + vertexCover m v := by
    simp [vertexCover, List.sum_append]
  refine ⟨ab ++ bc ++ cd ++ de ++ ea, ?_, ?_, ?_⟩
  · simp only [cost_append, ab, bc, cd, de, ea, pair_cost]
    linarith
  · have i02 : WeightedIndependence.Independent pentagonAdj
        (fun v => v == 0 || v == 2) := by unfold WeightedIndependence.Independent; decide
    have i13 : WeightedIndependence.Independent pentagonAdj
        (fun v => v == 1 || v == 3) := by unfold WeightedIndependence.Independent; decide
    have i24 : WeightedIndependence.Independent pentagonAdj
        (fun v => v == 2 || v == 4) := by unfold WeightedIndependence.Independent; decide
    have i30 : WeightedIndependence.Independent pentagonAdj
        (fun v => v == 3 || v == 0) := by unfold WeightedIndependence.Independent; decide
    have i41 : WeightedIndependence.Independent pentagonAdj
        (fun v => v == 4 || v == 1) := by unfold WeightedIndependence.Independent; decide
    intro color hcolor
    simp only [List.mem_append] at hcolor
    rcases hcolor with ((((h | h) | h) | h) | h)
    · exact pair_valid _ _ _ _ _ (by linarith) hp hp' hr hr' i02 color h
    · exact pair_valid _ _ _ _ _ (by linarith) hq hq' hs₀ hs' i13 color h
    · exact pair_valid _ _ _ _ _ (by linarith) hr hr' ht₀ ht' i24 color h
    · exact pair_valid _ _ _ _ _ (by linarith) hs₀ hs' hp hp' i30 color h
    · exact pair_valid _ _ _ _ _ (by linarith) ht₀ ht' hq hq' i41 color h
  · have ne02 : (0 : Fin 5) ≠ 2 := by decide
    have ne13 : (1 : Fin 5) ≠ 3 := by decide
    have ne24 : (2 : Fin 5) ≠ 4 := by decide
    have ne30 : (3 : Fin 5) ≠ 0 := by decide
    have ne41 : (4 : Fin 5) ≠ 1 := by decide
    intro v
    simp only [cover_append, ab, bc, cd, de, ea, pair_cover _ _ _ _ _ _ ne02,
      pair_cover _ _ _ _ _ _ ne13, pair_cover _ _ _ _ _ _ ne24,
      pair_cover _ _ _ _ _ _ ne30, pair_cover _ _ _ _ _ _ ne41]
    fin_cases v <;> simp <;>
      first | linear_combination pa - p * ht | linear_combination qb - q * ht |
        linear_combination rc - r * ht | linear_combination sd - s * ht |
        linear_combination te - t * ht

end FractionalPlanar.Recursion
