import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import FractionalPlanar.FractionalColoring

/-! Coupling two finite weighted palettes within one shared boundary pattern. -/

namespace FractionalPlanar.FractionalColoring

variable {V : Type*}

private theorem sum_flatMap_map {α β : Type*} (xs : List α) (ys : α → List β)
    (f : β → ℝ) :
    ((xs.flatMap ys).map f).sum = (xs.map fun x => ((ys x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_cols {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℝ) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => induction ys <;> simp_all
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      ring

/-- “Glue the resulting pentagon colorings to the central triangle by separate
permutations within the pools along each shared edge.” This lemma couples one
positive-mass boundary pattern of one pool. The two lists agree on membership
at every shared vertex, and the coupling preserves each list's coverage on
its own support. -/
theorem couple_palette_pattern (left right : List (Color V))
    (L R : V → Prop) (adjL adjR : V → V → Bool) (M : ℝ)
    (hM : 0 < M) (hmL : paletteCost left = M) (hmR : paletteCost right = M)
    (hL : ∀ a ∈ left, 0 ≤ a.1 ∧ WeightedIndependence.Independent adjL a.2)
    (hR : ∀ b ∈ right, 0 ≤ b.1 ∧ WeightedIndependence.Independent adjR b.2)
    (edgeL : ∀ u v, adjL u v = true → L u ∧ L v)
    (edgeR : ∀ u v, adjR u v = true → R u ∧ R v)
    (agree : ∀ a ∈ left, ∀ b ∈ right, ∀ v, L v → R v → a.2 v = b.2 v) :
    ∃ colors : List (Color V), paletteCost colors = M ∧
      (∀ c ∈ colors, 0 ≤ c.1 ∧
        WeightedIndependence.Independent (fun u v => adjL u v || adjR u v) c.2) ∧
      (∀ v, L v → vertexCover colors v = vertexCover left v) ∧
      ∀ v, R v → vertexCover colors v = vertexCover right v := by
  classical
  let combine (a b : Color V) : Color V :=
    (a.1 * b.1 / M, fun v => if L v then a.2 v else b.2 v)
  let colors := left.flatMap fun a => right.map (combine a)
  have left_val (a b : Color V) (v : V) (hv : L v) :
      (combine a b).2 v = a.2 v := if_pos hv
  have right_val (a : Color V) (ha : a ∈ left) (b : Color V) (hb : b ∈ right)
      (v : V) (hv : R v) : (combine a b).2 v = b.2 v := by
    by_cases hl : L v
    · rw [left_val _ _ _ hl, agree a ha b hb v hl hv]
    · exact if_neg hl
  have row (a : Color V) :
      (right.map fun b => a.1 * b.1 / M).sum = a.1 := by
    simp only [mul_div_assoc, List.sum_map_mul_left]
    simp only [div_eq_mul_inv, List.sum_map_mul_right]
    rw [← paletteCost, hmR, mul_inv_cancel₀ hM.ne', mul_one]
  have col (b : Color V) :
      (left.map fun a => a.1 * b.1 / M).sum = b.1 := by
    simp only [mul_div_assoc, List.sum_map_mul_right]
    rw [← paletteCost, hmL, mul_div_cancel₀ _ hM.ne']
  refine ⟨colors, ?_, ?_, ?_, ?_⟩
  · simp only [colors, paletteCost, sum_flatMap_map, List.map_map]
    change (left.map fun a => (right.map fun b => a.1 * b.1 / M).sum).sum = M
    simpa only [row, paletteCost] using hmL
  · intro c hc
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    refine ⟨div_nonneg (mul_nonneg (hL a ha).1 (hR b hb).1) hM.le, ?_⟩
    intro u v he hu
    rcases Bool.or_eq_true_iff.mp he with hl | hr
    · obtain ⟨huL, hvL⟩ := edgeL u v hl
      rw [left_val _ _ _ huL] at hu
      rw [left_val _ _ _ hvL]
      exact (hL a ha).2 u v hl hu
    · obtain ⟨huR, hvR⟩ := edgeR u v hr
      rw [right_val a ha b hb u huR] at hu
      rw [right_val a ha b hb v hvR]
      exact (hR b hb).2 u v hr hu
  · intro v hv
    simp only [colors, vertexCover, sum_flatMap_map, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    change (right.map fun b => if (combine a b).2 v then (combine a b).1 else 0).sum =
      (if a.2 v then a.1 else 0)
    simp only [left_val _ _ _ hv]
    cases ha : a.2 v
    · simp
    · simpa [ha, combine] using row a
  · intro v hv
    simp only [colors, vertexCover, sum_flatMap_map, List.map_map]
    change (left.map fun a => (right.map fun b =>
      if (combine a b).2 v then (combine a b).1 else 0).sum).sum = _
    rw [sum_cols]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have eq :
        (left.map fun a => if (combine a b).2 v then (combine a b).1 else 0) =
        (left.map fun a => if b.2 v then a.1 * b.1 / M else 0) := by
      apply List.map_congr_left
      intro a ha
      rw [right_val a ha b hb v hv]
    rw [eq]
    cases hbv : b.2 v
    · simp
    · simpa [hbv] using col b

end FractionalPlanar.FractionalColoring
