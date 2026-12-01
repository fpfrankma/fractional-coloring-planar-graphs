import FractionalPlanar.Recursion.RecursiveIntersections
import FractionalPlanar.Recursion.RecursiveFourCycles
import FractionalPlanar.Recursion.WeightRecurrence
import FractionalPlanar.FractionalColoring
import Mathlib.Tactic.Positivity

/-! The integer weight certificate on the labelled recursion. -/

namespace FractionalPlanar.Recursion

private def selected (f : String → Bool) (v : String) : ℝ :=
  if f v then 1 else 0

private def overlap (f : String → Bool) (v : String) : ℝ :=
  if f "x" then selected f v else 0

private def Respects (f : String → Bool) (E : List (String × String)) : Prop :=
  ∀ u v, orderedEdge u v ∈ E → ¬ (f u = true ∧ f v = true)

private theorem pair_le {f : String → Bool} {E : List (String × String)}
    (h : Respects f E) {u v : String} (he : orderedEdge u v ∈ E) :
    selected f u + selected f v ≤ 1 := by
  have hn := h u v he
  cases hu : f u <;> cases hv : f v <;> simp [selected, hu, hv] at hn ⊢

private theorem triple_le {f : String → Bool} {E : List (String × String)}
    (h : Respects f E) {u v w : String} (huv : orderedEdge u v ∈ E)
    (hvw : orderedEdge v w ∈ E) (hwu : orderedEdge w u ∈ E) :
    selected f u + selected f v + selected f w ≤ 1 := by
  have h₁ := h u v huv
  have h₂ := h v w hvw
  have h₃ := h w u hwu
  cases hu : f u <;> cases hv : f v <;> cases hw : f w <;>
    simp_all [selected]

private theorem direct {f : String → Bool} {E : List (String × String)}
    (h : Respects f E) {u v t : String} (huv : orderedEdge u v ∈ E)
    (hvt : orderedEdge v t ∈ E) (htu : orderedEdge t u ∈ E)
    (hxt : orderedEdge "x" t ∈ E) :
    selected f "x" + (selected f u + selected f v + selected f t) - 1
      ≤ overlap f u + overlap f v := by
  have ht := triple_le h huv hvt htu
  have hx := pair_le h hxt
  cases he : f "x"
  · have hz : selected f "x" = 0 := by simp [selected, he]
    simp [overlap, he, hz]
    linarith
  · have ho : selected f "x" = 1 := by simp [selected, he]
    simp [overlap, he, ho] at hx ⊢
    linarith

private theorem indirect {f : String → Bool} {E : List (String × String)}
    (h : Respects f E) {u v t z w : String} (huv : orderedEdge u v ∈ E)
    (hvt : orderedEdge v t ∈ E) (htu : orderedEdge t u ∈ E)
    (htz : orderedEdge t z ∈ E) (hzw : orderedEdge z w ∈ E)
    (hwt : orderedEdge w t ∈ E) (hxw : orderedEdge "x" w ∈ E) :
    overlap f u + overlap f v ≤
      1 - (selected f t + selected f z + selected f w) + overlap f z := by
  have ht := triple_le h huv hvt htu
  have hs := triple_le h htz hzw hwt
  have hx := pair_le h hxw
  cases he : f "x"
  · simp [overlap, he]
    linarith
  · have ho : selected f "x" = 1 := by simp [selected, he]
    simp [overlap, he, ho] at hx ⊢
    linarith

private def baseLabels (p : String) : List String :=
  ["p1", "p2", "p3", "q1", "q2", "q3"].map (p ++ ·)

private def layerLabels (p : String) : List String :=
  (["b", "Bv1", "By1", "Bv2", "Bv3", "By3",
    "c", "Cv1", "Cy1", "Cv2", "Cv3", "Cy3",
    "By2", "BD2_a", "BD2w", "By4", "BD4_a", "BD4w",
    "Cy2", "CD2_a", "CD2w", "Cy4", "CD4_a", "CD4w"].map (p ++ ·)) ++ ["x", "x", "x"]

private def tally (f : String → Bool) (labels : List String) : ℝ :=
  (labels.map (selected f)).sum

private theorem tally_append (f : String → Bool) (l r : List String) :
    tally f (l ++ r) = tally f l + tally f r := by
  simp [tally]

private theorem tally_repeat (f : String → Bool) (n : Nat) (l : List String) :
    tally f ((List.replicate n l).flatten) = n * tally f l := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, tally_append, ih, Nat.cast_succ]
    ring

/-- The manuscript's recursive multiset of unit weights. Repeated labels
represent addition of weights at vertices shared by the glued copies. -/
def weightLabels : Nat → String → List String
  | 0, p => baseLabels p
  | j+1, p =>
    weightLabels j (p ++ Copy.b2.prefix) ++ weightLabels j (p ++ Copy.b4.prefix) ++
    weightLabels j (p ++ Copy.c2.prefix) ++ weightLabels j (p ++ Copy.c4.prefix) ++
    (List.replicate (3^j) (layerLabels p)).flatten

local macro "base_edge" : tactic =>
  `(tactic| simp [baseEdges, triangle, List.mem_append])

local macro "skeleton_edge" : tactic =>
  `(tactic| simp [skeleton, layer_expanded, triangle, String.append_assoc])

private theorem base_bound (f : String → Bool) (p : String)
    (h : Respects f (baseEdges p)) :
    tally f (baseLabels p) + overlap f (p ++ "a") ≤ 2 := by
  have hp := triple_le h (u := p ++ "p1") (v := p ++ "p2") (w := p ++ "p3")
    (by base_edge) (by base_edge) (by base_edge)
  have hq := triple_le h (u := p ++ "q1") (v := p ++ "q2") (w := p ++ "q3")
    (by base_edge) (by base_edge) (by base_edge)
  have hx₁ := pair_le h (u := "x") (v := p ++ "p1") (by base_edge)
  have hx₂ := pair_le h (u := "x") (v := p ++ "q1") (by base_edge)
  have ha₁ := pair_le h (u := p ++ "a") (v := p ++ "p2") (by base_edge)
  have ha₂ := pair_le h (u := p ++ "a") (v := p ++ "q2") (by base_edge)
  have h₃ := pair_le h (u := p ++ "p3") (v := p ++ "q3") (by base_edge)
  simp only [baseLabels, tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases both : f "x" = true ∧ f (p ++ "a") = true
  · obtain ⟨hx, ha⟩ := both
    have hxe : selected f "x" = 1 := by simp [selected, hx]
    have hae : selected f (p ++ "a") = 1 := by simp [selected, ha]
    simp [overlap, hx, hae, hxe] at hx₁ hx₂ ha₁ ha₂ ⊢
    linarith
  · have hz : overlap f (p ++ "a") = 0 := by
      cases hx : f "x" <;> cases ha : f (p ++ "a") <;>
        simp [overlap, selected, hx, ha] at both ⊢
    linarith

set_option maxHeartbeats 2000000 in
private theorem layer_bound (f : String → Bool) (p : String)
    (h : Respects f (skeleton p)) :
    3 * overlap f (p ++ "a") + tally f (layerLabels p) ≤ 8 +
      (overlap f ((p ++ Copy.b2.prefix) ++ "a") +
       overlap f ((p ++ Copy.b4.prefix) ++ "a") +
       overlap f ((p ++ Copy.c2.prefix) ++ "a") +
       overlap f ((p ++ Copy.c4.prefix) ++ "a")) := by
  have hB1 := direct h (u := p ++ "b") (v := p ++ "Bv1") (t := p ++ "By1")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have hB2 := indirect h (u := p ++ "Bv1") (v := p ++ "Bv2") (t := p ++ "By2") (z := p ++ "BD2_a") (w := p ++ "BD2w")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have hB3 := direct h (u := p ++ "Bv2") (v := p ++ "Bv3") (t := p ++ "By3")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have hB4 := indirect h (u := p ++ "Bv3") (v := p ++ "a") (t := p ++ "By4") (z := p ++ "BD4_a") (w := p ++ "BD4w")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have hC1 := direct h (u := p ++ "c") (v := p ++ "Cv1") (t := p ++ "Cy1")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have hC2 := indirect h (u := p ++ "Cv1") (v := p ++ "Cv2") (t := p ++ "Cy2") (z := p ++ "CD2_a") (w := p ++ "CD2w")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have hC3 := direct h (u := p ++ "Cv2") (v := p ++ "Cv3") (t := p ++ "Cy3")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have hC4 := indirect h (u := p ++ "Cv3") (v := p ++ "a") (t := p ++ "Cy4") (z := p ++ "CD4_a") (w := p ++ "CD4w")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have habc := triple_le h (u := p ++ "a") (v := p ++ "b") (w := p ++ "c")
    (by skeleton_edge) (by skeleton_edge) (by skeleton_edge)
  have hq : overlap f (p ++ "a") + overlap f (p ++ "b") + overlap f (p ++ "c")
      ≤ selected f "x" := by
    cases hx : f "x"
    · simp [overlap, selected, hx]
    · have he : selected f "x" = 1 := by simp [selected, hx]
      simpa [overlap, hx, he] using habc
  simp only [layerLabels, tally, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Copy.prefix, String.append_assoc,
    String.reduceAppend]
  linarith only [hB1, hB2, hB3, hB4, hC1, hC2, hC3, hC4, hq]

private theorem recursive_bound (j : Nat) (p : String) (f : String → Bool)
    (h : Respects f (recursion j p)) :
    tally f (weightLabels j p) + (certificateData j).1 * overlap f (p ++ "a") ≤
      (certificateData j).2.1 := by
  induction j generalizing p with
  | zero => simpa [weightLabels, certificateData] using base_bound f p h
  | succ j ih =>
    have hc (c : Copy) : Respects f (recursion j (p ++ c.prefix)) :=
      fun u v he => h u v ((mem_layer p (recursion j) _).mpr (Or.inr ⟨c, he⟩))
    have hs : Respects f (skeleton p) :=
      fun u v he => h u v ((mem_layer p (recursion j) _).mpr (Or.inl he))
    have h₁ := ih _ (hc .b2)
    have h₂ := ih _ (hc .b4)
    have h₃ := ih _ (hc .c2)
    have h₄ := ih _ (hc .c4)
    have hd : (certificateData j).1 = (3 : ℝ)^j := by rw [certificateData_closed]
    simp only [weightLabels, tally_append, tally_repeat, Nat.cast_pow, Nat.cast_ofNat,
      certificateData, ← hd]
    apply lift_weight_bound _ _ _ _ _ _ (by rw [hd]; positivity) (layer_bound f p hs)
    rw [mul_add, mul_add, mul_add]
    linarith only [h₁, h₂, h₃, h₄]

open scoped BigOperators
open WeightedIndependence

/-- Integer vertex weights for the pinned labelled recursion. -/
def recursiveWeight (j : Nat) (v : String) : Nat := (weightLabels j "").count v

private theorem labels_incident (j : Nat) (p v : String)
    (hv : v ∈ weightLabels j p) : Incident (recursion j p) v := by
  induction j generalizing p with
  | zero =>
    rw [weightLabels, baseLabels, List.mem_map] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [recursion, baseEdges, incident_append, incident_triangle]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | succ j ih =>
    simp only [weightLabels, List.mem_append] at hv
    apply (incident_layer p (recursion j) v).mpr
    rcases hv with (((hb | hd) | hc) | he) | hlocal
    · exact Or.inr ⟨.b2, ih _ hb⟩
    · exact Or.inr ⟨.b4, ih _ hd⟩
    · exact Or.inr ⟨.c2, ih _ hc⟩
    · exact Or.inr ⟨.c4, ih _ he⟩
    · obtain ⟨l, hl, hv⟩ := List.mem_flatten.mp hlocal
      obtain rfl := List.eq_of_mem_replicate hl
      rw [layerLabels, List.mem_append, List.mem_map] at hv
      apply Or.inl
      rcases hv with ⟨s, hs, rfl⟩ | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rw [skeleton, layer_expanded]
        simp only [List.append_nil, incident_append, incident_triangle, incident_edge,
          String.append_assoc, String.reduceAppend]
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp
      · have he : v = "x" := by simpa using hx
        subst v
        rw [skeleton, layer_expanded]
        simp only [List.append_nil, incident_append, incident_edge, true_or, or_true]

private theorem mem_support (j : Nat) (v : String) :
    v ∈ vertexSupport j ↔ Incident (recursion j "") v := by
  simp only [vertexSupport, List.mem_toFinset, List.mem_flatMap, Prod.exists, Incident,
    List.mem_cons, List.not_mem_nil, or_false]

private theorem tally_count (f : String → Bool) (s : Finset String) (l : List String)
    (hs : ∀ v ∈ l, v ∈ s) :
    tally f l = ∑ v ∈ s, (l.count v : ℝ) * selected f v := by
  induction l with
  | nil => simp [tally]
  | cons a l ih =>
    have ha := hs a List.mem_cons_self
    have ht := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    simp only [tally, List.map_cons, List.sum_cons] at ht ⊢
    rw [ht]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq s a (selected f), ite_eq_left ha, add_comm]

private theorem weightOf_eq_tally (j : Nat) (f : String → Bool) :
    (weightOf (vertexSupport j).toList (recursiveWeight j) f : ℝ) =
      tally f (weightLabels j "") := by
  rw [tally_count f (vertexSupport j) _ (fun v hv => (mem_support j v).mpr (labels_incident j "" v hv))]
  simp only [weightOf, Finset.toList_toFinset, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases h : f v <;> simp [selected, recursiveWeight, h]

private theorem labels_length (j : Nat) (p : String) :
    ((weightLabels j p).length : ℝ) = (certificateData j).2.2 := by
  induction j generalizing p with
  | zero => norm_num [weightLabels, baseLabels, certificateData]
  | succ j ih =>
    have hd : (certificateData j).1 = (3 : ℝ)^j := by rw [certificateData_closed]
    simp only [weightLabels, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, List.length_map, layerLabels, Nat.cast_add, ih, certificateData, hd]
    norm_num
    ring

/-- C5, weight total for the witness to “χ_f(B_j) ≥
(33·4^j−27·3^j)/(10·4^j−8·3^j)”. -/
theorem recursive_total_weight (j : Nat) :
    (totalWeight (vertexSupport j).toList (recursiveWeight j) : ℝ) =
      33 * 4^j - 27 * 3^j := by
  have h := weightOf_eq_tally j (fun _ => true)
  simp only [weightOf, ite_true] at h
  unfold totalWeight
  rw [h]
  have hall (l : List String) : tally (fun _ => true) l = (l.length : ℝ) := by
    induction l with
    | nil => simp [tally]
    | cons a l ih =>
      change 1 + tally (fun _ => true) l = ((l.length + 1 : Nat) : ℝ)
      rw [ih, Nat.cast_add, Nat.cast_one, add_comm]
  rw [hall, labels_length, certificateData_closed]

/-- Boolean adjacency of the pinned graph on its string labels. -/
def recursiveAdj (j : Nat) (u v : String) : Bool :=
  decide (u ≠ v ∧ ((u, v) ∈ recursion j "" ∨ (v, u) ∈ recursion j ""))

/-- On the actual vertex type, the Boolean LP adjacency is graph adjacency. -/
theorem recursiveAdj_iff (j : Nat) (u v : vertexSupport j) :
    recursiveAdj j u.val v.val = true ↔ (recursiveGraph j).Adj u v := by
  simp only [recursiveAdj, recursiveGraph, decide_eq_true_eq, SimpleGraph.fromRel_adj,
    ne_eq, Subtype.coe_inj]

private theorem adjacent_mem (j : Nat) {u v : String} (h : recursiveAdj j u v = true) :
    u ∈ vertexSupport j ∧ v ∈ vertexSupport j := by
  rw [mem_support, mem_support]
  rcases (of_decide_eq_true h).2 with he | he
  · exact ⟨⟨u, v, he, Or.inl rfl⟩, ⟨u, v, he, Or.inr rfl⟩⟩
  · exact ⟨⟨v, u, he, Or.inr rfl⟩, ⟨v, u, he, Or.inl rfl⟩⟩

private theorem respects_of_independent (j : Nat) (f : String → Bool)
    (hf : Independent (recursiveAdj j) f) : Respects f (recursion j "") := by
  intro u v he ⟨hu, hv⟩
  unfold orderedEdge at he
  split at he
  · have hn := recursive_edges_distinct j u v he
    have h := hf u v (by simp [recursiveAdj, hn, he]) hu
    simp [hv] at h
  · have hn := Ne.symm (recursive_edges_distinct j v u he)
    have h := hf u v (by simp [recursiveAdj, hn, he]) hu
    simp [hv] at h

/-- C5, independent-set cap for the witness to “χ_f(B_j) ≥
(33·4^j−27·3^j)/(10·4^j−8·3^j)”. -/
theorem recursive_independent_cap (j : Nat) (f : String → Bool)
    (hf : ∀ u v : vertexSupport j, (recursiveGraph j).Adj u v →
      f u.val = true → f v.val = false) :
    (weightOf (vertexSupport j).toList (recursiveWeight j) f : ℝ) ≤
      10 * 4^j - 8 * 3^j := by
  have hind : Independent (recursiveAdj j) f := by
    intro u v h hu
    obtain ⟨hu', hv'⟩ := adjacent_mem j h
    exact hf ⟨u, hu'⟩ ⟨v, hv'⟩ ((recursiveAdj_iff j _ _).mp h) hu
  have h := recursive_bound j "" f (respects_of_independent j f hind)
  rw [certificateData_closed] at h
  have hq : 0 ≤ overlap f ("" ++ "a") := by
    unfold overlap selected
    split <;> simp
    split <;> norm_num
  rw [weightOf_eq_tally]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hq)) h

end FractionalPlanar.Recursion
