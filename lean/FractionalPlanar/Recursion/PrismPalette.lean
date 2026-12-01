import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import FractionalPlanar.PalettePool
import FractionalPlanar.Recursion.RecursiveIntersections

/-! The base palette for the twice-subdivided prism in the recipe. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

set_option maxRecDepth 2048

private def suffix : Fin 8 → String := !["x", "a", "p1", "p2", "p3", "q1", "q2", "q3"]

/-- The apex is shared, and every other base vertex carries the copy prefix. -/
def prismLabel (p : String) (i : Fin 8) : String :=
  if i = 0 then "x" else p ++ suffix i

private theorem label_injective (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length) :
    Function.Injective (prismLabel p) := by
  rcases hp with rfl | hp
  · exact (by decide : ∀ i j : Fin 8, prismLabel "" i = prismLabel "" j → i = j)
  have away (s : String) : p ++ s ≠ "x" := by
    intro h
    have hl := congrArg (fun t : String => t.toList.length) h
    rw [String.toList_append, List.length_append] at hl
    change p.toList.length + s.toList.length = 1 at hl
    omega
  intro i j h
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · exact hi.trans hj.symm
  · exact (away _ (by simpa [prismLabel, hi, hj] using h.symm)).elim
  · exact (away _ (by simpa [prismLabel, hi, hj] using h)).elim
  · have hs : suffix i = suffix j := by simpa [prismLabel, hi, hj] using h
    exact (by decide : ∀ i j : Fin 8, suffix i = suffix j → i = j) i j hs

private def numberedEdges : List (Fin 8 × Fin 8) :=
  [(2,3), (3,4), (4,2), (5,6), (6,7), (7,5), (4,7), (0,2), (0,5), (1,3), (1,6)]

private theorem recipe_edges (p : String) : recursion 0 p =
    numberedEdges.map (fun (u,v) => orderedEdge (prismLabel p u) (prismLabel p v)) := by
  rfl

-- “Take a triangular prism and subdivide two matching edges once, naming the subdivision vertices x,a.”
-- Every incident vertex of the base edge list is one of its eight labelled vertices.
theorem prism_incident_label (p v : String) (hv : Incident (recursion 0 p) v) :
    ∃ i : Fin 8, v = prismLabel p i := by
  obtain ⟨u,w,he,hv⟩ := hv
  rw [recipe_edges,List.mem_map] at he
  obtain ⟨⟨i,j⟩,_,he⟩ := he
  change orderedEdge (prismLabel p i) (prismLabel p j) = (u,w) at he
  unfold orderedEdge at he
  split at he <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he <;>
    rcases hv with rfl | rfl <;> first | exact ⟨i,rfl⟩ | exact ⟨j,rfl⟩

/-- Boolean adjacency of the depth-zero edge recipe at prefix `p`. -/
def prismAdj (p : String) (u v : String) : Bool :=
  decide (u ≠ v ∧ ((u,v) ∈ recursion 0 p ∨ (v,u) ∈ recursion 0 p))

private def liftPool (p : String) (cs : List (ℝ × List (Fin 8))) : List (Color String) :=
  cs.map fun (w, ids) => (w, fun v => (ids.map (prismLabel p)).contains v)

private theorem lift_membership (p : String) (inj : Function.Injective (prismLabel p))
    (ids : List (Fin 8)) (i : Fin 8) :
    (ids.map (prismLabel p)).contains (prismLabel p i) = ids.contains i := by
  simp [Bool.eq_iff_iff, List.mem_map, inj.eq_iff]

private theorem lift_cost (p : String) (cs : List (ℝ × List (Fin 8))) :
    paletteCost (liftPool p cs) = (cs.map Prod.fst).sum := by
  simp [paletteCost, liftPool, List.map_map, Function.comp_def]

private theorem lift_cover (p : String) (inj : Function.Injective (prismLabel p))
    (cs : List (ℝ × List (Fin 8))) (i : Fin 8) :
    vertexCover (liftPool p cs) (prismLabel p i) =
      (cs.map fun (w, ids) => if ids.contains i then w else 0).sum := by
  simp [vertexCover, liftPool, List.map_map, Function.comp_def, List.mem_map, inj.eq_iff]

private theorem lift_independent (p : String) (inj : Function.Injective (prismLabel p))
    (ids : List (Fin 8)) (h : ∀ e ∈ numberedEdges, ¬ (e.1 ∈ ids ∧ e.2 ∈ ids)) :
    WeightedIndependence.Independent (prismAdj p) (fun v => (ids.map (prismLabel p)).contains v) := by
  intro u v he hu
  have noEdge (s t : String) (hst : (s,t) ∈ recursion 0 p) :
      ¬ (s ∈ ids.map (prismLabel p) ∧ t ∈ ids.map (prismLabel p)) := by
    rw [recipe_edges, List.mem_map] at hst
    obtain ⟨⟨i,j⟩, hij, eq⟩ := hst
    have hn := h (i,j) hij
    change orderedEdge (prismLabel p i) (prismLabel p j) = (s,t) at eq
    unfold orderedEdge at eq
    split at eq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      simpa [List.mem_map, inj.eq_iff] using hn
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      simpa [List.mem_map, inj.eq_iff, and_comm] using hn
  apply Bool.eq_false_iff.mpr
  intro hv
  have memU : u ∈ ids.map (prismLabel p) := by simpa using hu
  have memV : v ∈ ids.map (prismLabel p) := by simpa using hv
  rcases (of_decide_eq_true he).2 with he | he
  · exact noEdge u v he ⟨memU, memV⟩
  · exact noEdge v u he ⟨memV, memU⟩

private noncomputable def firstClasses (u s m : ℝ) : List (ℝ × List (Fin 8)) :=
  [(u/2, [0,1,4]), (u/2, [0,1,7]), (s/2, [0,4,6]), (s/2, [0,3,7]),
    (m-s, [0,3,6])]

private noncomputable def secondClasses (s m t n : ℝ) : List (ℝ × List (Fin 8)) :=
  [(s/2, [1,4,5]), (s/2, [1,2,7]), (m-s, [1,2,5]),
    (t/4, [4,5]), (t/4, [4,6]), (t/4, [2,7]), (t/4, [3,7]),
    ((n-t)/2, [2,5]), ((n-t)/2, [3,6])]

private theorem class_valid (p : String) (inj : Function.Injective (prismLabel p))
    (w : ℝ) (ids : List (Fin 8)) (b : Bool) (hw : 0 ≤ w)
    (ok : numberedEdges.all (fun (i,j) => !(ids.contains i && ids.contains j)) = true)
    (apex : ids.contains 0 = b) :
    (0 ≤ w ∧ WeightedIndependence.Independent (prismAdj p)
      (fun v => (ids.map (prismLabel p)).contains v)) ∧
      (ids.map (prismLabel p)).contains "x" = b := by
  refine ⟨⟨hw, lift_independent p inj ids ?_⟩, ?_⟩
  · intro e he ⟨hi, hj⟩
    have hc := List.all_eq_true.mp ok e he
    change !(ids.contains e.1 && ids.contains e.2) = true at hc
    simp [hi, hj] at hc
  · change (ids.map (prismLabel p)).contains (prismLabel p 0) = b
    rw [lift_membership p inj, apex]

private theorem first_valid (p : String) (inj : Function.Injective (prismLabel p))
    (u s m : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s) (hm : s ≤ m) :
    ∀ c ∈ liftPool p (firstClasses u s m),
      (0 ≤ c.1 ∧ WeightedIndependence.Independent (prismAdj p) c.2) ∧ c.2 "x" = true := by
  intro c hc
  obtain ⟨⟨w, ids⟩, h, rfl⟩ := List.mem_map.mp hc
  simp only [firstClasses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact class_valid p inj _ _ true (by linarith) (by decide) (by decide)

private theorem second_valid (p : String) (inj : Function.Injective (prismLabel p))
    (s m t n : ℝ) (hs : 0 ≤ s) (hm : s ≤ m) (ht : 0 ≤ t) (hn : t ≤ n) :
    ∀ c ∈ liftPool p (secondClasses s m t n),
      (0 ≤ c.1 ∧ WeightedIndependence.Independent (prismAdj p) c.2) ∧ c.2 "x" = false := by
  intro c hc
  obtain ⟨⟨w, ids⟩, h, rfl⟩ := List.mem_map.mp hc
  simp only [secondClasses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact class_valid p inj _ _ false (by linarith) (by decide) (by decide)

-- “Choose unit palettes for x and a with intersection of size u=u_0.”
-- The base construction uses the labelled edges of recursion 0, with either
-- the root prefix or any prefix long enough for a recursive copy.
theorem labelled_prism_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (r : ℝ) (hr₃ : 3 ≤ r) (hr₄ : r ≤ 33 / 10) :
    ∃ first second : List (Color String),
      paletteCost first = 1 ∧ paletteCost second = r - 1 ∧
      (∀ c ∈ first, (0 ≤ c.1 ∧ WeightedIndependence.Independent (prismAdj p) c.2) ∧
        c.2 "x" = true) ∧
      (∀ c ∈ second, (0 ≤ c.1 ∧ WeightedIndependence.Independent (prismAdj p) c.2) ∧
        c.2 "x" = false) ∧
      (∀ i : Fin 8, vertexCover first (prismLabel p i) +
        vertexCover second (prismLabel p i) = 1) ∧
      vertexCover first "x" = 1 ∧ vertexCover second "x" = 0 ∧
      vertexCover first (p ++ "a") = 2 * r - 6 := by
  let u := 2 * r - 6
  let m := 1 - u
  let n := r - 2 + u
  let q := (2 - u) / (r - u)
  let s := q * m
  let t := q * n
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hm : 0 ≤ m := by dsimp [m, u]; linarith
  have hn : 0 ≤ n := by dsimp [n, u]; linarith
  have hd : 0 < r - u := by dsimp [u]; linarith
  have hq₀ : 0 ≤ q := div_nonneg (by dsimp [u]; linarith) hd.le
  have hq₁ : q ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hs : 0 ≤ s := mul_nonneg hq₀ hm
  have ht : 0 ≤ t := mul_nonneg hq₀ hn
  have hsm : s ≤ m := by simpa [s] using mul_le_mul_of_nonneg_right hq₁ hm
  have htn : t ≤ n := by simpa [t] using mul_le_mul_of_nonneg_right hq₁ hn
  have hsplit : 2 * s + t = 2 - u := by
    calc
      2 * s + t = q * (2 * m + n) := by dsimp [s, t]; ring
      _ = q * (r - u) := by congr 1; dsimp [m, n]; ring
      _ = 2 - u := div_mul_cancel₀ _ hd.ne'
  have inj := label_injective p hp
  refine ⟨liftPool p (firstClasses u s m), liftPool p (secondClasses s m t n),
    ?_, ?_, first_valid p inj u s m hu hs hsm, second_valid p inj s m t n hs hsm ht htn,
    ?_, ?_, ?_, ?_⟩
  · rw [lift_cost]
    simp [firstClasses, m]
    ring
  · rw [lift_cost]
    simp [secondClasses, m, n]
    ring
  · intro i
    rw [lift_cover p inj, lift_cover p inj]
    fin_cases i <;>
      norm_num [firstClasses, secondClasses, m, n] <;>
      dsimp [u] at hsplit ⊢ <;> linarith
  · change vertexCover (liftPool p (firstClasses u s m)) (prismLabel p 0) = 1
    rw [lift_cover p inj]
    norm_num [firstClasses, m] <;> ring
  · change vertexCover (liftPool p (secondClasses s m t n)) (prismLabel p 0) = 0
    rw [lift_cover p inj]
    norm_num [secondClasses]
  · change vertexCover (liftPool p (firstClasses u s m)) (prismLabel p 1) = u
    rw [lift_cover p inj]
    norm_num [firstClasses]

end FractionalPlanar.Recursion
