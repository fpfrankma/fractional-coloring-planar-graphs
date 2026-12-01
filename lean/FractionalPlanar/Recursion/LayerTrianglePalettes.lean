import FractionalPlanar.Recursion.Recursion
import FractionalPlanar.Recursion.BoundaryMass

/-! Labelled two-pool palettes for the triangles in one recursion layer. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

/-- Symmetric loopless adjacency of a labelled edge list. -/
def paletteAdj (es : List (String × String)) (u v : String) : Bool :=
  decide (u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es))

/-- A pool on the indicated edge list, with fixed membership of the apex. -/
structure LayerPool (es : List (String × String)) (m : ℝ) (apex : Bool) where
  colors : List (Color String)
  cost : paletteCost colors = m
  valid : ∀ c ∈ colors, 0 ≤ c.1 ∧ WeightedIndependence.Independent (paletteAdj es) c.2
  apex_mem : ∀ c ∈ colors, c.2 "x" = apex

private def atom (es : List (String × String)) (b : Bool) (a : String) (v : String) : Bool :=
  if v = "x" then b
  else decide (v = a) && !(b && (paletteAdj es "x" a || paletteAdj es a "x"))

private def spare (b : Bool) (v : String) : Bool := decide (v = "x") && b

private theorem atom_valid (es : List (String × String)) (b : Bool) (a : String) :
    WeightedIndependence.Independent (paletteAdj es) (atom es b a) := by
  intro v w he hv
  apply Bool.eq_false_iff.mpr
  intro hw
  have hne := (of_decide_eq_true he).1
  by_cases hx : v = "x" <;> by_cases hy : w = "x"
  · exact hne (hx.trans hy.symm)
  · subst v
    simp [atom, hy] at hv hw
    rcases hw with ⟨rfl, hw⟩
    simp [hv, he] at hw
  · subst w
    simp [atom, hx] at hv hw
    rcases hv with ⟨rfl, hv⟩
    simp [hw, he] at hv
  · have ev : v = a := by exact of_decide_eq_true (Bool.and_eq_true_iff.mp (by simpa only [atom, if_neg hx] using hv)).1
    have ew : w = a := by exact of_decide_eq_true (Bool.and_eq_true_iff.mp (by simpa only [atom, if_neg hy] using hw)).1
    exact hne (ev.trans ew.symm)

private theorem spare_valid (es : List (String × String)) (b : Bool) :
    WeightedIndependence.Independent (paletteAdj es) (spare b) := by
  intro v w he hv
  apply Bool.eq_false_iff.mpr
  intro hw
  simp [spare] at hv hw
  exact (of_decide_eq_true he).1 (hv.1.trans hw.1.symm)

private noncomputable def three (es : List (String × String)) (b : Bool)
    (a d e : String) (m A D E : ℝ) : List (Color String) :=
  [(A, atom es b a), (D, atom es b d), (E, atom es b e),
    (m - A - D - E, spare b)]

private noncomputable def threePool (es : List (String × String)) (b : Bool)
    (a d e : String) (m A D E : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hs : A + D + E ≤ m) : LayerPool es m b where
  colors := three es b a d e m A D E
  cost := by simp [three, paletteCost] <;> ring
  valid := by
    intro c hc
    simp only [three, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨hA, atom_valid es b _⟩
    · exact ⟨hD, atom_valid es b _⟩
    · exact ⟨hE, atom_valid es b _⟩
    · exact ⟨by linarith, spare_valid es b⟩
  apex_mem := by
    intro c hc
    simp only [three, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [atom, spare]

private theorem atom_cover (es : List (String × String)) (b : Bool) (a v : String) (w : ℝ)
    (hx : v ≠ "x")
    (hz : (b && (paletteAdj es "x" a || paletteAdj es a "x")) = true → w = 0) :
    (if atom es b a v then w else 0) = if v = a then w else 0 := by
  by_cases hv : v = a
  · subst a
    cases he : b && (paletteAdj es "x" v || paletteAdj es v "x")
    · simp [atom, hx, he]
    · simp [atom, hx, he, hz he]
  · simp [atom, hx, hv]

/-- Two pools of masses one and r-1, with the requested first-pool overlaps
and complementary covers on the listed vertices. -/
structure TrianglePalettes (es : List (String × String)) (r : ℝ)
    (demands : List (String × ℝ)) where
  first : LayerPool es 1 true
  second : LayerPool es (r - 1) false
  cover : ∀ v h, (v,h) ∈ demands →
    vertexCover first.colors v = h ∧ vertexCover second.colors v = 1 - h

noncomputable def trianglePools (es : List (String × String)) (r : ℝ)
    (a d e : String) (A D E : ℝ)
    (ha : a ≠ "x") (hd : d ≠ "x") (he : e ≠ "x")
    (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hE : 0 ≤ E) (hs : A + D + E ≤ 1)
    (ht : 4 - r ≤ A + D + E)
    (za : (paletteAdj es "x" a || paletteAdj es a "x") = true → A = 0)
    (zd : (paletteAdj es "x" d || paletteAdj es d "x") = true → D = 0)
    (ze : (paletteAdj es "x" e || paletteAdj es e "x") = true → E = 0) :
    TrianglePalettes es r [(a,A), (d,D), (e,E)] where
  first := threePool es true a d e 1 A D E hA hD hE hs
  second := threePool es false a d e (r-1) (1-A) (1-D) (1-E)
    (by linarith) (by linarith) (by linarith) (by linarith)
  cover := by
    intro v h hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      constructor <;>
      simp only [threePool, three, vertexCover, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] <;>
      rw [atom_cover, atom_cover, atom_cover] <;>
      simp_all [spare, Ne.symm]

/-- Either orientation of a recipe edge identifies its unordered endpoints. -/
theorem ordered_mem (a b u v : String) :
    (u,v) = orderedEdge a b ∨ (v,u) = orderedEdge a b ↔
      (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  unfold orderedEdge
  split <;> simp [Prod.mk.injEq, or_comm, and_comm]

/-- A spoke edge from the apex to a blocked corner can constrain only that corner. -/
theorem apex_triangle_edge (a d e v : String) (extra : List (String × String))
    (ha : a ≠ "x") (hd : d ≠ "x") (he : e ≠ "x")
    (h : (paletteAdj (triangle a d e ++ extra) "x" v ||
      paletteAdj (triangle a d e ++ extra) v "x") = true) :
    ("x",v) ∈ extra ∨ (v,"x") ∈ extra := by
  have reduce (ht : ("x",v) ∈ triangle a d e ∨ (v,"x") ∈ triangle a d e) : False := by
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at ht
    have he' : (("x",v) = orderedEdge a d ∨ (v,"x") = orderedEdge a d) ∨
        (("x",v) = orderedEdge d e ∨ (v,"x") = orderedEdge d e) ∨
        (("x",v) = orderedEdge e a ∨ (v,"x") = orderedEdge e a) := by tauto
    simp only [ordered_mem, Ne.symm ha, Ne.symm hd, Ne.symm he, false_and, or_self] at he'
  simp only [paletteAdj, Bool.or_eq_true, decide_eq_true_eq, List.mem_append] at h
  by_contra hn
  apply reduce
  tauto

/-- Distinct suffixes give distinct recipe labels at a common prefix. -/
theorem prefixed_ne {p a b : String} (h : a ≠ b) : p ++ a ≠ p ++ b := by
  intro eq
  apply h
  have hl := congrArg String.toList eq
  rw [String.toList_append, String.toList_append, List.append_cancel_left_eq] at hl
  exact String.toList_injective hl

/-- The non-apex recipe labels at a recursive prefix differ from the apex. -/
theorem prefixed_ne_apex {p a : String} (hp : p = "" ∨ 2 ≤ p.toList.length)
    (ha : a ≠ "x") : p ++ a ≠ "x" := by
  rcases hp with rfl | hp
  · simpa using ha
  intro eq
  have hl := congrArg (fun s : String => s.toList.length) eq
  rw [String.toList_append, List.length_append] at hl
  change p.toList.length + a.toList.length = 1 at hl
  omega

/-- The overlap at the apex is the entire first pool and none of the second. -/
theorem LayerPool.apex_cover {es : List (String × String)} {m : ℝ} {b : Bool}
    (pool : LayerPool es m b) :
    vertexCover pool.colors "x" = if b then m else 0 := by
  suffices h : vertexCover pool.colors "x" = if b then paletteCost pool.colors else 0 by
    simpa only [pool.cost] using h
  have aux (cs : List (Color String)) (h : ∀ c ∈ cs, c.2 "x" = b) :
      vertexCover cs "x" = if b then paletteCost cs else 0 := by
    induction cs with
    | nil => cases b <;> simp [vertexCover, paletteCost]
    | cons c cs ih =>
      have hc := h c List.mem_cons_self
      have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      cases b <;> simp_all [vertexCover, paletteCost]
  exact aux _ pool.apex_mem

-- “Identify the palettes at x,z by a permutation in each pool.”
-- The same interface also handles x and an indirect ear tip.
theorem couple_layer_apex_pair {es : List (String × String)} {m : ℝ} {b : Bool}
    (left : LayerPool es m b) (right : List (Color String))
    (L R : String → Prop) (adjR : String → String → Bool) (z : String)
    (shared : ∀ v, L v → R v → v ∈ ["x",z])
    (mass : paletteCost right = m)
    (cover : vertexCover left.colors z = vertexCover right z)
    (apex : vertexCover right "x" = if b then m else 0)
    (valid : ∀ c ∈ right, 0 ≤ c.1 ∧ WeightedIndependence.Independent adjR c.2)
    (edgeL : ∀ u v, paletteAdj es u v = true → L u ∧ L v)
    (edgeR : ∀ u v, adjR u v = true → R u ∧ R v) :
    ∃ colors : List (Color String), paletteCost colors = m ∧
      (∀ c ∈ colors, 0 ≤ c.1 ∧ WeightedIndependence.Independent
        (fun u v => paletteAdj es u v || adjR u v) c.2) ∧
      (∀ v, L v → vertexCover colors v = vertexCover left.colors v) ∧
      ∀ v, R v → vertexCover colors v = vertexCover right v := by
  have hm := apex_pattern_masses left.colors right "x" z b (left.cost.trans mass.symm)
    cover (fun c hc => (left.valid c hc).1) (fun c hc => (valid c hc).1)
    (by rw [left.apex_cover, left.cost]) (by rw [apex, mass])
  simpa only [left.cost] using couple_palette_pool left.colors right L R
    (paletteAdj es) adjR ["x",z] shared hm left.valid valid edgeL edgeR

-- “In each pool its two endpoint palettes are disjoint and have the required
-- sizes, so the permutations exist.”
theorem couple_layer_edge {es : List (String × String)} {m : ℝ} {b : Bool}
    (left : LayerPool es m b) (right : List (Color String))
    (L R : String → Prop) (adjR : String → String → Bool) (a d : String)
    (shared : ∀ v, L v → R v → v ∈ [a,d])
    (mass : paletteCost right = m)
    (coverA : vertexCover left.colors a = vertexCover right a)
    (coverD : vertexCover left.colors d = vertexCover right d)
    (adL : paletteAdj es a d = true) (adR : adjR a d = true)
    (valid : ∀ c ∈ right, 0 ≤ c.1 ∧ WeightedIndependence.Independent adjR c.2)
    (edgeL : ∀ u v, paletteAdj es u v = true → L u ∧ L v)
    (edgeR : ∀ u v, adjR u v = true → R u ∧ R v) :
    ∃ colors : List (Color String), paletteCost colors = m ∧
      (∀ c ∈ colors, 0 ≤ c.1 ∧ WeightedIndependence.Independent
        (fun u v => paletteAdj es u v || adjR u v) c.2) ∧
      (∀ v, L v → vertexCover colors v = vertexCover left.colors v) ∧
      ∀ v, R v → vertexCover colors v = vertexCover right v := by
  have hm := edge_pattern_masses left.colors right a d (left.cost.trans mass.symm)
    coverA coverD (fun c hc => (left.valid c hc).2 _ _ adL)
    (fun c hc => (valid c hc).2 _ _ adR)
  simpa only [left.cost] using couple_palette_pool left.colors right L R
    (paletteAdj es) adjR [a,d] shared hm left.valid valid edgeL edgeR

end FractionalPlanar.Recursion
