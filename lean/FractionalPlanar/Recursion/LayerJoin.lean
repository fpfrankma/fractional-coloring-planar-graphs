import FractionalPlanar.Recursion.ApexEdgeCoupling
import FractionalPlanar.Recursion.RecursiveIntersections

namespace FractionalPlanar.Recursion

open FractionalColoring

private theorem split_apex (cs : List (Color String)) :
    vertexCover cs "x" +
      (cs.map fun a => if a.2 "x" then (0 : ℝ) else a.1).sum = paletteCost cs := by
  induction cs with
  | nil => simp [vertexCover, paletteCost]
  | cons c cs ih =>
    cases h : c.2 "x" <;> simp [vertexCover, paletteCost, h] at ih ⊢ <;> linarith

private theorem filter_fixed (cs : List (Color String)) (b : Bool)
    (hn : ∀ c ∈ cs, 0 ≤ c.1)
    (hx : vertexCover cs "x" = if b then paletteCost cs else 0) :
    paletteCost (cs.filter fun c => c.2 "x" == b) = paletteCost cs ∧
      ∀ v, vertexCover (cs.filter fun c => c.2 "x" == b) v = vertexCover cs v := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hnon := hn c List.mem_cons_self
    have ht : ∀ a ∈ cs, 0 ≤ a.1 := fun a ha => hn a (List.mem_cons_of_mem _ ha)
    have hs := List.sum_nonneg (l := cs.map fun a => if a.2 "x" then a.1 else 0) (by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      split <;> simp [ht a ha])
    have hd := List.sum_nonneg (l := cs.map fun a => if a.2 "x" then 0 else a.1) (by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      split <;> simp [ht a ha])
    have he := split_apex cs
    have zeros : (vertexCover cs "x" = if b then paletteCost cs else 0) ∧
        (c.2 "x" ≠ b → c.1 = 0) := by
      cases b <;> cases hc : c.2 "x" <;>
        simp [vertexCover, paletteCost, hc] at hx ⊢ <;>
        simp only [vertexCover, paletteCost] at he <;> first | exact hx | (constructor <;> intros <;> linarith)
    obtain ⟨hcst, hcov⟩ := ih ht zeros.1
    by_cases hb : c.2 "x" = b
    · constructor
      · simpa [List.filter_cons, hb, paletteCost] using congrArg (c.1 + ·) hcst
      · intro v
        simpa [List.filter_cons, hb, vertexCover] using
          congrArg ((if c.2 v then c.1 else 0) + ·) (hcov v)
    · have hz := zeros.2 hb
      exact ⟨by simpa [List.filter_cons, hb, paletteCost, hz] using hcst,
        fun v => by simpa [List.filter_cons, hb, vertexCover, hz] using hcov v⟩

private theorem adj_append (E F : List (String × String)) (u v : String) :
    paletteAdj (E ++ F) u v = (paletteAdj E u v || paletteAdj F u v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [paletteAdj, decide_eq_true_eq, Bool.or_eq_true_iff, List.mem_append]
  tauto

private theorem supported {E : List (String × String)} {u v : String}
    (h : paletteAdj E u v = true) : Incident E u ∧ Incident E v := by
  rcases (of_decide_eq_true h).2 with h | h
  · exact ⟨⟨u,v,h,Or.inl rfl⟩, ⟨u,v,h,Or.inr rfl⟩⟩
  · exact ⟨⟨v,u,h,Or.inr rfl⟩, ⟨v,u,h,Or.inl rfl⟩⟩

-- “Glue the resulting pentagon colorings to the central triangle by separate
-- permutations within the pools along each shared edge.” The output keeps the
-- apex bit fixed and hence can itself be used for the next gluing.
theorem LayerPool.joinEdge {E F : List (String × String)} {m : ℝ} {b : Bool}
    (left : LayerPool E m b) (right : LayerPool F m b) (a d : String)
    (shared : ∀ v, Incident E v → Incident F v → v ∈ ["x",a,d])
    (adL : paletteAdj E a d = true) (adR : paletteAdj F a d = true)
    (coverA : vertexCover left.colors a = vertexCover right.colors a)
    (coverD : vertexCover left.colors d = vertexCover right.colors d) :
    ∃ out : LayerPool (E ++ F) m b,
      (∀ v, v = "x" ∨ Incident E v → vertexCover out.colors v = vertexCover left.colors v) ∧
      ∀ v, v = "x" ∨ Incident F v → vertexCover out.colors v = vertexCover right.colors v := by
  obtain ⟨cs, hc, hv, hl, hr⟩ := couple_layer_apex_edge left right.colors
    (fun v => v = "x" ∨ Incident E v) (fun v => v = "x" ∨ Incident F v) (paletteAdj F) a d
    (by
      rintro v (rfl | he) hf
      · simp
      · rcases hf with rfl | hf
        · simp
        · exact shared v he hf)
    right.cost coverA coverD adL adR right.valid right.apex_mem
    (fun _ _ he => ⟨Or.inr (supported he).1, Or.inr (supported he).2⟩)
    (fun _ _ he => ⟨Or.inr (supported he).1, Or.inr (supported he).2⟩)
  obtain ⟨hcost, hcover⟩ := filter_fixed cs b (fun c h => (hv c h).1) (by
    rw [hl "x" (Or.inl rfl), left.apex_cover, hc])
  refine ⟨⟨cs.filter (fun c => c.2 "x" == b), hcost.trans hc, ?_, ?_⟩, ?_, ?_⟩
  · intro c h
    obtain ⟨hn, hi⟩ := hv c (List.mem_filter.mp h).1
    exact ⟨hn, fun u v he => hi u v ((adj_append E F u v).symm.trans he)⟩
  · intro c h
    exact beq_iff_eq.mp (List.mem_filter.mp h).2
  · exact fun v h => (hcover v).trans (hl v h)
  · exact fun v h => (hcover v).trans (hr v h)

-- “Glue ... by separate permutations within the pools.”
-- Matching boundary patterns preserve covers and the fixed apex bit.
theorem LayerPool.joinPatterns {E F : List (String × String)} {m : ℝ} {b : Bool}
    (left : LayerPool E m b) (right : LayerPool F m b) (boundary : List String)
    (shared : ∀ v, Incident E v → Incident F v → v = "x" ∨ v ∈ boundary)
    (mass : ∀ p, patternMass left.colors ("x" :: boundary) p =
      patternMass right.colors ("x" :: boundary) p) :
    ∃ out : LayerPool (E ++ F) m b,
      (∀ v, v = "x" ∨ Incident E v → vertexCover out.colors v = vertexCover left.colors v) ∧
      ∀ v, v = "x" ∨ Incident F v → vertexCover out.colors v = vertexCover right.colors v := by
  obtain ⟨cs, hc, hv, hl, hr⟩ := couple_palette_pool left.colors right.colors
    (fun v => v = "x" ∨ Incident E v) (fun v => v = "x" ∨ Incident F v)
    (paletteAdj E) (paletteAdj F) ("x" :: boundary)
    (by
      rintro v (rfl | he) hf
      · simp
      · rcases hf with rfl | hf
        · simp
        · exact List.mem_cons.mpr (shared v he hf))
    mass left.valid right.valid
    (fun _ _ he => ⟨Or.inr (supported he).1, Or.inr (supported he).2⟩)
    (fun _ _ he => ⟨Or.inr (supported he).1, Or.inr (supported he).2⟩)
  rw [left.cost] at hc
  obtain ⟨hcost, hcover⟩ := filter_fixed cs b (fun c h => (hv c h).1) (by
    rw [hl "x" (Or.inl rfl), left.apex_cover, hc])
  refine ⟨⟨cs.filter (fun c => c.2 "x" == b), hcost.trans hc, ?_, ?_⟩, ?_, ?_⟩
  · intro c h
    obtain ⟨hn, hi⟩ := hv c (List.mem_filter.mp h).1
    exact ⟨hn, fun u v he => hi u v ((adj_append E F u v).symm.trans he)⟩
  · intro c h
    exact beq_iff_eq.mp (List.mem_filter.mp h).2
  · exact fun v h => (hcover v).trans (hl v h)
  · exact fun v h => (hcover v).trans (hr v h)

end FractionalPlanar.Recursion
