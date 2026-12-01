import FractionalPlanar.Recursion.SecondRimJoin

/-! Attach the labelled ear triangles one at a time to the two rims. -/

namespace FractionalPlanar.Recursion

open FractionalColoring

/-- Start with the two rims and attach the ears in reverse list order. -/
def rimEarEdges (p : String) : List (Bool × Fin 4) → List (String × String)
  | [] => twoRimEdges p
  | (side, i) :: rest => rimEarEdges p rest ++ earEdges p side i

/-- The ears in reverse order of attachment, left rim first. -/
def layerEarOrder : List (Bool × Fin 4) :=
  [(true, 3), (true, 2), (true, 1), (true, 0),
    (false, 3), (false, 2), (false, 1), (false, 0)]

-- “Add a fresh triangular ear on each path edge.”
-- The prescribed order includes each of the eight ears exactly once.
theorem layer_ear_order_complete :
    layerEarOrder.Nodup ∧ ∀ (side : Bool) (i : Fin 4), (side, i) ∈ layerEarOrder := by
  decide

-- “Add a fresh triangular ear on each path edge.” The assembled support is
-- the union of the two-rim support and the attached ear supports.
theorem incident_rimEars (p v : String) (xs : List (Bool × Fin 4)) :
    Incident (rimEarEdges p xs) v ↔
      Incident (twoRimEdges p) v ∨ ∃ k ∈ xs, Incident (earEdges p k.1 k.2) v := by
  induction xs with
  | nil => simp [rimEarEdges]
  | cons k xs ih =>
    rcases k with ⟨side, i⟩
    simp only [rimEarEdges, incident_append, ih, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · obtain ⟨k, hk, hv⟩ := h
        exact Or.inr ⟨k, Or.inr hk, hv⟩
      · exact Or.inr ⟨(side, i), Or.inl rfl, h⟩
    · rintro (h | ⟨k, hk | hk, hv⟩)
      · exact Or.inl (Or.inl h)
      · subst k
        exact Or.inr hv
      · exact Or.inl (Or.inr ⟨k, hk, hv⟩)

private theorem tip_ne_rim :
    ∀ (s t : Bool) (i : Fin 4) (j : Fin 5), earSuffix s i ≠ rimSuffix t j := by decide

private theorem tip_injective :
    ∀ (s t : Bool) (i j : Fin 4), earSuffix s i = earSuffix t j → (s, i) = (t, j) := by
  decide

private theorem tip_ne_x (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (side : Bool) (i : Fin 4) : p ++ earSuffix side i ≠ "x" :=
  prefixed_ne_apex hp (by fin_cases i <;> cases side <;> decide)

-- “All other vertices of each patch are fresh.”
-- Each next ear meets the accumulated support only on the rim edge and possibly x.
theorem successive_ear_intersection (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (side : Bool) (i : Fin 4) (xs : List (Bool × Fin 4)) (fresh : (side, i) ∉ xs) :
    ¬ Incident (rimEarEdges p xs) (p ++ earSuffix side i) ∧
    ∀ v, Incident (rimEarEdges p xs) v → Incident (earEdges p side i) v →
      v ∈ ["x", p ++ rimSuffix side i.castSucc, p ++ rimSuffix side i.succ] := by
  have notRim (t : Bool) (j : Fin 5) : p ++ earSuffix side i ≠ p ++ rimSuffix t j :=
    prefixed_ne (tip_ne_rim side t i j)
  have ht : ¬ Incident (rimEarEdges p xs) (p ++ earSuffix side i) := by
    rw [incident_rimEars]
    rintro (h | ⟨⟨t,j⟩, hj, h⟩)
    · simp only [twoRimEdges, incident_append, incident_triangle, incident_palette_rim] at h
      have ha : p ++ earSuffix side i ≠ p ++ "a" := notRim false 4
      have hb : p ++ earSuffix side i ≠ p ++ "b" := notRim false 0
      have hc : p ++ earSuffix side i ≠ p ++ "c" := notRim true 0
      have nl := notRim false
      have nr := notRim true
      rcases h with ((h | h | h) | h | h | h | h | h) | h | h | h | h | h
      all_goals first | exact ha h | exact hb h | exact hc h | exact nl _ h | exact nr _ h
    · rw [incident_palette_ear] at h
      rcases h with h | h | h | ⟨_, h⟩
      · exact notRim t j.castSucc h
      · exact notRim t j.succ h
      · exact fresh ((tip_injective side t i j (cancel_prefix h)) ▸ hj)
      · exact tip_ne_x p hp side i h
  refine ⟨ht, ?_⟩
  intro v hv he
  rw [incident_palette_ear] at he
  rcases he with rfl | rfl | rfl | ⟨_, rfl⟩
  · simp
  · simp
  · exact (ht hv).elim
  · simp

private theorem path_adj (p : String) (side : Bool) (i : Fin 4) :
    paletteAdj (rimEdges p side) (p ++ rimSuffix side i.castSucc)
      (p ++ rimSuffix side i.succ) = true := by
  apply paletteAdj_of_ordered_mem (prefixed_ne (by fin_cases i <;> cases side <;> decide))
  change orderedEdge _ _ ∈ [_, _, _, _, _]
  fin_cases i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem adj_of_mem_imp {E F : List (String × String)}
    (sub : ∀ e ∈ E, e ∈ F) {a d : String} (h : paletteAdj E a d = true) :
    paletteAdj F a d = true := by
  obtain ⟨hne, he⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨hne, he.imp (sub _) (sub _)⟩

private theorem rims_in_ears (p : String) (side : Bool) (xs : List (Bool × Fin 4)) :
    ∀ e ∈ rimEdges p side, e ∈ rimEarEdges p xs := by
  induction xs with
  | nil =>
    intro e he
    cases side
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he
  | cons k rest ih =>
    rcases k with ⟨s,i⟩
    exact fun e he => List.mem_append_left _ (ih e he)

-- “For a direct ear tip use overlap zero, and for an indirect tip use L_k.”
-- The successive edge joins preserve both rim covers and each attached tip cover.
theorem successive_ear_palettes (p : String) (hp : p = "" ∨ 2 ≤ p.toList.length)
    (r u H : ℝ) (hr₃ : 3 ≤ r) (hr₄ : r ≤ 33 / 10)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 2*r-6) (hH₀ : 0 ≤ H) (hH₁ : H ≤ 2*r-6)
    (hrec : 3*H = 8*r-27+4*u) (xs : List (Bool × Fin 4)) (hn : xs.Nodup) :
    ∃ (first : LayerPool (rimEarEdges p xs) 1 true)
      (second : LayerPool (rimEarEdges p xs) (r-1) false),
      (∀ side i, vertexCover first.colors (p ++ rimSuffix side i) = rimOverlap r u H i ∧
        vertexCover second.colors (p ++ rimSuffix side i) = 1 - rimOverlap r u H i) ∧
      ∀ k ∈ xs, vertexCover first.colors (p ++ earSuffix k.1 k.2) = earOverlap r u k.2 ∧
        vertexCover second.colors (p ++ earSuffix k.1 k.2) = 1 - earOverlap r u k.2 := by
  induction xs with
  | nil =>
    obtain ⟨f,s,c⟩ := two_rim_palettes p hp r u H hr₃ hr₄ hu₀ hu₁ hH₀ hH₁ hrec
    exact ⟨f,s,c,by simp⟩
  | cons k xs ih =>
    rcases k with ⟨side,i⟩
    obtain ⟨fresh, hrest⟩ := List.nodup_cons.mp hn
    obtain ⟨f,s,rc,tc⟩ := ih hrest
    obtain ⟨ear⟩ := labelled_ear_palettes p hp side i r u H hr₃ hr₄ hu₀ hu₁ hH₀ hH₁ hrec
    let a := p ++ rimSuffix side i.castSucc
    let d := p ++ rimSuffix side i.succ
    let y := p ++ earSuffix side i
    have adjL := adj_of_mem_imp (rims_in_ears p side xs) (path_adj p side i)
    have adjR : paletteAdj (earEdges p side i) a d = true := by
      apply paletteAdj_of_ordered_mem (prefixed_ne (by fin_cases i <;> cases side <;> decide))
      exact List.mem_append_left _ List.mem_cons_self
    have ca := ear.cover a (rimOverlap r u H i.castSucc) (by simp [a])
    have cd := ear.cover d (rimOverlap r u H i.succ) (by simp [d])
    have cy := ear.cover y (earOverlap r u i) (by simp [y])
    have shared := (successive_ear_intersection p hp side i xs fresh).2
    obtain ⟨f', fl, fr⟩ := f.joinEdge ear.first a d shared adjL adjR
      ((rc side i.castSucc).1.trans ca.1.symm) ((rc side i.succ).1.trans cd.1.symm)
    obtain ⟨s', sl, sr⟩ := s.joinEdge ear.second a d shared adjL adjR
      ((rc side i.castSucc).2.trans ca.2.symm) ((rc side i.succ).2.trans cd.2.symm)
    refine ⟨f',s',?_,?_⟩
    · intro t j
      obtain ⟨v,w,he,hv⟩ := rim_incident p t j
      have hi : Incident (rimEarEdges p xs) (p ++ rimSuffix t j) :=
        ⟨v,w,rims_in_ears p t xs _ he,hv⟩
      exact ⟨(fl _ (Or.inr hi)).trans (rc t j).1, (sl _ (Or.inr hi)).trans (rc t j).2⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · have hi := (incident_palette_ear p y side i).mpr (Or.inr (Or.inr (Or.inl rfl)))
        exact ⟨(fr _ (Or.inr hi)).trans cy.1, (sr _ (Or.inr hi)).trans cy.2⟩
      · have he := (incident_palette_ear p (p ++ earSuffix k.1 k.2) k.1 k.2).mpr
          (Or.inr (Or.inr (Or.inl rfl)))
        have hi := (incident_rimEars p _ xs).mpr (Or.inr ⟨k,hk,he⟩)
        exact ⟨(fl _ (Or.inr hi)).trans (tc k hk).1, (sl _ (Or.inr hi)).trans (tc k hk).2⟩

end FractionalPlanar.Recursion
