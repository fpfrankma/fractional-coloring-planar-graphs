import FractionalPlanar.PaletteCoupling
import Mathlib.Tactic.Linarith

/-! Gluing entire pools by the membership patterns of a finite boundary. -/

namespace FractionalPlanar.FractionalColoring

variable {V : Type*}

/-- The subpalette whose Boolean memberships, in boundary order, equal the pattern. -/
def patternPalette (colors : List (Color V)) (boundary : List V) (pattern : List Bool) :=
  colors.filter fun c => boundary.map c.2 == pattern

/-- The mass of a single boundary pattern in a pool. -/
def patternMass (colors : List (Color V)) (boundary : List V) (pattern : List Bool) :=
  paletteCost (patternPalette colors boundary pattern)

/-- The mass covering both of two vertices. -/
def jointCover (colors : List (Color V)) (u v : V) :=
  patternMass colors [u, v] [true, true]

private theorem split_sum {α : Type*} (xs : List α) (p : α → Bool) (f : α → ℝ) :
    ((xs.filter p).map f).sum + ((xs.filter fun x => !p x).map f).sum =
      (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx] at * <;> linarith

private theorem cons_pattern (colors : List (Color V)) (v : V) (vs : List V)
    (b : Bool) (bs : List Bool) :
    patternPalette (colors.filter fun c => c.2 v == b) vs bs =
      patternPalette colors (v :: vs) (b :: bs) := by
  rw [patternPalette, List.filter_filter]
  apply congrArg (fun f : Color V → Bool => colors.filter f)
  funext c
  change ((vs.map c.2 == bs) && (c.2 v == b)) =
    ((c.2 v :: vs.map c.2) == (b :: bs))
  exact Bool.and_comm _ _

private theorem cover_le_cost (colors : List (Color V)) (v : V)
    (hn : ∀ c ∈ colors, 0 ≤ c.1) :
    0 ≤ vertexCover colors v ∧ vertexCover colors v ≤ paletteCost colors := by
  induction colors with
  | nil => simp [vertexCover, paletteCost]
  | cons c cs ih =>
    obtain ⟨h₁, h₂⟩ := ih fun a ha => hn a (List.mem_cons_of_mem _ ha)
    have hc := hn c List.mem_cons_self
    cases h : c.2 v <;>
      simp [vertexCover, paletteCost, h] at h₁ h₂ ⊢ <;> constructor <;> linarith

-- “Glue the resulting pentagon colorings to the central triangle by separate
-- permutations within the pools along each shared edge.” Whole-pool form,
-- with a finite list containing every shared vertex and matching pattern masses.
theorem couple_palette_pool (left right : List (Color V))
    (L R : V → Prop) (adjL adjR : V → V → Bool) (boundary : List V)
    (shared : ∀ v, L v → R v → v ∈ boundary)
    (mass : ∀ pattern, patternMass left boundary pattern = patternMass right boundary pattern)
    (hL : ∀ c ∈ left, 0 ≤ c.1 ∧ WeightedIndependence.Independent adjL c.2)
    (hR : ∀ c ∈ right, 0 ≤ c.1 ∧ WeightedIndependence.Independent adjR c.2)
    (edgeL : ∀ u v, adjL u v = true → L u ∧ L v)
    (edgeR : ∀ u v, adjR u v = true → R u ∧ R v) :
    ∃ colors : List (Color V), paletteCost colors = paletteCost left ∧
      (∀ c ∈ colors, 0 ≤ c.1 ∧
        WeightedIndependence.Independent (fun u v => adjL u v || adjR u v) c.2) ∧
      (∀ v, L v → vertexCover colors v = vertexCover left v) ∧
      ∀ v, R v → vertexCover colors v = vertexCover right v := by
  classical
  -- Carry the boundary agreements already enforced by filtering.
  suffices aux : ∀ (vs : List V) (xs ys : List (Color V)),
      (∀ c ∈ xs, 0 ≤ c.1 ∧ WeightedIndependence.Independent adjL c.2) →
      (∀ c ∈ ys, 0 ≤ c.1 ∧ WeightedIndependence.Independent adjR c.2) →
      (∀ p, patternMass xs vs p = patternMass ys vs p) →
      (∀ a ∈ xs, ∀ b ∈ ys, ∀ v, L v → R v → v ∉ vs → a.2 v = b.2 v) →
      ∃ colors : List (Color V), paletteCost colors = paletteCost xs ∧
        (∀ c ∈ colors, 0 ≤ c.1 ∧
          WeightedIndependence.Independent (fun u v => adjL u v || adjR u v) c.2) ∧
        (∀ v, L v → vertexCover colors v = vertexCover xs v) ∧
        ∀ v, R v → vertexCover colors v = vertexCover ys v by
    exact aux boundary left right hL hR mass
      (fun _ _ _ _ v hl hr hn => (hn (shared v hl hr)).elim)
  intro vs
  induction vs with
  | nil =>
    intro xs ys hx hy hm ha
    have eq : paletteCost xs = paletteCost ys := by
      simpa [patternMass, patternPalette] using hm []
    by_cases hp : 0 < paletteCost xs
    · exact couple_palette_pattern xs ys L R adjL adjR _ hp rfl eq.symm
        hx hy edgeL edgeR (fun a ha₁ b hb v hl hr => ha a ha₁ b hb v hl hr (by simp))
    · have hzero : paletteCost xs = 0 := by
        have hn := List.sum_nonneg (l := xs.map Prod.fst) (by
          intro w hw
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
          exact (hx a ha).1)
        exact le_antisymm (le_of_not_gt hp) hn
      have zero_cover (zs : List (Color V)) (hz : paletteCost zs = 0)
          (hn : ∀ c ∈ zs, 0 ≤ c.1) (v : V) : vertexCover zs v = 0 := by
        obtain ⟨h₁, h₂⟩ := cover_le_cost zs v hn
        exact le_antisymm (hz ▸ h₂) h₁
      refine ⟨[], hzero.symm, by simp, ?_, ?_⟩
      · intro v _
        exact (zero_cover xs hzero (fun c hc => (hx c hc).1) v).symm
      · intro v _
        exact (zero_cover ys (eq.symm.trans hzero) (fun c hc => (hy c hc).1) v).symm
  | cons w ws ih =>
    intro xs ys hx hy hm ha
    have split (b : Bool) := ih
      (xs.filter fun c => c.2 w == b) (ys.filter fun c => c.2 w == b)
      (fun c hc => hx c (List.mem_filter.mp hc).1)
      (fun c hc => hy c (List.mem_filter.mp hc).1)
      (fun p => by simpa only [patternMass, cons_pattern] using hm (b :: p))
      (by
        intro a h₁ b' h₂ v hl hr hv
        by_cases he : v = w
        · subst v
          exact (beq_iff_eq.mp (List.mem_filter.mp h₁).2).trans
            (beq_iff_eq.mp (List.mem_filter.mp h₂).2).symm
        · exact ha a (List.mem_filter.mp h₁).1 b' (List.mem_filter.mp h₂).1
            v hl hr (by simp [he, hv]))
    obtain ⟨cs, hc, hi, hl, hr⟩ := split true
    obtain ⟨ds, hd, hj, hk, hm'⟩ := split false
    have combine (zs : List (Color V)) (f : Color V → ℝ) :
        ((zs.filter fun c => c.2 w == true).map f).sum +
          ((zs.filter fun c => c.2 w == false).map f).sum = (zs.map f).sum := by
      simpa using split_sum zs (fun c => c.2 w) f
    refine ⟨cs ++ ds, ?_, ?_, ?_, ?_⟩
    · simpa only [paletteCost, List.map_append, List.sum_append] using
        calc
          paletteCost cs + paletteCost ds = _ := congrArg₂ (· + ·) hc hd
          _ = paletteCost xs := combine xs Prod.fst
    · exact fun c hc => (List.mem_append.mp hc).elim (hi c) (hj c)
    · intro v hv
      simpa only [vertexCover, List.map_append, List.sum_append] using
        calc
          vertexCover cs v + vertexCover ds v = _ := congrArg₂ (· + ·) (hl v hv) (hk v hv)
          _ = vertexCover xs v := combine xs _
    · intro v hv
      simpa only [vertexCover, List.map_append, List.sum_append] using
        calc
          vertexCover cs v + vertexCover ds v = _ := congrArg₂ (· + ·) (hr v hv) (hm' v hv)
          _ = vertexCover ys v := combine ys _

end FractionalPlanar.FractionalColoring
