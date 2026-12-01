import FractionalPlanar.PalettePool

/-! Boundary mass equalities for the shared edges and apex-terminal pairs. -/

namespace FractionalPlanar.FractionalColoring

variable {V : Type*}

private theorem singleton_mass_formula (cs : List (Color V)) (v : V) (b : Bool) :
    patternMass cs [v] [b] =
      if b then vertexCover cs v else paletteCost cs - vertexCover cs v := by
  induction cs with
  | nil => cases b <;> simp [patternMass, patternPalette, vertexCover, paletteCost]
  | cons c cs ih =>
    cases b <;> cases hc : c.2 v <;>
      simp [patternMass, patternPalette, vertexCover, paletteCost, hc] at ih ⊢ <;>
      linarith

-- “The pentagons share only the already fixed vertex a with each other.”
-- For a singleton boundary, pool size and cover determine its two masses.
theorem singleton_pattern_masses (left right : List (Color V)) (v : V)
    (cost : paletteCost left = paletteCost right)
    (cover : vertexCover left v = vertexCover right v) :
    ∀ p, patternMass left [v] p = patternMass right [v] p := by
  rintro (_ | ⟨b, _ | ⟨d, ds⟩⟩)
  all_goals first
    | rw [singleton_mass_formula, singleton_mass_formula, cost, cover]
    | simp [patternMass, patternPalette, paletteCost]

private theorem pair_mass_formula (cs : List (Color V)) (u v : V) (b d : Bool) :
    patternMass cs [u, v] [b, d] =
      if b then
        if d then jointCover cs u v else vertexCover cs u - jointCover cs u v
      else
        if d then vertexCover cs v - jointCover cs u v
        else paletteCost cs - vertexCover cs u - vertexCover cs v + jointCover cs u v := by
  induction cs with
  | nil => cases b <;> cases d <;> simp [patternMass, patternPalette, jointCover,
      vertexCover, paletteCost]
  | cons c cs ih =>
    cases b <;> cases d <;> cases hu : c.2 u <;> cases hv : c.2 v <;>
      simp [patternMass, patternPalette, jointCover, vertexCover, paletteCost,
        List.filter_cons, hu, hv] at ih ⊢ <;> linarith

-- “Identify the palettes at x,z by a permutation in each pool.”
-- On two shared vertices the pool size, both covers, and the joint cover
-- determine every pattern, including the one in which neither is present.
theorem pair_pattern_masses (left right : List (Color V)) (u v : V)
    (cost : paletteCost left = paletteCost right)
    (coverU : vertexCover left u = vertexCover right u)
    (coverV : vertexCover left v = vertexCover right v)
    (joint : jointCover left u v = jointCover right u v) :
    ∀ p, patternMass left [u, v] p = patternMass right [u, v] p := by
  rintro (_ | ⟨b, _ | ⟨d, _ | ⟨e, es⟩⟩⟩)
  all_goals first
    | rw [pair_mass_formula, pair_mass_formula, cost, coverU, coverV, joint]
    | simp [patternMass, patternPalette, paletteCost]

private theorem joint_zero (cs : List (Color V)) (u v : V)
    (h : ∀ c ∈ cs, c.2 u = true → c.2 v = false) : jointCover cs u v = 0 := by
  have hempty : patternPalette cs [u, v] [true, true] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
    have hb : c.2 u = true ∧ c.2 v = true := by simpa using hp
    simp [h c hm hb.1] at hb
  simp [jointCover, patternMass, hempty, paletteCost]

-- “In each pool its two endpoint palettes are disjoint and have the required
-- sizes, so the permutations exist.” Disjointness forces zero joint mass.
theorem edge_pattern_masses (left right : List (Color V)) (u v : V)
    (cost : paletteCost left = paletteCost right)
    (coverU : vertexCover left u = vertexCover right u)
    (coverV : vertexCover left v = vertexCover right v)
    (disjL : ∀ c ∈ left, c.2 u = true → c.2 v = false)
    (disjR : ∀ c ∈ right, c.2 u = true → c.2 v = false) :
    ∀ p, patternMass left [u, v] p = patternMass right [u, v] p :=
  pair_pattern_masses left right u v cost coverU coverV
    ((joint_zero left u v disjL).trans (joint_zero right u v disjR).symm)

private theorem mass_nonneg (cs : List (Color V)) (boundary : List V) (p : List Bool)
    (h : ∀ c ∈ cs, 0 ≤ c.1) : 0 ≤ patternMass cs boundary p :=
  List.sum_nonneg (by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    exact h c (List.mem_filter.mp hc).1)

-- “Use two rational pools ... with x occupying the first pool.” If the apex
-- has full or zero cover, terminal cover and pool size determine all pattern
-- masses on the shared apex-terminal pair. Zero-weight classes are permitted.
theorem apex_pattern_masses (left right : List (Color V)) (x z : V) (present : Bool)
    (cost : paletteCost left = paletteCost right)
    (terminal : vertexCover left z = vertexCover right z)
    (nonnegL : ∀ c ∈ left, 0 ≤ c.1) (nonnegR : ∀ c ∈ right, 0 ≤ c.1)
    (apexL : vertexCover left x = if present then paletteCost left else 0)
    (apexR : vertexCover right x = if present then paletteCost right else 0) :
    ∀ p, patternMass left [x, z] p = patternMass right [x, z] p := by
  have joint (cs : List (Color V)) (hn : ∀ c ∈ cs, 0 ≤ c.1)
      (ha : vertexCover cs x = if present then paletteCost cs else 0) :
      jointCover cs x z = if present then vertexCover cs z else 0 := by
    have h₁ := mass_nonneg cs [x,z] [true,true] hn
    have h₂ := mass_nonneg cs [x,z] [true,false] hn
    have h₃ := mass_nonneg cs [x,z] [false,true] hn
    have h₄ := mass_nonneg cs [x,z] [false,false] hn
    simp only [pair_mass_formula, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ h₃ h₄
    cases present <;> simp_all <;> linarith
  exact pair_pattern_masses left right x z cost
    (by rw [apexL, apexR, cost]) terminal
    (by rw [joint left nonnegL apexL, joint right nonnegR apexR, terminal])

end FractionalPlanar.FractionalColoring
