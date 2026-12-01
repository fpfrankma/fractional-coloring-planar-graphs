import FractionalPlanar.Recursion.RecipeGraph

/-! # Relabelling the recursive drawing -/

namespace FractionalPlanar.Recursion

/-- Transport an arc drawing along an equivalence of vertex labels. -/
def PlanarArcDrawing.relabel {V W E : Type*} {ends : E → V × V}
    (D : PlanarArcDrawing ends) (f : V ≃ W) :
    PlanarArcDrawing (fun e => (f (ends e).1, f (ends e).2)) where
  vertex := D.vertex ∘ f.symm
  edge := D.edge
  vertex_injective := D.vertex_injective.comp f.symm.injective
  edge_embedding := D.edge_embedding
  at_zero e := by simpa only [Function.comp_apply, f.symm_apply_apply] using D.at_zero e
  at_one e := by simpa only [Function.comp_apply, f.symm_apply_apply] using D.at_one e
  vertex_incidence e v := by
    simpa only [Function.comp_apply, ← f.symm_apply_eq, f.symm_apply_apply] using
      D.vertex_incidence e (f.symm v)
  edge_intersection e d h := by
    simpa only [Function.comp_apply, f.symm_apply_apply] using D.edge_intersection e d h

/-- Relabel an arc drawing of the recipe as a drawing of a graph isomorphic to it.
The two indicated vertices retain their positions in the relabelled drawing. -/
theorem DrawingRecipe.relabel_planarArcs {V : Type*} (R : DrawingRecipe)
    {G : SimpleGraph V} (f : R.graph ≃g G) (h : Nonempty (PlanarArcDrawing R.ends)) :
    ∃ ends : R.Edge → V × V, ∃ D : PlanarArcDrawing ends,
      (∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ e, ends e = (u, v) ∨ ends e = (v, u)) ∧
      ∃ original : PlanarArcDrawing R.ends,
        D.vertex (f R.x) = original.vertex R.x ∧ D.vertex (f R.a) = original.vertex R.a := by
  obtain ⟨original⟩ := h
  let g := f.toEquiv
  let ends := fun e => (g (R.ends e).1, g (R.ends e).2)
  refine ⟨ends, original.relabel g, ?_, original, ?_, ?_⟩
  · intro u v
    have he (e : R.Edge) (s t : V) :
        R.ends e = (g.symm s, g.symm t) ↔ ends e = (s, t) := by
      change _ ↔ (g (R.ends e).1, g (R.ends e).2) = (s, t)
      simp only [Prod.ext_iff, g.eq_symm_apply]
    rw [← f.symm.map_rel_iff]
    change (g.symm u ≠ g.symm v ∧
      ((∃ e : R.Edge, R.ends e = (g.symm u, g.symm v)) ∨
        (∃ e : R.Edge, R.ends e = (g.symm v, g.symm u)))) ↔ _
    simp only [g.symm.injective.ne_iff, he, exists_or]
  · exact congrArg original.vertex (g.symm_apply_apply R.x)
  · exact congrArg original.vertex (g.symm_apply_apply R.a)

-- “All copies have disjoint interiors and share the vertex x. […] The new
-- upper terminal is a.” Given the incidence and injectivity checks for the
-- string labels, the label map is an isomorphism preserving these terminals.
theorem bRecipe_iso_of_label_checks (j : ℕ)
    (hinj : Function.Injective (bRecipeLabel j ""))
    (hsupport : ∀ s, s ∈ vertexSupport j ↔ ∃ v, bRecipeLabel j "" v = s)
    (hedge : ∀ u v : (DrawingRecipe.bRecipe j).Vertex,
      ((∃ e, (DrawingRecipe.bRecipe j).ends e = (u, v)) ∨
        (∃ e, (DrawingRecipe.bRecipe j).ends e = (v, u))) ↔
      (bRecipeLabel j "" u, bRecipeLabel j "" v) ∈ recursion j "" ∨
        (bRecipeLabel j "" v, bRecipeLabel j "" u) ∈ recursion j "") :
    ∃ f : (DrawingRecipe.bRecipe j).graph ≃g recursiveGraph j,
      ∀ v, (f v).val = bRecipeLabel j "" v := by
  let label : (DrawingRecipe.bRecipe j).Vertex → vertexSupport j :=
    fun v => ⟨bRecipeLabel j "" v, (hsupport _).mpr ⟨v, rfl⟩⟩
  have hbi : Function.Bijective label :=
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun s => by
      obtain ⟨v, hv⟩ := (hsupport s.val).mp s.property
      exact ⟨v, Subtype.ext hv⟩⟩
  refine ⟨{ toEquiv := Equiv.ofBijective label hbi, map_rel_iff' := ?_ }, fun _ => rfl⟩
  intro u v
  change (label u ≠ label v ∧ _) ↔ (u ≠ v ∧ _)
  rw [hbi.injective.ne_iff]
  exact and_congr_right fun _ => (hedge u v).symm

-- “All copies have disjoint interiors and share the vertex x.”
-- Equality of unordered endpoint ranges suffices for the full labelled
-- graph identification, since every drawing vertex occurs at an endpoint.
theorem bRecipe_iso_of_edge_range (j : ℕ)
    (hedge : ∀ s t : String,
      ((∃ e, namedEnds j "" e = (s, t)) ∨ (∃ e, namedEnds j "" e = (t, s))) ↔
        (s, t) ∈ recursion j "" ∨ (t, s) ∈ recursion j "") :
    ∃ f : (DrawingRecipe.bRecipe j).graph ≃g recursiveGraph j,
      ∀ v, (f v).val = bRecipeLabel j "" v := by
  have hinj := bRecipeLabel_injective j
  apply bRecipe_iso_of_label_checks j hinj
  · intro s
    simp only [vertexSupport, List.mem_toFinset, List.mem_flatMap]
    constructor
    · rintro ⟨⟨u, v⟩, hm, hs⟩
      obtain ⟨e, he⟩ | ⟨e, he⟩ := (hedge u v).mpr (Or.inl hm)
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;>
          first
          | exact ⟨((DrawingRecipe.bRecipe j).ends e).1, congrArg Prod.fst he⟩
          | exact ⟨((DrawingRecipe.bRecipe j).ends e).2, congrArg Prod.snd he⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨e, he⟩ := bRecipe_vertex_incident j v
      let s := (namedEnds j "" e).1
      let t := (namedEnds j "" e).2
      have hm := (hedge s t).mp (Or.inl ⟨e, Prod.eta _ |>.symm⟩)
      have hs : bRecipeLabel j "" v = s ∨ bRecipeLabel j "" v = t :=
        he.imp (congrArg (bRecipeLabel j "")) (congrArg (bRecipeLabel j ""))
      rcases hm with hm | hm
      · exact ⟨(s, t), hm, by simpa using hs⟩
      · exact ⟨(t, s), hm, by simpa using hs.symm⟩
  · intro u v
    have he (e : (DrawingRecipe.bRecipe j).Edge) (s t : (DrawingRecipe.bRecipe j).Vertex) :
        (DrawingRecipe.bRecipe j).ends e = (s, t) ↔
        namedEnds j "" e = (bRecipeLabel j "" s, bRecipeLabel j "" t) := by
      simp only [Prod.ext_iff, namedEnds, hinj.eq_iff]
    simp only [he]
    exact hedge _ _

-- “In path order connect the first and third tips directly to x and insert
-- a D_j between x and each second and fourth tip.” Once the drawing recipe
-- has been identified with the string-labelled graph, transport its arcs
-- and preserve both terminal labels.
theorem recursiveGraph_planarArcs_of_iso (j : ℕ)
    (f : (DrawingRecipe.bRecipe j).graph ≃g recursiveGraph j)
    (hx : (f (DrawingRecipe.bRecipe j).x).val = "x")
    (ha : (f (DrawingRecipe.bRecipe j).a).val = "a") :
    ∃ ends : (DrawingRecipe.bRecipe j).Edge → vertexSupport j × vertexSupport j,
      ∃ D : PlanarArcDrawing ends,
        (∀ u v, (recursiveGraph j).Adj u v ↔
          u ≠ v ∧ ∃ e, ends e = (u, v) ∨ ends e = (v, u)) ∧
        ∃ x a : vertexSupport j, x.val = "x" ∧ a.val = "a" ∧
          ∃ original : PlanarArcDrawing (DrawingRecipe.bRecipe j).ends,
            D.vertex x = original.vertex (DrawingRecipe.bRecipe j).x ∧
            D.vertex a = original.vertex (DrawingRecipe.bRecipe j).a := by
  obtain ⟨ends, D, h, original, hDx, hDa⟩ :=
    (DrawingRecipe.bRecipe j).relabel_planarArcs f (DrawingRecipe.bRecipe_planarArcs j)
  exact ⟨ends, D, h, f _, f _, hx, ha, original, hDx, hDa⟩

end FractionalPlanar.Recursion
