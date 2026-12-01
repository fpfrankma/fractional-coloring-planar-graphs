import FractionalPlanar.Recursion.NestedDrawing

/-! # The labelled straight-line recursion of the manuscript -/

namespace FractionalPlanar.Recursion

/-- Finite edge recipe with ordered terminals. The adjacency represented by
the table is unordered; the ordering within an entry is used for coordinates. -/
structure DrawingRecipe where
  Vertex : Type
  Edge : Type
  finite : Fintype Vertex
  decEq : DecidableEq Vertex
  x : Vertex
  a : Vertex
  ends : Edge → Vertex × Vertex

namespace DrawingRecipe

attribute [instance] DrawingRecipe.finite DrawingRecipe.decEq

/-- The normalized straight-line drawing invariant, including the edge
condition needed to replace a temporary base. -/
def Supported (R : DrawingRecipe) : Prop :=
  HasFreshEnd R.x R.a R.ends ∧ ∃ P : R.Vertex → Point,
    SegmentDrawing P R.ends ∧ P R.x = (0,0) ∧ P R.a = (1,0) ∧
      ∀ v, v ≠ R.x → v ≠ R.a → 0 < (P v).2

/-- The subdivided prism of the pinned manuscript, with x and a
at the subdivision vertices. -/
def prism : DrawingRecipe where
  Vertex := Prism.Vertex
  Edge := Prism.Edge
  finite := inferInstance
  decEq := inferInstance
  x := 0
  a := 1
  ends := Prism.ends

/-- Keep xw and the edges wt, tz, wz of the triangle. Replace temporary xz
by the whole input recipe with its two terminals identified with x and z.
The new terminals are x (0) and t (1). -/
def nested (R : DrawingRecipe) : DrawingRecipe where
  Vertex := JoinVertex R.x R.a
  Edge := JoinEdge R.Edge
  finite := inferInstance
  decEq := inferInstance
  x := .inl 0
  a := .inl 1
  ends := joinEnds R.x R.a R.ends

/-- Keep the central triangle, eight path edges, sixteen ear sides, and four
direct spokes of the pinned manuscript. Replace the four indirect spokes
by copies of the input recipe. The tips in path order are 5, 1, 12, 16.
The new terminals are the common apex x (17) and a (0). -/
def outer (R : DrawingRecipe) : DrawingRecipe where
  Vertex := LayerVertex R.Vertex R.x R.a
  Edge := LayerEdge R.Edge
  finite := inferInstance
  decEq := inferInstance
  x := .inl 17
  a := .inl 0
  ends := layerEnds R.x R.a R.ends

/-- B starts at the subdivided prism. The successor consists of the outer
layer with a nested join at each indirect spoke. -/
def bRecipe : ℕ → DrawingRecipe
  | 0 => prism
  | j + 1 => outer (nested (bRecipe j))

/-- D_j is the join of the four retained edges with B_j at x,z. -/
def dRecipe (j : ℕ) : DrawingRecipe := nested (bRecipe j)

private theorem prism_supported : prism.Supported := by
  obtain ⟨hx,ha,hinj,hs,hd,hpair,hforeign⟩ := Prism.base_drawing
  refine ⟨?_, Prism.pos, ⟨hinj, ?_, ?_, hforeign⟩, hx, ha, hs⟩
  · change HasFreshEnd (0 : Prism.Vertex) 1 Prism.ends
    unfold HasFreshEnd
    decide
  · exact fun e he => hd e (congrArg Prism.pos he)
  · exact fun e d he => segment_endpoints_of_proper (hpair e d he)

private theorem nested_supported (R : DrawingRecipe) (h : R.Supported) :
    (nested R).Supported := by
  obtain ⟨hf,P,hP,hx,ha,hs⟩ := h
  refine ⟨?_, nested_join_drawing P R.x R.a R.ends hP hx ha hs hf⟩
  change HasFreshEnd (.inl 0) (.inl 1) (joinEnds R.x R.a R.ends)
  have hkeep : ∀ e : {e : Fin 5 // e ≠ 3},
      (Join.left e ≠ 0 ∧ Join.left e ≠ 1) ∨ (Join.right e ≠ 0 ∧ Join.right e ≠ 1) := by
    decide
  have ht (v : R.Vertex) : joinChild R.x R.a v ≠ .inl 1 := by
    unfold joinChild
    split
    · exact fun he => (show (0 : Fin 4) ≠ 1 from by decide) (Sum.inl.inj he)
    · split
      · exact fun he => (show (3 : Fin 4) ≠ 1 from by decide) (Sum.inl.inj he)
      · simp
  rintro (e | e)
  · simpa only [joinEnds, Sum.inl.injEq, ne_eq] using hkeep e
  · rcases hf e with hl | hr
    · exact Or.inl ⟨by simp [joinEnds, joinChild, hl.1, hl.2], ht _⟩
    · exact Or.inr ⟨by simp [joinEnds, joinChild, hr.1, hr.2], ht _⟩

private theorem outer_supported (R : DrawingRecipe) (h : R.Supported) :
    (outer R).Supported := by
  obtain ⟨hf,P,hP,hx,ha,hs⟩ := h
  refine ⟨?_, outer_layer_drawing P R.x R.a R.ends hP hx ha hs hf⟩
  change HasFreshEnd (.inl 17) (.inl 0) (layerEnds R.x R.a R.ends)
  have hkeep : ∀ e : RetainedSpokeSkeletonEdge,
      (Skeleton.left e ≠ 17 ∧ Skeleton.left e ≠ 0) ∨
      (Skeleton.right e ≠ 17 ∧ Skeleton.right e ≠ 0) := by decide
  have htip : ∀ i, layerTerminal i false ≠ 0 ∧ layerTerminal i true ≠ 0 := by decide
  have ht (i : Fin 4) (v : R.Vertex) : layerChild R.x R.a i v ≠ .inl 0 := by
    unfold layerChild
    split
    · exact fun he => (htip i).1 (Sum.inl.inj he)
    · split
      · exact fun he => (htip i).2 (Sum.inl.inj he)
      · simp
  rintro (e | ⟨i,e⟩)
  · simpa only [layerEnds, Sum.inl.injEq, ne_eq] using hkeep e
  · rcases hf e with hl | hr
    · exact Or.inl ⟨by simp [layerEnds, layerChild, hl.1, hl.2], ht i _⟩
    · exact Or.inr ⟨by simp [layerEnds, layerChild, hr.1, hr.2], ht i _⟩

-- “In path order connect the first and third tips directly to x and insert a
-- D_j between x and each second and fourth tip. […] The new upper terminal is a.”
theorem bRecipe_supported (j : ℕ) : (bRecipe j).Supported := by
  induction j with
  | zero => exact prism_supported
  | succ j ih => exact outer_supported _ (nested_supported _ ih)

-- “Given B_j […] form D_j(x,t) from a fresh triangle tzw, an edge xw and
-- a copy B_j(x,z).”
theorem dRecipe_supported (j : ℕ) : (dRecipe j).Supported :=
  nested_supported _ (bRecipe_supported j)

end DrawingRecipe
end FractionalPlanar.Recursion
