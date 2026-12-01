import FractionalPlanar.Recursion.PlanarArcDrawing
import FractionalPlanar.Recursion.RecursiveGraph

/-! # The graph and string labels of the drawing table -/

namespace FractionalPlanar.Recursion

/-- The simple graph obtained by forgetting the edge orientation in a drawing table. -/
def DrawingRecipe.graph (R : DrawingRecipe) : SimpleGraph R.Vertex :=
  SimpleGraph.fromRel fun u v => ∃ e, R.ends e = (u, v)

def prismName (v : Prism.Vertex) : String :=
  !["x", "a", "p1", "p2", "p3", "q1", "q2", "q3"] v

private def prismVertex (v : Prism.Vertex) : vertexSupport 0 :=
  ⟨prismName v, (show ∀ u, prismName u ∈ vertexSupport 0 from by decide) v⟩

private theorem prismVertex_bijective : Function.Bijective prismVertex := by
  constructor
  · intro u v h
    exact (show ∀ u v, prismName u = prismName v → u = v from by decide) u v
      (congrArg Subtype.val h)
  · have h : ∀ w : vertexSupport 0, ∃ v : Prism.Vertex, prismVertex v = w := by decide
    exact h

private theorem prism_rel : ∀ u v : Prism.Vertex,
    ((∃ e : Prism.Edge, Prism.ends e = (u, v)) ∨
      (∃ e : Prism.Edge, Prism.ends e = (v, u))) ↔
    (prismName u, prismName v) ∈ recursion 0 "" ∨
      (prismName v, prismName u) ∈ recursion 0 "" :=
  by decide

private noncomputable def prismIso : (DrawingRecipe.bRecipe 0).graph ≃g recursiveGraph 0 where
  toEquiv := Equiv.ofBijective prismVertex prismVertex_bijective
  map_rel_iff' := by
    intro u v
    change Prism.Vertex at u v
    change (prismVertex u ≠ prismVertex v ∧ _) ↔ (u ≠ v ∧ _)
    rw [prismVertex_bijective.injective.ne_iff]
    exact and_congr_right fun _ => (prism_rel u v).symm

-- “Start with a triangular prism” with the two subdivision terminals x and a.
-- The drawing table and the labelled edge recursion give the same base graph.
theorem bRecipe_zero_iso :
    ∃ f : (DrawingRecipe.bRecipe 0).graph ≃g recursiveGraph 0,
      (f (DrawingRecipe.bRecipe 0).x).val = "x" ∧
      (f (DrawingRecipe.bRecipe 0).a).val = "a" :=
  ⟨prismIso, rfl, rfl⟩

def rimName (p : String) (v : Skeleton.Vertex) : String :=
  if v = 17 then "x" else p ++
    (!["a", "By4", "Bv3", "By3", "Bv2", "By2", "Bv1", "By1", "b",
       "c", "Cy1", "Cv1", "Cy2", "Cv2", "Cy3", "Cv3", "Cy4", ""] :
      Skeleton.Vertex → String) v

def copyStem (i : Fin 4) : String :=
  !["BD2", "BD4", "CD2", "CD4"] i

/-- Label the vertices used for coordinates with the strings from the edge recursion.
At an indirect spoke the join vertex w receives the name ending in w, and z
receives the terminal name of the recursive copy. -/
def bRecipeLabel : (j : ℕ) → String → (DrawingRecipe.bRecipe j).Vertex → String
  | 0, p, v => if (show Prism.Vertex from v) = (0 : Prism.Vertex) then "x" else p ++ prismName v
  | j + 1, p, .inl v => rimName p v
  | j + 1, p, .inr (i, ⟨.inl v, _⟩) =>
    (![ "x", rimName p (layerTerminal i true), p ++ copyStem i ++ "w",
       (p ++ (copyStem i ++ "_")) ++ "a"] : Fin 4 → String) v
  | j + 1, p, .inr (i, ⟨.inr v, _⟩) =>
    bRecipeLabel j (p ++ (copyStem i ++ "_")) v.val

-- “All copies have disjoint interiors and share the vertex x. […] The new
-- upper terminal is a.” These are the labels of the two recipe terminals.
theorem bRecipeLabel_terminals (j : ℕ) (p : String) :
    bRecipeLabel j p (DrawingRecipe.bRecipe j).x = "x" ∧
      bRecipeLabel j p (DrawingRecipe.bRecipe j).a = p ++ "a" := by
  cases j <;> simp [bRecipeLabel, DrawingRecipe.bRecipe, DrawingRecipe.prism,
    DrawingRecipe.outer, rimName, prismName]

def joinedName (p : String) (i : Fin 4) : Fin 4 → String :=
  !["x", rimName p (layerTerminal i true), p ++ copyStem i ++ "w",
    (p ++ (copyStem i ++ "_")) ++ "a"]

private theorem bRecipeLabel_join_retained (j : ℕ) (p : String) (i : Fin 4)
    (v : Fin 4) :
    bRecipeLabel (j + 1) p
      (layerChild (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).x
        (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).a i (.inl v)) =
      joinedName p i v := by
  have h : layerTerminal i false = 17 := (indirect_labels.1 i).2.1
  fin_cases v <;> simp [DrawingRecipe.nested, layerChild, bRecipeLabel, joinedName,
    rimName, h]

-- “All copies have disjoint interiors and share the vertex x.”
-- On each inserted child the two identifications preserve the recursion labels,
-- including the terminal at z; all interior vertices carry the child's prefix.
theorem bRecipeLabel_successor_copy (j : ℕ) (p : String) (i : Fin 4)
    (v : (DrawingRecipe.bRecipe j).Vertex) :
    bRecipeLabel (j + 1) p
      (layerChild (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).x
        (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).a i
        (joinChild (DrawingRecipe.bRecipe j).x (DrawingRecipe.bRecipe j).a v)) =
      bRecipeLabel j (p ++ (copyStem i ++ "_")) v := by
  let q := p ++ (copyStem i ++ "_")
  have h := bRecipeLabel_terminals j q
  by_cases hx : v = (DrawingRecipe.bRecipe j).x
  · rw [hx, h.1]
    simpa [joinChild, joinedName] using
      bRecipeLabel_join_retained j p i 0
  · by_cases ha : v = (DrawingRecipe.bRecipe j).a
    · rw [ha, h.2]
      have hax : (DrawingRecipe.bRecipe j).a ≠ (DrawingRecipe.bRecipe j).x := ha ▸ hx
      simpa [joinChild, joinedName, hax, q] using bRecipeLabel_join_retained j p i 3
    · simp [joinChild, hx, ha, DrawingRecipe.nested, layerChild, bRecipeLabel]

private theorem rimName_prefix (p q : String) (v : Skeleton.Vertex) (hv : v ≠ 17) :
    rimName (p ++ q) v = p ++ rimName q v := by
  simp [rimName, hv, String.append_assoc]

-- “All copies have disjoint interiors and share the vertex x.”
-- Prefixing a copy prefixes every non-apex label; the apex instead keeps "x".
theorem bRecipeLabel_prefix (j : ℕ) (p q : String)
    (v : (DrawingRecipe.bRecipe j).Vertex) (hv : v ≠ (DrawingRecipe.bRecipe j).x) :
    bRecipeLabel j (p ++ q) v = p ++ bRecipeLabel j q v := by
  induction j generalizing q with
  | zero =>
    change (show Prism.Vertex from v) ≠ 0 at hv
    simp [bRecipeLabel, hv, String.append_assoc]
  | succ j ih =>
    change LayerVertex (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).Vertex
      (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).x
      (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).a at v
    rcases v with s | ⟨i, ⟨s | w, hs, ht⟩⟩
    · exact rimName_prefix p q s (fun h => hv (congrArg Sum.inl h))
    · fin_cases s
      · exact (hs rfl).elim
      · exact (ht rfl).elim
      · simp [bRecipeLabel, String.append_assoc]
      · simp [bRecipeLabel, String.append_assoc]
    · have h := ih (q ++ (copyStem i ++ "_")) w.val w.property.1
      simpa only [bRecipeLabel, String.append_assoc] using h

private def childStem (i : Fin 4) : String := copyStem i ++ "_"
private def joinStem (i : Fin 4) : String := copyStem i ++ "w"
private def labelTag (s : String) : List Char := s.toList.take 4

private theorem labelTag_child (i : Fin 4) (s : String) :
    labelTag (childStem i ++ s) = (childStem i).toList := by
  have h : ∀ i : Fin 4, (childStem i).toList.length = 4 := by decide
  simp only [labelTag, String.toList_append, ← h i, List.take_left]

private theorem append_label_cancel (p : String) {s t : String}
    (h : p ++ s = p ++ t) : s = t := by
  have hh : p.toList ++ s.toList = p.toList ++ t.toList := by
    simpa only [String.toList_append] using congrArg String.toList h
  simpa only [String.ofList_toList] using congrArg String.ofList (List.append_cancel_left hh)

private theorem successor_vertex_cases (j : ℕ) (v : (DrawingRecipe.bRecipe (j + 1)).Vertex) :
    (∃ s : Skeleton.Vertex, v = .inl s) ∨
    (∃ i : Fin 4, v = .inr (i, ⟨.inl 2,
      fun h => (by decide : (2 : Fin 4) ≠ 0) (Sum.inl.inj h),
      fun h => (by decide : (2 : Fin 4) ≠ 1) (Sum.inl.inj h)⟩)) ∨
    (∃ (i : Fin 4) (u : (DrawingRecipe.bRecipe j).Vertex),
      u ≠ (DrawingRecipe.bRecipe j).x ∧
      v = layerChild (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).x
        (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).a i
        (joinChild (DrawingRecipe.bRecipe j).x (DrawingRecipe.bRecipe j).a u)) := by
  have hxa : (DrawingRecipe.bRecipe j).x ≠ (DrawingRecipe.bRecipe j).a := by
    cases j with
    | zero => exact (by decide : (0 : Prism.Vertex) ≠ 1)
    | succ j =>
      exact fun h => (by decide : (17 : Skeleton.Vertex) ≠ 0) (Sum.inl.inj h)
  change LayerVertex (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).Vertex
    (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).x
    (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).a at v
  rcases v with s | ⟨i, ⟨s | w, hx, ht⟩⟩
  · exact Or.inl ⟨s, rfl⟩
  · fin_cases s
    · exact (hx rfl).elim
    · exact (ht rfl).elim
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · refine Or.inr (Or.inr ⟨i, (DrawingRecipe.bRecipe j).a, Ne.symm hxa, ?_⟩)
      simp [joinChild, Ne.symm hxa, layerChild, DrawingRecipe.nested] <;> rfl
  · refine Or.inr (Or.inr ⟨i, w.val, w.property.1, ?_⟩)
    simp [joinChild, w.property.1, w.property.2, layerChild, DrawingRecipe.nested] <;> rfl

-- “All copies have disjoint interiors and share the vertex x.”
-- The labels of the assembled vertex type are distinct.
theorem bRecipeLabel_injective (j : ℕ) : Function.Injective (bRecipeLabel j "") := by
  induction j with
  | zero =>
    have hbase (u : Prism.Vertex) : bRecipeLabel 0 "" u = prismName u := by
      fin_cases u <;> rfl
    intro u v h
    change Prism.Vertex at u v
    rw [hbase, hbase] at h
    exact (show ∀ u v, prismName u = prismName v → u = v from by decide) u v h
  | succ j ih =>
    let R := DrawingRecipe.bRecipe j
    let N := DrawingRecipe.nested R
    let child := fun (i : Fin 4) (u : R.Vertex) => layerChild N.x N.a i (joinChild R.x R.a u)
    have hs (s : Skeleton.Vertex) :
        bRecipeLabel (j + 1) "" (.inl s) = rimName "" s := rfl
    have hw (i : Fin 4) : bRecipeLabel (j + 1) "" (.inr (i, ⟨.inl 2,
        fun h => (by decide : (2 : Fin 4) ≠ 0) (Sum.inl.inj h),
        fun h => (by decide : (2 : Fin 4) ≠ 1) (Sum.inl.inj h)⟩)) = joinStem i := by
      simp [bRecipeLabel, joinStem]
    have hc (i : Fin 4) (v : R.Vertex) (hv : v ≠ R.x) :
        bRecipeLabel (j + 1) "" (layerChild (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).x
          (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).a i
          (joinChild (DrawingRecipe.bRecipe j).x (DrawingRecipe.bRecipe j).a v)) =
          childStem i ++ bRecipeLabel j "" v := by
      change bRecipeLabel (j + 1) "" (child i v) = _
      rw [show bRecipeLabel (j + 1) "" (child i v) = bRecipeLabel j ("" ++ childStem i) v
        from bRecipeLabel_successor_copy j "" i v]
      simpa only [String.empty_append, String.append_empty] using
        bRecipeLabel_prefix j (childStem i) "" v hv
    let tag : Skeleton.Vertex ⊕ (Fin 4 ⊕ Fin 4) → List Char
      | .inl s => labelTag (rimName "" s)
      | .inr (.inl i) => labelTag (joinStem i)
      | .inr (.inr i) => (childStem i).toList
    have htag : ∀ u v, tag u = tag v → u = v := by decide
    intro u v h
    rcases successor_vertex_cases j u with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨i, u, hu, rfl⟩ <;>
      rcases successor_vertex_cases j v with ⟨t, rfl⟩ | ⟨k, rfl⟩ | ⟨k, v, hv, rfl⟩
    · have e := htag (.inl s) (.inl t) (congrArg labelTag h)
      cases e
      rfl
    · exact nomatch htag (.inl s) (.inr (.inl k)) (by simpa only [hs, hw] using congrArg labelTag h)
    · exact nomatch htag (.inl s) (.inr (.inr k))
        (by simpa only [hs, hc k v hv, labelTag_child] using congrArg labelTag h)
    · exact nomatch htag (.inr (.inl i)) (.inl t) (by simpa only [hs, hw] using congrArg labelTag h)
    · have e := htag (.inr (.inl i)) (.inr (.inl k))
        (by simpa only [hw] using congrArg labelTag h)
      cases e
      rfl
    · have e := htag (.inr (.inl i)) (.inr (.inr k))
        (by simpa only [hw, hc k v hv, labelTag_child] using congrArg labelTag h)
      cases e
    · exact nomatch htag (.inr (.inr i)) (.inl t)
        (by simpa only [hs, hc i u hu, labelTag_child] using congrArg labelTag h)
    · have e := htag (.inr (.inr i)) (.inr (.inl k))
        (by simpa only [hw, hc i u hu, labelTag_child] using congrArg labelTag h)
      cases e
    · have e := htag (.inr (.inr i)) (.inr (.inr k))
        (by simpa only [hc i u hu, hc k v hv, labelTag_child] using congrArg labelTag h)
      cases e
      rw [hc i u hu, hc i v hv] at h
      exact congrArg (child i) (ih (append_label_cancel _ h))

-- “Take a triangular prism and subdivide two matching edges once”; at a
-- successor, “insert a D_j between x and each second and fourth tip.”
-- Every vertex of the assembled recipe is incident with an edge.
theorem bRecipe_vertex_incident (j : ℕ) (v : (DrawingRecipe.bRecipe j).Vertex) :
    ∃ e, v = ((DrawingRecipe.bRecipe j).ends e).1 ∨
      v = ((DrawingRecipe.bRecipe j).ends e).2 := by
  induction j with
  | zero =>
    exact (show ∀ u : Prism.Vertex, ∃ e : Prism.Edge,
      u = (Prism.ends e).1 ∨ u = (Prism.ends e).2 from by decide) v
  | succ j ih =>
    change ∃ e : LayerEdge (JoinEdge (DrawingRecipe.bRecipe j).Edge), _
    rcases successor_vertex_cases j v with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨i, u, _, rfl⟩
    · obtain ⟨e, h⟩ := (show ∀ s : Skeleton.Vertex, ∃ e : RetainedSpokeSkeletonEdge,
        s = Skeleton.left e ∨ s = Skeleton.right e from by decide) s
      exact ⟨.inl e, h.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · refine ⟨.inr (i, .inl ⟨0, by decide⟩), Or.inr ?_⟩
      change _ = layerChild (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).x
        (DrawingRecipe.nested (DrawingRecipe.bRecipe j)).a i (.inl 2)
      simp [layerChild, DrawingRecipe.nested]
    · obtain ⟨e, h⟩ := ih u
      let R := DrawingRecipe.bRecipe j
      let f := fun v : R.Vertex => layerChild R.nested.x R.nested.a i (joinChild R.x R.a v)
      exact ⟨.inr (i, .inr e), h.imp (congrArg f) (congrArg f)⟩

/-- The two ordered endpoint labels of one drawing-recipe edge. -/
def namedEnds (j : ℕ) (p : String) (e : (DrawingRecipe.bRecipe j).Edge) :
    String × String :=
  let uv := (DrawingRecipe.bRecipe j).ends e
  (bRecipeLabel j p uv.1, bRecipeLabel j p uv.2)

-- “In path order connect the first and third tips directly to x and insert
-- a D_j between x and each second and fourth tip.” The endpoint table splits
-- into retained skeleton edges, the four joins, and the four recursive copies.
theorem bRecipeLabel_successor_edge_range (j : ℕ) (p : String) (uv : String × String) :
    (∃ e, namedEnds (j + 1) p e = uv) ↔
      (∃ e : RetainedSpokeSkeletonEdge,
        (rimName p (Skeleton.left e), rimName p (Skeleton.right e)) = uv) ∨
      (∃ (i : Fin 4) (e : {e : Fin 5 // e ≠ 3}),
        (joinedName p i (Join.left e), joinedName p i (Join.right e)) = uv) ∨
      (∃ (i : Fin 4) (e : (DrawingRecipe.bRecipe j).Edge),
        namedEnds j (p ++ (copyStem i ++ "_")) e = uv) := by
  change (∃ e : LayerEdge (JoinEdge (DrawingRecipe.bRecipe j).Edge), _) ↔ _
  have hkeep (e : RetainedSpokeSkeletonEdge) :
      namedEnds (j + 1) p (.inl e) =
        (rimName p (Skeleton.left e), rimName p (Skeleton.right e)) := rfl
  have hjoin (i : Fin 4) (e : {e : Fin 5 // e ≠ 3}) :
      namedEnds (j + 1) p (.inr (i, .inl e)) =
        (joinedName p i (Join.left e), joinedName p i (Join.right e)) :=
    Prod.ext (bRecipeLabel_join_retained j p i _) (bRecipeLabel_join_retained j p i _)
  have hcopy (i : Fin 4) (e : (DrawingRecipe.bRecipe j).Edge) :
      namedEnds (j + 1) p (.inr (i, .inr e)) =
        namedEnds j (p ++ (copyStem i ++ "_")) e :=
    Prod.ext (bRecipeLabel_successor_copy j p i _) (bRecipeLabel_successor_copy j p i _)
  constructor
  · rintro ⟨e | ⟨i, e | e⟩, h⟩
    · exact Or.inl ⟨e, (hkeep e).symm.trans h⟩
    · exact Or.inr (Or.inl ⟨i, e, (hjoin i e).symm.trans h⟩)
    · exact Or.inr (Or.inr ⟨i, e, (hcopy i e).symm.trans h⟩)
  · rintro (⟨e, h⟩ | ⟨i, e, h⟩ | ⟨i, e, h⟩)
    · exact ⟨.inl e, (hkeep e).trans h⟩
    · exact ⟨.inr (i, .inl e), (hjoin i e).trans h⟩
    · exact ⟨.inr (i, .inr e), (hcopy i e).trans h⟩

-- “Take a triangular prism and subdivide two matching edges once, naming the
-- subdivision vertices x,a.” The base recursive graph has a planar arc drawing
-- with precisely its graph adjacencies.
theorem recursiveGraph_zero_planarArcs :
    ∃ ends : Prism.Edge → vertexSupport 0 × vertexSupport 0,
      Nonempty (PlanarArcDrawing ends) ∧
        ∀ u v, (recursiveGraph 0).Adj u v ↔
          u ≠ v ∧ ∃ e, ends e = (u, v) ∨ ends e = (v, u) := by
  let f : Prism.Vertex ≃ vertexSupport 0 := prismIso.toEquiv
  let ends : Prism.Edge → vertexSupport 0 × vertexSupport 0 :=
    fun e => (f (Prism.ends e).1, f (Prism.ends e).2)
  have hD : Nonempty (PlanarArcDrawing Prism.ends) := DrawingRecipe.bRecipe_planarArcs 0
  obtain ⟨D⟩ := hD
  have hleft (e : Prism.Edge) : f.symm (ends e).1 = (Prism.ends e).1 :=
    f.symm_apply_apply _
  have hright (e : Prism.Edge) : f.symm (ends e).2 = (Prism.ends e).2 :=
    f.symm_apply_apply _
  refine ⟨ends, ⟨{
    vertex := D.vertex ∘ f.symm
    edge := D.edge
    vertex_injective := D.vertex_injective.comp f.symm.injective
    edge_embedding := D.edge_embedding
    at_zero := fun e => by simpa only [Function.comp_apply, hleft] using D.at_zero e
    at_one := fun e => by simpa only [Function.comp_apply, hright] using D.at_one e
    vertex_incidence := ?_
    edge_intersection := fun e d h => by
      simpa only [Function.comp_apply, hleft, hright] using D.edge_intersection e d h
  }⟩, ?_⟩
  · intro e v
    change (D.vertex (f.symm v) ∈ Set.range (D.edge e)) ↔ _
    have hl : f.symm v = (Prism.ends e).1 ↔ v = (ends e).1 := by
      rw [← hleft e]
      exact f.symm.injective.eq_iff
    have hr : f.symm v = (Prism.ends e).2 ↔ v = (ends e).2 := by
      rw [← hright e]
      exact f.symm.injective.eq_iff
    exact (D.vertex_incidence e (f.symm v)).trans (or_congr hl hr)
  · intro u v
    have he (e : Prism.Edge) (u v : vertexSupport 0) :
        Prism.ends e = (f.symm u, f.symm v) ↔ ends e = (u, v) := by
      change (_ = _) ↔ (f (Prism.ends e).1, f (Prism.ends e).2) = (u, v)
      change _ ↔ (f (Prism.ends e).1, f (Prism.ends e).2) = (u, v)
      simp only [Prod.ext_iff, Prod.fst, Prod.snd, f.apply_eq_iff_eq_symm_apply]
    rw [← prismIso.symm.map_rel_iff]
    change (f.symm u ≠ f.symm v ∧
      ((∃ e : Prism.Edge, Prism.ends e = (f.symm u, f.symm v)) ∨
        (∃ e : Prism.Edge, Prism.ends e = (f.symm v, f.symm u)))) ↔ _
    simp only [f.symm.injective.ne_iff, he, exists_or]

end FractionalPlanar.Recursion
