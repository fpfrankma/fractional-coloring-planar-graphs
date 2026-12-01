import FractionalPlanar.Recursion.RecipeRelabel
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Tauto

/-! # Identification of the arc drawing with the manuscript recursion -/

namespace FractionalPlanar.Recursion

open Sym2

set_option maxRecDepth 8192

private def unordered (uv : String × String) : Sym2 String := s(uv.1, uv.2)

private theorem unordered_orderedEdge (u v : String) :
    unordered (orderedEdge u v) = s(u, v) := by
  unfold orderedEdge
  split
  · rfl
  · exact Sym2.eq_swap

private theorem range_four : List.range 4 = [0, 1, 2, 3] := by decide

-- The generic endpoint table and the string edge recipe have the same order,
-- including the four calls to the prefixed child.
private theorem baseEdges_eq_baseWith (p : String) :
    baseEdges p = baseWith (fun u v => orderedEdge (prefixName p u) (prefixName p v)) := by
  rfl

private theorem layer_eq_layerWith (p : String) (child : String → List (String × String)) :
    layer p child = layerWith (fun u v => orderedEdge (prefixName p u) (prefixName p v))
      (fun s => child (p ++ s)) := by
  simp only [layer, layerWith, range_four, List.flatMap_cons, List.flatMap_nil,
    triangle, triangleWith, prefixName, String.append_assoc] <;> rfl

private theorem map_baseWith {E F : Type} (f : E → F) (edge : String → String → E) :
    (baseWith edge).map f = baseWith (fun u v => f (edge u v)) := by
  rfl

private theorem map_layerWith {E F : Type} (f : E → F) (edge : String → String → E)
    (child : String → List E) :
    (layerWith edge child).map f =
      layerWith (fun u v => f (edge u v)) (fun p => (child p).map f) := by
  simp only [layerWith, range_four, List.flatMap_cons, List.flatMap_nil, List.map_append,
    triangleWith, List.map_cons, List.map_nil, Nat.reduceMod, Nat.reduceBEq,
    Bool.false_eq_true, eq_self, ite_true, ite_false]

set_option maxHeartbeats 2000000 in
-- The proof expands the eight calls to the local ear construction.
private theorem layerWith_mem {E : Type} (edge : String → String → E)
    (child : String → List E) (z : E) :
    z ∈ layerWith edge child ↔ z ∈ layerWith edge (fun _ => []) ∨
      ∃ i : Fin 4, z ∈ child (copyStem i ++ "_") := by
  have h :
      (∃ i : Fin 4, z ∈ child (copyStem i ++ "_")) ↔
        z ∈ child "BD2_" ∨ z ∈ child "BD4_" ∨ z ∈ child "CD2_" ∨ z ∈ child "CD4_" := by
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
    · rintro (hi | hi | hi | hi)
      · exact ⟨0, hi⟩
      · exact ⟨1, hi⟩
      · exact ⟨2, hi⟩
      · exact ⟨3, hi⟩
  rw [h]
  simp only [layerWith, range_four, List.flatMap_cons, List.flatMap_nil,
    Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, eq_self, ite_true, ite_false, List.mem_append,
    List.not_mem_nil, or_false]
  tauto

private def prismRange (p : String) : Finset (Sym2 String) :=
  Finset.univ.image fun e : Prism.Edge =>
    unordered (namedEnds 0 p e)

private def layerRange (p : String) : Finset (Sym2 String) :=
  (Finset.univ.image fun e : RetainedSpokeSkeletonEdge =>
    s(rimName p (Skeleton.left e), rimName p (Skeleton.right e))) ∪
  (Finset.univ.image fun e : Fin 4 × {e : Fin 5 // e ≠ 3} =>
    s(joinedName p e.1 (Join.left e.2), joinedName p e.1 (Join.right e.2)))

private theorem prism_table : (baseWith Sym2.mk).toFinset = prismRange "" := by decide

set_option maxHeartbeats 2000000 in
-- Compare the finite static templates by kernel reduction.
private theorem layer_table :
    (layerWith Sym2.mk (fun _ => [])).toFinset = layerRange "" := by decide

private theorem prism_prefixed (p : String) (v : Prism.Vertex) :
    bRecipeLabel 0 p v = prefixName p (bRecipeLabel 0 "" v) := by
  fin_cases v <;> rfl

private theorem rim_prefixed (p : String) (v : Skeleton.Vertex) :
    rimName p v = prefixName p (rimName "" v) := by
  fin_cases v <;> rfl

private theorem join_prefixed (p : String) (i : Fin 4) (v : Fin 4) :
    joinedName p i v = prefixName p (joinedName "" i v) := by
  fin_cases i <;> fin_cases v <;>
    simp only [joinedName, rimName, prefixName, String.append_assoc] <;> rfl

private theorem prism_match (p : String) :
    ((baseEdges p).map unordered).toFinset = prismRange p := by
  rw [baseEdges_eq_baseWith, map_baseWith]
  simp only [unordered_orderedEdge, ← Sym2.map_mk]
  rw [← map_baseWith, List.toFinset_map, prism_table]
  simp only [prismRange, Finset.image_image, Function.comp_def, namedEnds, unordered, Sym2.map_mk]
  congr 1
  funext e
  exact congrArg₂ Sym2.mk (prism_prefixed p _).symm (prism_prefixed p _).symm

private theorem layer_match (p : String) :
    (layerWith (fun u v => s(prefixName p u, prefixName p v)) (fun _ => [])).toFinset =
      layerRange p := by
  simp only [← Sym2.map_mk]
  have h := map_layerWith (Sym2.map (prefixName p)) Sym2.mk (fun _ => [])
  simp only [List.map_nil] at h
  rw [← h, List.toFinset_map, layer_table]
  simp only [layerRange, Finset.image_union, Finset.image_image, Function.comp_def,
    Sym2.map_mk, ← rim_prefixed, ← join_prefixed]

private theorem unordered_eq (uv : String × String) (s t : String) :
    unordered uv = s(s, t) ↔ uv = (s, t) ∨ uv = (t, s) := by
  simp only [unordered, Sym2.eq_iff, Prod.ext_iff]

private theorem sym_pair_eq (u v s t : String) :
    s(u, v) = s(s, t) ↔ (u, v) = (s, t) ∨ (u, v) = (t, s) :=
  unordered_eq (u, v) s t

private theorem mem_recursion (j : ℕ) (p s t : String) :
    s(s, t) ∈ ((recursion j p).map unordered).toFinset ↔
      (s, t) ∈ recursion j p ∨ (t, s) ∈ recursion j p := by
  simp only [List.mem_toFinset, List.mem_map, unordered_eq, and_or_left, exists_or]
  constructor
  · rintro (⟨_, hm, rfl⟩ | ⟨_, hm, rfl⟩) <;> tauto
  · rintro (h | h)
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩

-- “In path order connect the first and third tips directly to x and insert
-- a D_j between x and each second and fourth tip.” The recipe and recursion
-- have the same unordered endpoint range, at every depth and prefix.
theorem bRecipe_edge_range (j : ℕ) (p s t : String) :
    ((∃ e, namedEnds j p e = (s, t)) ∨ (∃ e, namedEnds j p e = (t, s))) ↔
      (s, t) ∈ recursion j p ∨ (t, s) ∈ recursion j p := by
  rw [← mem_recursion]
  simp only [← exists_or, ← unordered_eq]
  induction j generalizing p with
  | zero =>
    rw [recursion, prism_match]
    simp only [prismRange, Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  | succ j ih =>
    rw [show recursion (j + 1) p = layer p (recursion j) from rfl, layer_eq_layerWith]
    simp only [List.mem_toFinset, map_layerWith, unordered_orderedEdge]
    rw [layerWith_mem]
    rw [← List.mem_toFinset, layer_match]
    have hchild (i : Fin 4) :
        s(s, t) ∈ (recursion j (p ++ (copyStem i ++ "_"))).map unordered ↔
          ∃ e, unordered (namedEnds j (p ++ (copyStem i ++ "_")) e) = s(s, t) := by
      rw [← List.mem_toFinset]
      exact (ih _).symm
    simp only [layerRange, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists, hchild, unordered_eq, sym_pair_eq, exists_or, bRecipeLabel_successor_edge_range]
    constructor
    · rintro ((h | h | h) | (h | h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h)
    · rintro (((h | h) | (h | h)) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))

-- “All copies have disjoint interiors and share the vertex x. […] The new
-- upper terminal is a.” The coordinate recipe identifies with the labelled
-- recursion via its canonical label map.
theorem bRecipe_iso (j : ℕ) :
    ∃ f : (DrawingRecipe.bRecipe j).graph ≃g recursiveGraph j,
      ∀ v, (f v).val = bRecipeLabel j "" v :=
  bRecipe_iso_of_edge_range j (bRecipe_edge_range j "")

-- “In path order connect the first and third tips directly to x and insert
-- a D_j between x and each second and fourth tip.” The resulting B_j has
-- an arc drawing representing exactly the adjacencies of the edge recursion.
theorem recursiveGraph_planarArcs (j : ℕ) :
    ∃ ends : (DrawingRecipe.bRecipe j).Edge → vertexSupport j × vertexSupport j,
      ∃ _D : PlanarArcDrawing ends,
        ∀ u v, (recursiveGraph j).Adj u v ↔
          u ≠ v ∧ ∃ e, ends e = (u, v) ∨ ends e = (v, u) := by
  obtain ⟨f, hf⟩ := bRecipe_iso j
  obtain ⟨ends, D, h, _⟩ :=
    recursiveGraph_planarArcs_of_iso j f ((hf _).trans (bRecipeLabel_terminals j "").1)
      ((hf _).trans (bRecipeLabel_terminals j "").2)
  exact ⟨ends, D, h⟩

end FractionalPlanar.Recursion
