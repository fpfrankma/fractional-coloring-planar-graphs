import FractionalPlanar.Recursion.SkeletonEmbedding
import Mathlib.Data.String.Basic

/-! Identification of the local embedding certificates at arbitrary prefixes. -/

namespace FractionalPlanar.Recursion

open CombinatorialEmbedding

def layerRecipe : List Edge :=
  [(1,2), (2,3), (3,1), (2,4), (4,7), (7,2), (0,7), (4,5),
    (5,8), (8,4), (8,11), (11,12), (12,8), (0,12), (5,6), (6,9),
    (9,5), (0,9), (6,1), (1,10), (10,6), (10,13), (13,14), (14,10),
    (0,14), (3,15), (15,18), (18,3), (0,18), (15,16), (16,19), (19,15),
    (19,22), (22,23), (23,19), (0,23), (16,17), (17,20), (20,16), (0,20),
    (17,1), (1,21), (21,17), (21,24), (24,25), (25,21), (0,25)]

def layerLabel (p : String) (n : Nat) : String :=
  if n = 0 then "x" else p ++ labels[n]!

private def directed {V : Type} (es : List (V × V)) : List (V × V) :=
  es.flatMap fun (u,v) => [(u,v),(v,u)]

private theorem ordered_darts (u v : String) :
    (directed [orderedEdge u v]).Perm [(u,v),(v,u)] := by
  unfold orderedEdge
  split
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ []

theorem layer_recipe (p : String) :
    skeleton p = layerRecipe.map (fun (u,v) => orderedEdge (layerLabel p u) (layerLabel p v)) := by
  rw [skeleton, layer_expanded]
  simp only [triangle, List.append_nil, List.append_assoc, String.append_assoc]
  rfl

private theorem directed_recipe (p : String) (es : List Edge) :
    (directed (es.map fun (u,v) => orderedEdge (layerLabel p u) (layerLabel p v))).Perm
      ((directed es).map fun (u,v) => (layerLabel p u, layerLabel p v)) := by
  induction es with
  | nil => exact List.Perm.nil
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    exact (ordered_darts (layerLabel p u) (layerLabel p v)).append ih

/-- C4/C5 construction: “Replace each indirect spoke inside its own thin disk
by its cofacial D_j copy, preserving both incident sectors at its terminals.”
At every prefix the numbered child-free layer identifies the oriented darts
of the actual skeleton and names its two terminals and four attachments. -/
theorem skeleton_dart_transport (p : String) :
    (directed (skeleton p)).Perm
      ((directed numberedEdges).map fun (u,v) => (layerLabel p u, layerLabel p v)) ∧
    layerLabel p 0 = "x" ∧ layerLabel p 1 = p ++ "a" ∧
    layerLabel p 11 = (p ++ Copy.prefix .b2) ++ "a" ∧
    layerLabel p 13 = (p ++ Copy.prefix .b4) ++ "a" ∧
    layerLabel p 22 = (p ++ Copy.prefix .c2) ++ "a" ∧
    layerLabel p 24 = (p ++ Copy.prefix .c4) ++ "a" := by
  have hp : (directed layerRecipe).Perm (directed numberedEdges) := by decide +kernel
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [layer_recipe]
    exact (directed_recipe p layerRecipe).trans (hp.map _)
  all_goals simp only [Copy.prefix, String.append_assoc]; rfl

theorem label_is_apex (p : String) (n : Nat) (hn : n < labels.length) :
    layerLabel p n = "x" ↔ n = 0 := by
  by_cases h : n = 0
  · simp [layerLabel, h]
  have hl : ∀ i : Fin 26, i.val ≠ 0 →
      1 ≤ labels[i.val]!.length ∧ labels[i.val]! ≠ "x" := by decide +kernel
  obtain ⟨hs, hx⟩ := hl ⟨n, hn⟩ h
  change 1 ≤ labels[n]!.length at hs
  simp only [layerLabel, h, ite_false, iff_false]
  intro he
  have he' := congrArg String.length he
  rw [String.length_append] at he'
  change p.length + labels[n]!.length = 1 at he'
  have hp : p = "" := String.length_eq_zero_iff.mp (by omega)
  subst p
  exact hx (by simpa using he)

private def avoid {V : Type} [BEq V] (x : V) (e : V × V) : Bool :=
  e.1 != x && e.2 != x

private theorem directed_filter {V : Type} [BEq V] (x : V) (es : List (V × V)) :
    directed (es.filter (avoid x)) = (directed es).filter (avoid x) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have hs : avoid x (v,u) = avoid x (u,v) := Bool.and_comm _ _
    have hc (fs : List (V × V)) :
        directed ((u,v) :: fs) = (u,v) :: (v,u) :: directed fs := rfl
    by_cases h : avoid x (u,v) = true
    · simp [hc, h, hs, ih]
    · have hf : avoid x (u,v) = false := Bool.eq_false_iff.mpr h
      simp [hc, hf, hs, ih]

/-- C4/C5 construction: “Removing x leaves outerplanar pieces attached at
single vertices to the outerplane core.” The numbered deletion of the
child-free layer identifies the actual apex-deleted darts at every prefix. -/
theorem skeleton_deletion_dart_transport (p : String) :
    (directed ((skeleton p).filter (avoid "x"))).Perm
      ((directed (numberedEdges.filter (avoid 0))).map
        fun (u,v) => (layerLabel p u, layerLabel p v)) := by
  rw [directed_filter, directed_filter]
  refine ((skeleton_dart_transport p).1.filter _).trans ?_
  rw [List.filter_map]
  apply List.Perm.of_eq
  congr 1
  apply List.filter_congr
  have hb : ∀ e ∈ directed numberedEdges, e.1 < labels.length ∧ e.2 < labels.length := by
    decide +kernel
  rintro ⟨u,v⟩ he
  obtain ⟨hu,hv⟩ := hb _ he
  rw [Bool.eq_iff_iff]
  simp [avoid, label_is_apex p u hu, label_is_apex p v hv]

end FractionalPlanar.Recursion
