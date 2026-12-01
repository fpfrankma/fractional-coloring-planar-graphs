import FractionalPlanar.Recursion.BaseEmbedding
import FractionalPlanar.Recursion.PortDarts
import Mathlib.Data.List.Perm.Basic

namespace FractionalPlanar.Recursion

open CombinatorialEmbedding

private def baseLabels : List String := ["x", "a", "p1", "p2", "p3", "q1", "q2", "q3"]

theorem baseLabel_injective (p : String) :
    Function.Injective (fun i : Fin 8 => baseLabel p i.val) := by
  have hd : baseLabels.Nodup := by decide
  intro i k h
  change baseLabel p i.val = baseLabel p k.val at h
  have apex (n : Fin 8) : baseLabel p n.val = "x" → n.val = 0 := by
    intro hn
    by_contra nz
    have len : ∀ m : Fin 8, m.val ≠ 0 →
        ((["","a","p1","p2","p3","q1","q2","q3"][m.val]?.getD "") : String).length ≥ 1 := by
      decide
    have hlab := hn
    simp only [baseLabel, nz, if_false] at hn
    have hl := congrArg String.length hn
    simp only [String.length_append] at hl
    change p.length + ((["","a","p1","p2","p3","q1","q2","q3"][n.val]?.getD "") : String).length = 1 at hl
    have hp : p = "" := String.length_eq_zero_iff.mp (by have := len n nz; omega)
    subst p
    have hc : ∀ m : Fin 8, m.val ≠ 0 → baseLabel "" m.val ≠ "x" := by decide
    exact hc n nz hlab
  apply Fin.ext
  by_cases hi : i.val = 0
  · rw [hi] at h
    exact hi.trans (apex k h.symm).symm
  · have hk : k.val ≠ 0 := by
      intro hk
      rw [hk] at h
      exact hi (apex i h)
    simp only [baseLabel, hi, hk, if_false] at h
    have get (m : Fin 8) (hm : m.val ≠ 0) :
        ["","a","p1","p2","p3","q1","q2","q3"][m.val]?.getD "" =
          baseLabels[m.val]'(by exact m.isLt) := by
      revert hm
      exact (by decide : ∀ n : Fin 8, n.val ≠ 0 →
        ["","a","p1","p2","p3","q1","q2","q3"][n.val]?.getD "" =
          baseLabels[n.val]'(by exact n.isLt)) m
    have he := (String.append_right_inj p).mp h
    rw [get i hi, get k hk] at he
    calc
      i.val = baseLabels.idxOf baseLabels[i.val] := (hd.idxOf_getElem i.val i.isLt).symm
      _ = baseLabels.idxOf baseLabels[k.val] := congrArg baseLabels.idxOf he
      _ = k.val := hd.idxOf_getElem k.val k.isLt

private theorem base_label_mem (p : String) (i : Fin 8) :
    baseLabel p i.val ∈ recursiveNames 0 p := by
  apply ((recursive_numbering 0 p).2.2.2.1 _).mpr
  have hh : ∀ n : Fin 8, ∃ m : Fin 8, (m.val, n.val) ∈ bidirected baseNumberedEdges :=
    by decide +kernel
  obtain ⟨m, hm⟩ := hh i
  have hp := (base_cofacial_embedding p).2.2.2.2.2
  have hd := hp.symm.subset (List.mem_map_of_mem hm)
  obtain ⟨⟨u, v⟩, he, hd⟩ := List.mem_flatMap.mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
  exact ⟨u, v, he, hd.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)⟩

/-- Extend the base index map outside its support using indices beyond the table. -/
def baseRelabel (p : String) (i : Nat) : Nat :=
  if i < 8 then (recursiveNames 0 p).idxOf (baseLabel p i)
  else (recursiveNames 0 p).length + i

private theorem baseRelabel_injective (p : String) : Function.Injective (baseRelabel p) := by
  intro u v h
  unfold baseRelabel at h
  by_cases hu : u < 8 <;> by_cases hv : v < 8 <;> simp only [hu, hv, if_true, if_false] at h
  · have he := congrArg (fun n => (recursiveNames 0 p)[n]?) h
    rw [List.getElem?_idxOf (base_label_mem p ⟨u, hu⟩),
      List.getElem?_idxOf (base_label_mem p ⟨v, hv⟩)] at he
    exact congrArg Fin.val (baseLabel_injective p (Option.some.inj he))
  · have hb := List.idxOf_lt_length_iff.mpr (base_label_mem p ⟨u, hu⟩)
    change (recursiveNames 0 p).idxOf (baseLabel p u) < _ at hb
    omega
  · have hb := List.idxOf_lt_length_iff.mpr (base_label_mem p ⟨v, hv⟩)
    change (recursiveNames 0 p).idxOf (baseLabel p v) < _ at hb
    omega
  · omega



private theorem base_vertices (p : String) :
    (baseVertices.map (baseRelabel p)).Perm (List.range (recursiveNames 0 p).length) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.map (baseRelabel_injective p))
    List.nodup_range).mpr
  intro n
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hb : i < 8 := hi
    simpa only [baseRelabel, if_pos hb] using
      List.idxOf_lt_length_iff.mpr (base_label_mem p ⟨i, hb⟩)
  · intro hn
    let a := (recursiveNames 0 p)[n]
    have ha : Incident (recursion 0 p) a :=
      ((recursive_numbering 0 p).2.2.2.1 a).mp (List.getElem_mem hn)
    obtain ⟨u, v, he, h⟩ := ha
    have hd : (v, u) ∈ (recursion 0 p).flatMap (fun (x, y) => [(x, y), (y, x)]) :=
      List.mem_flatMap.mpr ⟨(u, v), he, by simp⟩
    have hd' : (u, v) ∈ (recursion 0 p).flatMap (fun (x, y) => [(x, y), (y, x)]) :=
      List.mem_flatMap.mpr ⟨(u, v), he, by simp⟩
    have inc : ∃ b, (b, a) ∈ (recursion 0 p).flatMap
        (fun (x, y) => [(x, y), (y, x)]) := by
      rcases h with rfl | rfl
      · exact ⟨v, hd⟩
      · exact ⟨u, hd'⟩
    obtain ⟨b, hb⟩ := inc
    obtain ⟨⟨k, i⟩, hi, eq⟩ := List.mem_map.mp
      ((base_cofacial_embedding p).2.2.2.2.2.subset hb)
    have bound : ∀ e ∈ bidirected baseNumberedEdges, e.2 < 8 := by decide +kernel
    have h8 := bound (k, i) hi
    refine ⟨i, h8, ?_⟩
    rw [baseRelabel, if_pos h8, show baseLabel p i = a from congrArg Prod.snd eq]
    exact (recursive_numbering 0 p).1.idxOf_getElem n hn

private def baseRecipe : List Edge :=
  [(2,3), (3,4), (4,2), (5,6), (6,7), (7,5), (4,7), (0,2), (0,5), (1,3), (1,6)]

private theorem base_recipe (p : String) :
    recursion 0 p = baseRecipe.map (fun (u, v) => orderedEdge (baseLabel p u) (baseLabel p v)) :=
  rfl

private theorem base_recipe_encoding (p : String) (E : List Edge) (hE : E ⊆ baseRecipe) :
    (E.map (mapEdge id)).map (mapEdge (baseRelabel p)) =
      encodeEdges (recursiveNames 0 p)
        (E.map fun (u, v) => orderedEdge (baseLabel p u) (baseLabel p v)) := by
  rw [encodeEdges, List.map_map, List.map_map]
  apply List.map_congr_left
  rintro ⟨u, v⟩ he
  have bounds : ∀ e ∈ baseRecipe, e.1 < 8 ∧ e.2 < 8 := by decide +kernel
  obtain ⟨hu, hv⟩ := bounds _ (hE he)
  simp only [Function.comp_apply, mapEdge_sort]
  unfold orderedEdge
  split <;> simp [mapEdge, baseRelabel, hu, hv, min_comm, max_comm]

private theorem base_edges (p : String) :
    baseNumberedEdges.map (mapEdge (baseRelabel p)) =
      encodeEdges (recursiveNames 0 p) (recursion 0 p) := by
  rw [base_recipe, ← base_recipe_encoding p _ (fun _ h => h)]
  rfl

private theorem base_zero (p : String) : baseRelabel p 0 = 0 := rfl

private theorem base_one (p : String) : baseRelabel p 1 = 1 := by
  have h := baseRelabel_injective p
  have hn : (recursiveNames 0 p).idxOf (p ++ "a") ≠ 0 := by
    intro he
    exact (by decide : (1 : Nat) ≠ 0) (h (he.trans (base_zero p).symm))
  by_cases he : "x" = p ++ "a"
  · exact False.elim (hn (by simp [recursiveNames, ← he]))
  · simp [baseRelabel, baseLabel, recursiveNames, List.idxOf_cons, he]

/-- C4/C5 base construction: "The rectangular face between those edges
exhibits cofaciality." The marked sphere certificate uses the precise
recursive edge and vertex tables, with the rooted order starting at zero. -/
theorem base_recursive_marked_embedding (p : String) :
    ∃ order faces face,
      sphereEmbedding (List.range (recursiveNames 0 p).length)
        (encodeEdges (recursiveNames 0 p) (recursion 0 p)) order faces ∧
      order.head? = some (0, 0) ∧ face ∈ faces ∧ 0 ∈ face ∧ 1 ∈ face := by
  let f := baseRelabel p
  obtain ⟨hs, h0, h1, _⟩ := base_cofacial_embedding p
  have hm := mapped_sphere_embedding f (baseRelabel_injective p) _ _ _ _ hs
  have hp := base_vertices p
  obtain ⟨ho, hc, hf, hd, hr, he⟩ := hm
  refine ⟨baseOrder.map (mapPair f), (baseTerminalFace :: baseOtherFaces).map (List.map f),
    baseTerminalFace.map f, ⟨ho.trans hp, ?_, hf, ?_, ?_, ?_⟩, ?_, by simp, ?_, ?_⟩
  · rwa [← base_edges p]
  · rwa [← base_edges p]
  · apply List.all_eq_true.mpr
    intro v hv
    exact List.all_eq_true.mp hr _ (hp.symm.subset hv)
  · rwa [← hp.length_eq, ← base_edges p]
  · rfl
  · exact List.mem_map.mpr ⟨0, h0, base_zero p⟩
  · exact List.mem_map.mpr ⟨1, h1, base_one p⟩


private def avoid {α : Type} [BEq α] (x : α) : α × α → Bool
  | (u, v) => u != x && v != x

private theorem base_deleted_edges (p : String) :
    ((baseNumberedEdges.filter (avoid 0)).map (mapEdge (baseRelabel p))) =
      encodeEdges (recursiveNames 0 p) ((recursion 0 p).filter (avoid "x")) := by
  have nonzero {i : Nat} (h : i < 8) : baseLabel p i = "x" ↔ i = 0 := by
    constructor
    · intro he
      exact congrArg Fin.val (baseLabel_injective p (a₁ := ⟨i, h⟩) (a₂ := ⟨0, by decide⟩) he)
    · rintro rfl
      rfl
  have hf : (recursion 0 p).filter (avoid "x") =
      (baseRecipe.filter (avoid 0)).map (fun (u, v) => orderedEdge (baseLabel p u) (baseLabel p v)) := by
    rw [base_recipe, List.filter_map]
    congr 1
    apply List.filter_congr
    rintro ⟨u,v⟩ he
    have bounds : ∀ e ∈ baseRecipe, e.1 < 8 ∧ e.2 < 8 := by decide +kernel
    obtain ⟨hu,hv⟩ := bounds _ he
    change avoid "x" (orderedEdge (baseLabel p u) (baseLabel p v)) = avoid 0 (u,v)
    unfold orderedEdge
    split <;> rw [Bool.eq_iff_iff] <;> simp [avoid, nonzero hu, nonzero hv, and_comm]
  rw [hf, ← base_recipe_encoding p _ (fun _ h => (List.mem_filter.mp h).1)]
  rfl

private theorem base_deleted_vertices (p : String) :
    ((baseVertices.filter (· != 0)).map (baseRelabel p)).Perm
      ((List.range (recursiveNames 0 p).length).filter (· != 0)) := by
  have h := (base_vertices p).filter (· != 0)
  rw [List.filter_map] at h
  convert h using 2
  apply List.filter_congr
  intro i _
  have he : baseRelabel p i = 0 ↔ i = 0 :=
    ⟨fun h' => baseRelabel_injective p (h'.trans (base_zero p).symm),
      fun h' => h' ▸ base_zero p⟩
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_def, bne_iff_ne, ne_eq, he]

/-- C4/C5 base construction: "Deleting x leaves a pentagon with a
triangular ear on each of two edges." The certificate uses the surviving
recursive indices, and its connected order starts at terminal one. -/
theorem base_recursive_outer_embedding (p : String) :
    ∃ order outer faces,
      outerEmbedding ((List.range (recursiveNames 0 p).length).filter (· != 0))
        (encodeEdges (recursiveNames 0 p)
          ((recursion 0 p).filter fun (u,v) => u != "x" && v != "x")) order outer faces ∧
      order.head? = some (1, 1) := by
  let f := baseRelabel p
  obtain ⟨⟨ho, hc, hf, hd, hr, he⟩, houter⟩ := mapped_outer_embedding f
    (baseRelabel_injective p) _ _ _ _ _ base_outer_deletion
  have hp := base_deleted_vertices p
  have hed : (baseNumberedEdges.filter (fun (u,v) => u != 0 && v != 0)).map (mapEdge f) =
      encodeEdges (recursiveNames 0 p)
        ((recursion 0 p).filter fun (u,v) => u != "x" && v != "x") := base_deleted_edges p
  refine ⟨baseDeletionOrder.map (mapPair f), baseExterior.map f, baseInnerFaces.map (List.map f),
    ⟨⟨ho.trans hp, ?_, hf, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rwa [← hed]
  · rwa [← hed]
  · exact List.all_eq_true.mpr (fun v hv => List.all_eq_true.mp hr _ (hp.symm.subset hv))
  · rwa [← hp.length_eq, ← hed]
  · exact List.all_eq_true.mpr (fun v hv => List.all_eq_true.mp houter _ (hp.symm.subset hv))
  · change some (baseRelabel p 1, baseRelabel p 1) = _
    rw [base_one]


/-- C4/C5 construction: "preserving both incident sectors at its terminals."
The base terminals have two distinct incoming darts in the recursive numbering,
and terminal one retains two after deleting the apex. -/
theorem base_recursive_terminal_darts (p : String) :
    let names := recursiveNames 0 p
    (∀ w ∈ ([0,1] : List Nat), ∃ s t, s ≠ t ∧
      (s,w) ∈ bidirected (encodeEdges names (recursion 0 p)) ∧
      (t,w) ∈ bidirected (encodeEdges names (recursion 0 p))) ∧
    ∃ s t, s ≠ t ∧
      (s,1) ∈ bidirected (encodeEdges names ((recursion 0 p).filter (avoid "x"))) ∧
      (t,1) ∈ bidirected (encodeEdges names ((recursion 0 p).filter (avoid "x"))) := by
  dsimp only
  have f := baseRelabel_injective p
  constructor
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simpa only [base_zero] using relabel_two_darts _ f _ _
        (List.Perm.of_eq (base_edges p)) (w := 0) (s := 2) (t := 5)
        (by decide) (by decide +kernel) (by decide +kernel)
    · simpa only [base_one] using relabel_two_darts _ f _ _
        (List.Perm.of_eq (base_edges p)) (w := 1) (s := 3) (t := 6)
        (by decide) (by decide +kernel) (by decide +kernel)
  · simpa only [base_one] using relabel_two_darts _ f _ _
      (List.Perm.of_eq (base_deleted_edges p)) (w := 1) (s := 3) (t := 6)
      (by decide) (by decide +kernel) (by decide +kernel)

end FractionalPlanar.Recursion
