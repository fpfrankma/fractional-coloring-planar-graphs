import FractionalPlanar.Recursion.AffineInsertion
import FractionalPlanar.Recursion.JoinCoordinates
import FractionalPlanar.Recursion.SkeletonCoordinates
import FractionalPlanar.Recursion.PrismCoordinates
import Mathlib.Tactic.FinCases

/-! # Insertion at the labelled recursive attachment bases -/

namespace FractionalPlanar.Recursion
open Set

-- “One K > 0 works for the finite vertex set. […] An affine map now fits
-- the patch to the requested triangle.”
theorem supported_insertion {V : Type*} [Fintype V] (pos : V → Point)
    (x a : V) (hinj : Function.Injective pos)
    (hx : pos x = (0,0)) (ha : pos a = (1,0))
    (hside : ∀ v, v ≠ x → v ≠ a → 0 < (pos v).2)
    {p q n : Point} {ε : ℝ} (harea : orient p q (thinApex p q n ε) ≠ 0) :
    ∃ f : Point → Point, Set.InjOn f upperHalfPlane ∧
      f (pos x) = p ∧ f (pos a) = q ∧ Function.Injective (f ∘ pos) ∧
      (∀ v, v ≠ x → v ≠ a → f (pos v) ∈ thinTriangle p q n ε) ∧
      (∀ u v, u ≠ v → f '' segment ℝ (pos u) (pos v) =
        segment ℝ (f (pos u)) (f (pos v))) ∧
      (∀ u v, (u ≠ x ∧ u ≠ a) → segment ℝ (f (pos u)) (f (pos v)) ⊆
        thinTriangle p q n ε) := by
  classical
  have hnonneg (v : V) : pos v ∈ upperHalfPlane := by
    change 0 ≤ (pos v).2
    by_cases h₁ : v = x
    · subst v; simp [hx]
    by_cases h₂ : v = a
    · subst v; simp [ha]
    exact (hside v h₁ h₂).le
  obtain ⟨K, hK, hpx, hpa, hinside⟩ :=
    project_finite_into_triangle Finset.univ pos hx ha (fun i _ => hside i)
  let g := intoTriangle p q (thinApex p q n ε)
  obtain ⟨hg, hgp, hgq, hseg, _, _, hclosed⟩ := affine_insertion harea
  have hinside' (v : V) (hvx : v ≠ x) (hva : v ≠ a) :
      project K (pos v) ∈ openTriangle := hinside v (Finset.mem_univ _) hvx hva
  have hgInj : Set.InjOn (g ∘ project K) upperHalfPlane :=
    fun _ hu _ hv h => project_injOn hK.le hu hv (hg h)
  refine ⟨g ∘ project K, hgInj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, hpx] using hgp
  · simpa only [Function.comp_apply, hpa] using hgq
  · intro u v h
    exact hinj (hgInj (hnonneg u) (hnonneg v) h)
  · intro v hvx hva
    exact hclosed _ _ (hinside' v hvx hva) (Or.inl (hinside' v hvx hva))
      (left_mem_segment ℝ _ _)
  · intro u v _
    calc
      _ = g '' (project K '' segment ℝ (pos u) (pos v)) := (Set.image_image ..).symm
      _ = _ := by
        rw [project_image_segment hK.le (hnonneg u) (hnonneg v)]
        exact hseg _ _
  · intro u v hu
    apply hclosed _ _ (hinside' u hu.1 hu.2)
    by_cases hvx : v = x
    · subst v; exact Or.inr (Or.inl hpx)
    by_cases hva : v = a
    · subst v; exact Or.inr (Or.inr hpa)
    exact Or.inl (hinside' v hvx hva)

/-- Global labels for a nested join. The old child terminals become x and z.
Only the child nonterminals are added as fresh labels. -/
abbrev JoinVertex {V : Type*} (x a : V) := Fin 4 ⊕ {v : V // v ≠ x ∧ v ≠ a}

def joinChild {V : Type*} [DecidableEq V] (x a v : V) : JoinVertex x a :=
  if hx : v = x then .inl 0 else if ha : v = a then .inl 3 else .inr ⟨v, hx, ha⟩

/-- The indirect spokes, in path order, using the checked skeleton's edge labels. -/
def indirectSpoke (i : Fin 4) : Skeleton.Edge := ![28,30,32,34] i

/-- In the outer join the D terminals x,t become the apex and the appropriate tip.
The remaining labels (including w,z from each D) are fresh in each copy. -/
abbrev LayerVertex (V : Type*) (x t : V) :=
  Skeleton.Vertex ⊕ (Fin 4 × {v : V // v ≠ x ∧ v ≠ t})

def layerTerminal (i : Fin 4) (second : Bool) : Skeleton.Vertex :=
  if second then Skeleton.right (indirectSpoke i) else Skeleton.left (indirectSpoke i)

def layerChild {V : Type*} [DecidableEq V] (x t : V) (i : Fin 4)
    (v : V) : LayerVertex V x t :=
  if hx : v = x then .inl (layerTerminal i false)
  else if ht : v = t then .inl (layerTerminal i true)
  else .inr (i, ⟨v, hx, ht⟩)

-- “The four indirect spokes serve as temporary attachment bases.”
theorem indirect_labels :
    (∀ i, Skeleton.attach (indirectSpoke i) = true ∧ layerTerminal i false = 17 ∧
      layerTerminal i true = (![5,1,12,16] : Fin 4 → Skeleton.Vertex) i) ∧
    Function.Injective (fun i => layerTerminal i true) := by
  have h : ∀ i j : Fin 4, layerTerminal i true = layerTerminal j true → i = j := by decide
  exact ⟨by decide, h⟩

-- “These disks can meet only at x.” The set-theoretic conclusion below
-- also applies when two bases have no common endpoints.
theorem fresh_disjoint {p q r s : Point} {A B : Set Point}
    (h : EndpointOnly p q r s A B) :
    Disjoint (A \ ({p,q} : Set Point)) B := by
  refine Set.disjoint_left.mpr fun u hu hv => ?_
  exact hu.2 (h ⟨hu.1, hv⟩).1

-- “All copies have disjoint interiors.” With the local insertion maps and
-- the checked reservations, the actual identified layer has injective coordinates.
theorem layer_injective {V : Type*} {x t : V}
    (P : Skeleton.Vertex → Point) (F : Fin 4 → V → Point) (T : Fin 4 → Set Point)
    (hP : Function.Injective P) (hF : ∀ i, Function.Injective (F i))
    (hx : ∀ i, F i x = P (layerTerminal i false))
    (ht : ∀ i, F i t = P (layerTerminal i true))
    (hmem : ∀ i v, v ≠ x → v ≠ t → F i v ∈ T i)
    (hclear : ∀ i v, v ≠ layerTerminal i false → v ≠ layerTerminal i true → P v ∉ T i)
    (hsep : ∀ i j, i ≠ j → EndpointOnly
      (P (layerTerminal i false)) (P (layerTerminal i true))
      (P (layerTerminal j false)) (P (layerTerminal j true)) (T i) (T j)) :
    Function.Injective (Sum.elim P (fun v : Fin 4 × {v : V // v ≠ x ∧ v ≠ t} =>
      F v.1 v.2) : LayerVertex V x t → Point) := by
  have fresh (i : Fin 4) (v : {v : V // v ≠ x ∧ v ≠ t}) :
      F i v ∉ ({P (layerTerminal i false), P (layerTerminal i true)} : Set Point) := by
    intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    exact h.elim (fun h => v.2.1 (hF i (h.trans (hx i).symm)))
      (fun h => v.2.2 (hF i (h.trans (ht i).symm)))
  have mixed (u : Skeleton.Vertex) (i : Fin 4) (v : {v : V // v ≠ x ∧ v ≠ t})
      (h : P u = F i v) : False := by
    have hu : P u ∈ T i := by rw [h]; exact hmem i v v.2.1 v.2.2
    apply hclear i u _ _ hu
    · intro he
      subst u
      exact fresh i v (by simp [← h])
    · intro he
      subst u
      exact fresh i v (by simp [← h])
  rintro (u | ⟨i,v⟩) (w | ⟨j,z⟩) h
  · exact congrArg Sum.inl (hP h)
  · exact (mixed u j z h).elim
  · exact (mixed w i v h.symm).elim
  · change F i v = F j z at h
    by_cases hij : i = j
    · subst j
      have hvz : v = z := Subtype.ext (hF i h)
      subst z
      rfl
    · have hi := hmem i v v.2.1 v.2.2
      have hj := hmem j z z.2.1 z.2.2
      exact (Set.disjoint_left.mp (fresh_disjoint (hsep i j hij)) ⟨hi, fresh i v⟩ (by rw [h]; exact hj)).elim

-- “For either this join […] erect a thin triangle on the temporary base.”
-- The child terminals of B_j are the labels x=0 and z=3 in the join.
theorem nested_join_reservations {V : Type*} [Fintype V] (P : V → Point) (x a : V)
    (hinj : Function.Injective P) (hx : P x = (0,0)) (ha : P a = (1,0))
    (hside : ∀ v, v ≠ x → v ≠ a → 0 < (P v).2) :
    ∃ f : Point → Point, ∃ T : Set Point,
      let F := f ∘ P
      F x = Join.pos 0 ∧ F a = Join.pos 3 ∧
      Function.Injective (Sum.elim Join.pos
        (fun v : {v : V // v ≠ x ∧ v ≠ a} => F v) : JoinVertex x a → Point) ∧
      (∀ v, v ≠ x → v ≠ a → 0 < (F v).2) ∧
      (∀ u v, u ≠ x → u ≠ a → ∀ e, e ≠ 3 →
        EndpointOnly (Join.pos 0) (Join.pos 3)
          (Join.pos (Join.left e)) (Join.pos (Join.right e))
          (segment ℝ (F u) (F v))
          (segment ℝ (Join.pos (Join.left e)) (Join.pos (Join.right e)))) ∧
      InjOn f upperHalfPlane ∧
      (∀ u v, u ≠ v → f '' segment ℝ (P u) (P v) = segment ℝ (F u) (F v)) ∧
      (∀ v, v ≠ x → v ≠ a → F v ∈ T) ∧
      (∀ i, i ≠ 0 → i ≠ 3 → Join.pos i ∉ T) ∧
      (∀ u v, u ≠ x → u ≠ a → segment ℝ (F u) (F v) ⊆ T) ∧
      (∀ e, e ≠ 3 → EndpointOnly (Join.pos 0) (Join.pos 3)
        (Join.pos (Join.left e)) (Join.pos (Join.right e))
        T (segment ℝ (Join.pos (Join.left e)) (Join.pos (Join.right e)))) := by
  have hpos : Function.Injective Join.pos := by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;>
      norm_num [Join.pos, Matrix.cons_val_zero, Matrix.cons_val_succ] at *
  obtain ⟨δ, hd, hδ⟩ := Join.attachment_triangle
  let ε := δ / 2
  obtain ⟨hsep, hclear, hstrict, harea⟩ := hδ ε (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
  let n := baseNormal (Join.pos 3) (Join.pos 0)
  have harea' : 0 < orient (Join.pos 3) (Join.pos 0)
      (thinApex (Join.pos 3) (Join.pos 0) n ε) := harea
  have hapex : thinApex (Join.pos 0) (Join.pos 3) n ε =
      thinApex (Join.pos 3) (Join.pos 0) n ε := by
    unfold thinApex
    rw [add_comm ((1 / 2 : ℝ) • Join.pos 0) ((1 / 2 : ℝ) • Join.pos 3)]
  have hd' : orient (Join.pos 0) (Join.pos 3)
      (thinApex (Join.pos 0) (Join.pos 3) n ε) ≠ 0 := by
    rw [hapex]
    intro h
    unfold orient at h harea'
    nlinarith only [h, harea']
  obtain ⟨f, hfinj, hfx, hfa, hf, hmem, himage, hclosed⟩ :=
    supported_insertion P x a hinj hx ha hside hd'
  have hT := thinTriangle_symm (Join.pos 0) (Join.pos 3) n ε
  rw [hT] at hmem hclosed
  let F := f ∘ P
  change F x = Join.pos 0 at hfx
  change F a = Join.pos 3 at hfa
  have mixed (i : Fin 4) (v : {v : V // v ≠ x ∧ v ≠ a})
      (h : Join.pos i = F v) : False := by
    by_cases hi : i = 0
    · subst i
      exact v.2.1 (hf (h.symm.trans hfx.symm))
    by_cases hi' : i = 3
    · subst i
      exact v.2.2 (hf (h.symm.trans hfa.symm))
    apply hclear i hi' hi
    rw [h]
    exact hmem v v.2.1 v.2.2
  have hkeep (e : Fin 5) (he : e ≠ 3) :
      EndpointOnly (Join.pos 0) (Join.pos 3) (Join.pos (Join.left e))
        (Join.pos (Join.right e)) (thinTriangle (Join.pos 3) (Join.pos 0) n ε)
        (segment ℝ (Join.pos (Join.left e)) (Join.pos (Join.right e))) := by
    intro z hz
    obtain ⟨hend, hseg⟩ := hsep e he hz
    change z ∈ ({Join.pos 3, Join.pos 0} : Set Point) at hend
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using hend, hseg⟩
  refine ⟨f, thinTriangle (Join.pos 3) (Join.pos 0) n ε, hfx, hfa, ?_, ?_, ?_,
    hfinj, himage, hmem, fun i hi hj => hclear i hj hi,
    fun u v hu hv => hclosed u v ⟨hu,hv⟩, hkeep⟩
  · rintro (i | u) (j | v) h
    · exact congrArg Sum.inl (hpos h)
    · exact (mixed i v h).elim
    · exact (mixed j u h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (hf h))
  · intro v hvx hva
    exact hstrict _ (hmem v hvx hva)
      (fun h => hva (hf (h.trans hfa.symm))) (fun h => hvx (hf (h.trans hfx.symm)))
  · intro u v hux hua e he z hz
    exact hkeep e he ⟨hclosed u v ⟨hux, hua⟩ hz.1, hz.2⟩

-- “For either this join […] erect a thin triangle on the temporary base.”
theorem nested_join_insertion {V : Type*} [Fintype V] (P : V → Point) (x a : V)
    (hinj : Function.Injective P) (hx : P x = (0,0)) (ha : P a = (1,0))
    (hside : ∀ v, v ≠ x → v ≠ a → 0 < (P v).2) :
    ∃ F : V → Point,
      F x = Join.pos 0 ∧ F a = Join.pos 3 ∧
      Function.Injective (Sum.elim Join.pos
        (fun v : {v : V // v ≠ x ∧ v ≠ a} => F v) : JoinVertex x a → Point) ∧
      (∀ v, v ≠ x → v ≠ a → 0 < (F v).2) ∧
      (∀ u v, u ≠ x → u ≠ a → ∀ e, e ≠ 3 →
        EndpointOnly (Join.pos 0) (Join.pos 3)
          (Join.pos (Join.left e)) (Join.pos (Join.right e))
          (segment ℝ (F u) (F v))
          (segment ℝ (Join.pos (Join.left e)) (Join.pos (Join.right e)))) := by
  obtain ⟨f, _, hfx, hfa, hfi, hfside, hsep, _⟩ :=
    nested_join_reservations P x a hinj hx ha hside
  exact ⟨f ∘ P, hfx, hfa, hfi, hfside, hsep⟩

-- “For D_j […] use xz as the temporary base for B_j.” At depth zero the
-- inserted copy is the labelled prism drawing, with x and a identified with x and z.
theorem prism_nested_join :
    ∃ F : Prism.Vertex → Point, F 0 = Join.pos 0 ∧ F 1 = Join.pos 3 ∧
      Function.Injective (Sum.elim Join.pos
        (fun v : {v : Prism.Vertex // v ≠ 0 ∧ v ≠ 1} => F v) :
          JoinVertex (0 : Prism.Vertex) 1 → Point) ∧
      (∀ v, v ≠ 0 → v ≠ 1 → 0 < (F v).2) ∧
      (∀ d : Prism.Edge, ∀ e : Fin 5, e ≠ 3 →
        EndpointOnly (Join.pos 0) (Join.pos 3)
          (Join.pos (Join.left e)) (Join.pos (Join.right e))
          (segment ℝ (F (Prism.left d)) (F (Prism.right d)))
          (segment ℝ (Join.pos (Join.left e)) (Join.pos (Join.right e)))) := by
  obtain ⟨hx, ha, hf, hs, _⟩ := Prism.base_drawing
  obtain ⟨F, hfx, hfa, hinj, hside, hseg⟩ := nested_join_insertion Prism.pos 0 1 hf hx ha hs
  refine ⟨F, hfx, hfa, hinj, hside, ?_⟩
  have hcase : ∀ d : Prism.Edge, (Prism.left d ≠ 0 ∧ Prism.left d ≠ 1) ∨
      (Prism.right d ≠ 0 ∧ Prism.right d ≠ 1) := by decide
  intro d e he
  rcases hcase d with hl | hr
  · exact hseg _ _ hl.1 hl.2 e he
  · rw [segment_symm ℝ (F (Prism.left d)) (F (Prism.right d))]
    exact hseg _ _ hr.1 hr.2 e he

end FractionalPlanar.Recursion
