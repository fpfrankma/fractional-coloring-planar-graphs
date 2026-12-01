import FractionalPlanar.Recursion.SegmentCertificate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

/-! # The construction's labelled convex skeleton -/

namespace FractionalPlanar.Recursion.Skeleton

abbrev Vertex := Fin 18
abbrev Edge := Fin 35

/-- Boundary order starts at a (0), goes backwards along the b path with
ear tips interleaved to b (8), crosses to c (9), then goes forwards along
the c path to a. The apex x has label 17. -/
def xy (v : Vertex) : ℤ × ℤ :=
  if v = 17 then (-300, 0) else ((v.val : ℤ)^2, v.val)

/-- The construction's parabola and apex with M = 300 > 16², swapping the coordinate
axes so that the parent terminal line has height zero. -/
noncomputable def pos (v : Vertex) : Point := ((xy v).1, (xy v).2)

/-- 17 boundary edges, eight path edges, ba and ca, then the eight spokes
in order along the b and c paths from their initial vertices. -/
def ends : Edge → Vertex × Vertex :=
  ![(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),
    (9,10),(10,11),(11,12),(12,13),(13,14),(14,15),(15,16),(16,0),
    (8,6),(6,4),(4,2),(2,0),(9,11),(11,13),(13,15),(15,0),
    (8,0),(9,0),
    (17,7),(17,5),(17,3),(17,1),(17,10),(17,12),(17,14),(17,16)]

def left (e : Edge) := (ends e).1
def right (e : Edge) := (ends e).2
def attach (e : Edge) : Bool := decide (e = 28 ∨ e = 30 ∨ e = 32 ∨ e = 34)

private def det (i j k : Vertex) : ℤ := orient (xy i) (xy j) (xy k)

private theorem det_cast (i j k : Vertex) :
    (det i j k : ℝ) = orient (pos i) (pos j) (pos k) := by
  simp only [det, orient, pos, Int.cast_sub, Int.cast_mul]

private def pairCheck (i j k l : Vertex) : Prop :=
  if i = k then det i j l ≠ 0
  else if i = l then det i j k ≠ 0
  else if j = k then det j i l ≠ 0
  else if j = l then det j i k ≠ 0
  else 0 < det i j k * det i j l ∨ 0 < det k l i * det k l j

private instance (i j k l : Vertex) : Decidable (pairCheck i j k l) := by
  unfold pairCheck
  infer_instance

private theorem nonzero {i j k : Vertex} (h : det i j k ≠ 0) :
    orient (pos i) (pos j) (pos k) ≠ 0 := by
  rw [← det_cast]
  exact_mod_cast h

private theorem separated {i j k l : Vertex} (h : 0 < det i j k * det i j l) :
    Disjoint (segment ℝ (pos i) (pos j)) (segment ℝ (pos k) (pos l)) := by
  apply disjoint_of_orient_sign
  rw [← det_cast, ← det_cast]
  exact_mod_cast h

private theorem pairSound (i j k l : Vertex) (h : pairCheck i j k l) :
    ProperBasePair (pos i) (pos j) (pos k) (pos l) := by
  unfold pairCheck at h
  split at h
  · next he =>
    subst k
    exact proper_of_shared_orient (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (nonzero h)
  split at h
  · next he =>
    subst l
    exact proper_of_shared_orient (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (nonzero h)
  split at h
  · next he =>
    subst k
    exact proper_of_shared_orient (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (nonzero h)
  split at h
  · next he =>
    subst l
    exact proper_of_shared_orient (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (nonzero h)
  exact Or.inl (h.elim separated (fun h => (separated h).symm))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem pairs :
    ∀ e f : Edge, e ≠ f → pairCheck (left e) (right e) (left f) (right f) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem vertices :
    ∀ (e : Edge) (v : Vertex), v ≠ left e → v ≠ right e → det (left e) (right e) v ≠ 0 := by decide

private theorem xsDistinct : ∀ i j : Vertex, i ≠ j → (xy i).1 ≠ (xy j).1 := by decide

private theorem labelsDistinct : ∀ e : Edge, left e ≠ right e := by decide

private theorem heights :
    ∀ v : Vertex, v ≠ 0 → v ≠ 17 → 0 < (xy v).2 := by decide

private theorem attachHeights : ∀ e : Edge, attach e = true →
    0 ≤ (xy (left e)).2 ∧ 0 ≤ (xy (right e)).2 ∧
    0 < (xy (left e)).2 + (xy (right e)).2 := by decide

-- “The four indirect spokes serve as temporary attachment bases.”
-- “The line X=0 supports xa, with every other skeleton vertex strictly to its right.”
-- “No two chords have alternating ends. This proves disjointness of edge interiors,
-- and strict convexity excludes foreign vertices on chords.”
theorem placement_hypotheses :
    pos 0 = (0, 0) ∧ pos 17 = (-300, 0) ∧ Function.Injective pos ∧
    (∀ v, v ≠ 0 → v ≠ 17 → 0 < (pos v).2) ∧
    (∀ e, pos (left e) ≠ pos (right e)) ∧
    (∀ e f, e ≠ f →
      ProperBasePair (pos (left e)) (pos (right e)) (pos (left f)) (pos (right f))) ∧
    (∀ e v, v ≠ left e → v ≠ right e →
      pos v ∉ segment ℝ (pos (left e)) (pos (right e))) ∧
    (∀ e, attach e = true →
      0 ≤ (pos (left e)).2 ∧ 0 ≤ (pos (right e)).2 ∧
      0 < (pos (left e)).2 + (pos (right e)).2) := by
  have hinj : Function.Injective pos := by
    intro i j h
    by_contra hn
    apply xsDistinct i j hn
    have hh := congrArg Prod.fst h
    change ((xy i).1 : ℝ) = ((xy j).1 : ℝ) at hh
    exact_mod_cast hh
  refine ⟨by norm_num [pos, xy], by norm_num [pos, xy], hinj, ?_, fun e h => labelsDistinct e (hinj h), ?_, ?_, ?_⟩
  · intro v h₀ hx
    change 0 < ((xy v).2 : ℝ)
    exact_mod_cast heights v h₀ hx
  · intro e f h
    exact pairSound _ _ _ _ (pairs e f h)
  · intro e v hl hr h
    exact nonzero (vertices e v hl hr) (orient_zero_of_mem h)
  · intro e h
    obtain ⟨hl, hr, hs⟩ := attachHeights e h
    change 0 ≤ ((xy (left e)).2 : ℝ) ∧ 0 ≤ ((xy (right e)).2 : ℝ) ∧
      0 < ((xy (left e)).2 : ℝ) + ((xy (right e)).2 : ℝ)
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr, by exact_mod_cast hs⟩

-- “Finiteness therefore permits a single positive width small enough that the attachment
-- triangles meet the remaining drawing, and each other, only at intended terminals.”
theorem attachment_triangles :
    let p := fun e => pos (left e)
    let q := fun e => pos (right e)
    let n := fun e => if attach e then baseNormal (p e) (q e) else 0
    let T := fun ε e => thinTriangle (p e) (q e) (n e) ε
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      (∀ e f, e ≠ f → EndpointOnly (p e) (q e) (p f) (q f) (T ε e) (T ε f)) ∧
      (∀ e v, v ≠ left e → v ≠ right e → pos v ∉ T ε e) ∧
      (∀ e, attach e = false → T ε e = segment ℝ (p e) (q e)) ∧
      (∀ e, attach e = true → ∀ z ∈ T ε e, z ≠ p e → z ≠ q e → 0 < z.2) ∧
      (∀ e, attach e = true → 0 < orient (p e) (q e) (thinApex (p e) (q e) (n e) ε)) := by
  obtain ⟨_, _, _, _, hbase, hpair, hv, hside⟩ := placement_hypotheses
  exact finite_thinTriangle_placement pos left right attach hbase hpair hv hside

end FractionalPlanar.Recursion.Skeleton
