import FractionalPlanar.Recursion.SegmentCertificate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Exact coordinates for the labelled prism base -/

namespace FractionalPlanar.Recursion.Prism

open Set

abbrev Vertex := Fin 8
abbrev Edge := Fin 11

/-- Labels x, a, then the first, second and third corners of each triangle.
The blueprint's coordinates are divided by three to normalize xa. -/
def xy (v : Vertex) : ℤ × ℤ :=
  ![(0,0),(6,0),(2,2),(4,2),(3,3),(2,8),(4,8),(3,6)] v

noncomputable def pos (v : Vertex) : Point := ((xy v).1 / 6, (xy v).2 / 6)

/-- The two triangles, both subdivided matching edges, and the intact matching edge. -/
def ends (e : Edge) : Vertex × Vertex :=
  ![(2,3),(3,4),(4,2),(5,6),(6,7),(7,5),(0,2),(0,5),(1,3),(1,6),(4,7)] e

def left (e : Edge) := (ends e).1
def right (e : Edge) := (ends e).2
private def det (i j k : Vertex) : ℤ := orient (xy i) (xy j) (xy k)

private theorem det_cast (i j k : Vertex) :
    (det i j k : ℝ) = 36 * orient (pos i) (pos j) (pos k) := by
  simp only [det, orient, pos, Int.cast_sub, Int.cast_mul]
  ring

private def rays (i j k : Vertex) : Prop :=
  det i j k ≠ 0 ∨ ((xy j).1 - (xy i).1) * ((xy k).1 - (xy i).1) < 0

private instance (i j k : Vertex) : Decidable (rays i j k) := by unfold rays; infer_instance
private def pairCheck (i j k l : Vertex) : Prop :=
  if i = k then rays i j l
  else if i = l then rays i j k
  else if j = k then rays j i l
  else if j = l then rays j i k
  else 0 < det i j k * det i j l ∨ 0 < det k l i * det k l j

private instance (i j k l : Vertex) : Decidable (pairCheck i j k l) := by
  unfold pairCheck
  infer_instance

private theorem nonzero {i j k : Vertex} (h : det i j k ≠ 0) :
    orient (pos i) (pos j) (pos k) ≠ 0 := by
  intro he
  have hd := det_cast i j k
  rw [he, mul_zero] at hd
  exact h (by exact_mod_cast hd)

private theorem separated {i j k l : Vertex} (h : 0 < det i j k * det i j l) :
    Disjoint (segment ℝ (pos i) (pos j)) (segment ℝ (pos k) (pos l)) := by
  apply disjoint_of_orient_sign
  have hh : 0 < (det i j k : ℝ) * (det i j l : ℝ) := by exact_mod_cast h
  rw [det_cast, det_cast] at hh
  nlinarith only [hh]

private theorem raysSound {i j k : Vertex} {p q r s : Point}
    (hp : BaseFrom p q (pos i) (pos j)) (hr : BaseFrom r s (pos i) (pos k))
    (h : rays i j k) : ProperBasePair p q r s := by
  rcases h with h | h
  · exact proper_of_shared_orient hp hr (nonzero h)
  have hs : ((pos j).1 - (pos i).1) * ((pos k).1 - (pos i).1) < 0 := by
    have hs' : (((xy j).1 : ℝ) - ((xy i).1 : ℝ)) *
        (((xy k).1 : ℝ) - ((xy i).1 : ℝ)) < 0 := by exact_mod_cast h
    unfold pos
    dsimp only
    nlinarith only [hs']
  refine Or.inr ⟨_, _, _, hp, hr, ?_, ?_, ?_⟩
  · intro he
    rw [he, sub_self, zero_mul] at hs
    exact (lt_irrefl _ hs)
  · intro he
    rw [he, sub_self, mul_zero] at hs
    exact (lt_irrefl _ hs)
  · rintro z ⟨hj, hk⟩
    rw [segment_eq_image] at hj hk
    obtain ⟨a, ha, rfl⟩ := hj
    obtain ⟨b, hb, he⟩ := hk
    have he' : (1-b)*(pos i).1 + b*(pos k).1 =
        (1-a)*(pos i).1 + a*(pos j).1 := congrArg Prod.fst he
    have ha' : a = 0 := by
      rcases eq_or_lt_of_le ha.1 with hzero | hpos
      · exact hzero.symm
      rcases mul_neg_iff.mp hs with ⟨hj, hk⟩ | ⟨hj, hk⟩
      · nlinarith only [he', mul_pos hpos hj, mul_nonpos_of_nonneg_of_nonpos hb.1 hk.le]
      · nlinarith only [he', mul_neg_of_pos_of_neg hpos hj, mul_nonneg hb.1 hk.le]
    simp [ha']
private theorem pairSound (i j k l : Vertex) (h : pairCheck i j k l) :
    ProperBasePair (pos i) (pos j) (pos k) (pos l) := by
  unfold pairCheck at h
  split at h
  · next he =>
    subst k
    exact raysSound (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h
  split at h
  · next he =>
    subst l
    exact raysSound (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h
  split at h
  · next he =>
    subst k
    exact raysSound (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h
  split at h
  · next he =>
    subst l
    exact raysSound (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h
  exact Or.inl (h.elim separated (fun h => (separated h).symm))

set_option maxRecDepth 4096 in
private theorem pairs :
    ∀ e f : Edge, e ≠ f → pairCheck (left e) (right e) (left f) (right f) := by decide

private theorem distinct : Function.Injective xy := by
  intro i j h
  have check : ∀ i j : Vertex, xy i = xy j → i = j := by decide
  exact check i j h

private theorem endpointLabels : ∀ e : Edge, left e ≠ right e := by decide

private theorem heights : ∀ v : Vertex, v ≠ 0 → v ≠ 1 → 0 < (xy v).2 := by decide

private def outside (l r v : Vertex) : Prop :=
  (xy v).1 < min (xy l).1 (xy r).1 ∨ max (xy l).1 (xy r).1 < (xy v).1

private instance (l r v : Vertex) : Decidable (outside l r v) := by unfold outside; infer_instance

private theorem foreign :
    ∀ e v, v ≠ left e → v ≠ right e →
      det (left e) (right e) v ≠ 0 ∨ outside (left e) (right e) v := by decide

private theorem outside_segment {l r v : Vertex} (h : outside l r v) :
    pos v ∉ segment ℝ (pos l) (pos r) := by
  intro hm
  rw [segment_eq_image] at hm
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := hm
  have hx : (1-t)*(pos l).1 + t*(pos r).1 = (pos v).1 := congrArg Prod.fst he
  rcases h with h | h
  · have hl : (pos v).1 < (pos l).1 := by
      have hh : ((xy v).1 : ℝ) < (xy l).1 := by exact_mod_cast (lt_min_iff.mp h).1
      change ((xy v).1 : ℝ)/6 < ((xy l).1 : ℝ)/6
      linarith
    have hr : (pos v).1 < (pos r).1 := by
      have hh : ((xy v).1 : ℝ) < (xy r).1 := by exact_mod_cast (lt_min_iff.mp h).2
      change ((xy v).1 : ℝ)/6 < ((xy r).1 : ℝ)/6
      linarith
    have hp := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht') (sub_pos.mpr hl).le)
      (mul_pos (lt_of_le_of_ne ht (by intro he'; subst t; linarith)) (sub_pos.mpr hr))
    nlinarith only [hp, hx]
  · have hl : (pos l).1 < (pos v).1 := by
      have hh : ((xy l).1 : ℝ) < (xy v).1 := by exact_mod_cast (max_lt_iff.mp h).1
      change ((xy l).1 : ℝ)/6 < ((xy v).1 : ℝ)/6
      linarith
    have hr : (pos r).1 < (pos v).1 := by
      have hh : ((xy r).1 : ℝ) < (xy v).1 := by exact_mod_cast (max_lt_iff.mp h).2
      change ((xy r).1 : ℝ)/6 < ((xy v).1 : ℝ)/6
      linarith
    have hp := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht') (sub_pos.mpr hl).le)
      (mul_pos (lt_of_le_of_ne ht (by intro he'; subst t; linarith)) (sub_pos.mpr hr))
    nlinarith only [hp, hx]

-- “Thus no edge interior meets another edge or a foreign vertex, and every
-- nonterminal is strictly above xa.” Coordinates normalize xa to the unit base.
theorem base_drawing :
    pos 0 = (0,0) ∧ pos 1 = (1,0) ∧ Function.Injective pos ∧
    (∀ v, v ≠ 0 → v ≠ 1 → 0 < (pos v).2) ∧
    (∀ e, pos (left e) ≠ pos (right e)) ∧
    (∀ e f, e ≠ f → ProperBasePair
      (pos (left e)) (pos (right e)) (pos (left f)) (pos (right f))) ∧
    (∀ e v, v ≠ left e → v ≠ right e → pos v ∉ segment ℝ (pos (left e)) (pos (right e))) := by
  have hinj : Function.Injective pos := by
    intro i j h
    apply distinct
    apply Prod.ext
    · have hh := congrArg Prod.fst h
      change ((xy i).1 : ℝ)/6 = ((xy j).1 : ℝ)/6 at hh
      have hraw : ((xy i).1 : ℝ) = ((xy j).1 : ℝ) := by linarith
      exact_mod_cast hraw
    · have hh := congrArg Prod.snd h
      change ((xy i).2 : ℝ)/6 = ((xy j).2 : ℝ)/6 at hh
      have hraw : ((xy i).2 : ℝ) = ((xy j).2 : ℝ) := by linarith
      exact_mod_cast hraw
  refine ⟨by norm_num [pos, xy], by norm_num [pos, xy], hinj, ?_,
    fun e h => endpointLabels e (hinj h), fun e f h => pairSound _ _ _ _ (pairs e f h), ?_⟩
  · intro v hx ha
    change 0 < ((xy v).2 : ℝ)/6
    have hh : 0 < ((xy v).2 : ℝ) := by exact_mod_cast heights v hx ha
    linarith
  · intro e v hl hr
    rcases foreign e v hl hr with h | h
    · exact fun hm => nonzero h (orient_zero_of_mem hm)
    · exact outside_segment h

end FractionalPlanar.Recursion.Prism
