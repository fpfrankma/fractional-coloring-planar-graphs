import FractionalPlanar.Recursion.FinitePlacement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Coordinates of the join used for `D_j` -/

namespace FractionalPlanar.Recursion
namespace Join

open Set

/-- The labels are x, t, w, z in that order. -/
noncomputable def pos : Fin 4 → Point :=
  ![(0, 0), (1, 0), (1 / 2, 1), (1 / 2, 2)]

/-- Trace x-w-t-z-x and then take the diagonal w-z.
The fourth edge is temporary and is the only attachment base. -/
def left : Fin 5 → Fin 4 := ![0, 2, 1, 3, 2]
def right : Fin 5 → Fin 4 := ![2, 1, 3, 0, 3]
def attach (e : Fin 5) : Bool := decide (e = 3)

private theorem point_eq {p q : Point} (hx : p.1 = q.1) (hy : p.2 = q.2) : p = q :=
  Prod.ext hx hy

private theorem coords {p q u : Point} (h : u ∈ segment ℝ p q) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      u.1 = (1 - s) * p.1 + s * q.1 ∧
      u.2 = (1 - s) * p.2 + s * q.2 := by
  rw [segment_eq_image] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs, rfl, rfl⟩

private theorem vertex_clear (e : Fin 5) (v : Fin 4)
    (hl : v ≠ left e) (hr : v ≠ right e) :
    pos v ∉ segment ℝ (pos (left e)) (pos (right e)) := by
  intro h
  obtain ⟨s, ⟨hs₀, hs₁⟩, hx, hy⟩ := coords h
  fin_cases e <;> fin_cases v <;>
    norm_num [left, right, pos, Matrix.cons_val_zero, Matrix.cons_val_succ] at * <;>
    linarith

private theorem bases_distinct (e : Fin 5) :
    pos (left e) ≠ pos (right e) := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases e <;>
    first
    | norm_num [left, right, pos, Matrix.cons_val_zero, Matrix.cons_val_succ] at hx
      done
    | norm_num [left, right, pos, Matrix.cons_val_zero, Matrix.cons_val_succ] at hy

private theorem meet_disjoint {p q r s : Point}
    (h : ∀ u ∈ segment ℝ p q, u ∈ segment ℝ r s → False) :
    ProperBasePair p q r s :=
  Or.inl (Set.disjoint_left.mpr (by
    intro u hu hv
    exact h u hu hv))

private theorem meet_shared {p q r s x y z : Point}
    (hp : BaseFrom p q x y) (hr : BaseFrom r s x z) (hy : y ≠ x) (hz : z ≠ x)
    (h : ∀ u ∈ segment ℝ p q, u ∈ segment ℝ r s → u = x) :
    ProperBasePair p q r s := by
  refine Or.inr ⟨x, y, z, hp, hr, hy, hz, ?_⟩
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro u hu <;> apply h u
  all_goals first | exact hu.1 | exact hu.2 | rw [segment_symm]; exact hu.1 |
    rw [segment_symm]; exact hu.2

private theorem side (e : Fin 5) (he : attach e = true) :
    0 ≤ (pos (left e)).2 ∧ 0 ≤ (pos (right e)).2 ∧
      0 < (pos (left e)).2 + (pos (right e)).2 := by
  fin_cases e <;> norm_num [attach, left, right, pos, Matrix.cons_val_zero,
    Matrix.cons_val_succ] at *

private theorem pair (e f : Fin 5) (hef : e ≠ f) :
    ProperBasePair (pos (left e)) (pos (right e)) (pos (left f)) (pos (right f)) := by
  have he := bases_distinct e
  have hf := bases_distinct f
  fin_cases e <;> fin_cases f
  all_goals
    first
    | contradiction
    | apply meet_disjoint
      intro u hu hv
      obtain ⟨a, ⟨ha₀, ha₁⟩, hx, hy⟩ := coords hu
      obtain ⟨b, ⟨hb₀, hb₁⟩, hx', hy'⟩ := coords hv
      norm_num [left, right, pos, Matrix.cons_val_zero, Matrix.cons_val_succ] at hx hy hx' hy'
      linarith only [ha₀, ha₁, hb₀, hb₁, hx, hy, hx', hy']
    | refine meet_shared (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Ne.symm he) (Ne.symm hf) ?_
    | refine meet_shared (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Ne.symm he) hf ?_
    | refine meet_shared (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) he (Ne.symm hf) ?_
    | refine meet_shared (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) he hf ?_
  all_goals
    intro u hu hv
    obtain ⟨a, ⟨ha₀, ha₁⟩, hx, hy⟩ := coords hu
    obtain ⟨b, ⟨hb₀, hb₁⟩, hx', hy'⟩ := coords hv
    apply point_eq <;>
      norm_num [left, right, pos, Matrix.cons_val_zero, Matrix.cons_val_succ] at * <;>
      linarith

-- “For D_j, take x=(0,0), t=(1,0), w=(1/2,1), z=(1/2,2). […]
-- Draw xw and triangle twz, and use xz as the temporary base for B_j.”
theorem placement_hypotheses :
    (∀ e, pos (left e) ≠ pos (right e)) ∧
    (∀ e f, e ≠ f →
      ProperBasePair (pos (left e)) (pos (right e)) (pos (left f)) (pos (right f))) ∧
    (∀ e v, v ≠ left e → v ≠ right e →
      pos v ∉ segment ℝ (pos (left e)) (pos (right e))) ∧
    (∀ e, attach e = true →
      0 ≤ (pos (left e)).2 ∧ 0 ≤ (pos (right e)).2 ∧
      0 < (pos (left e)).2 + (pos (right e)).2) :=
  ⟨bases_distinct, pair, vertex_clear, side⟩

-- “Finiteness therefore permits a single positive width small enough that the attachment
-- triangles meet the remaining drawing […] only at intended terminals.”
theorem attachment_triangle :
    let p := pos (left 3)
    let q := pos (right 3)
    let n := baseNormal p q
    let T := fun ε => thinTriangle p q n ε
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      (∀ e, e ≠ 3 → EndpointOnly p q (pos (left e)) (pos (right e))
        (T ε) (segment ℝ (pos (left e)) (pos (right e)))) ∧
      (∀ v, v ≠ left 3 → v ≠ right 3 → pos v ∉ T ε) ∧
      (∀ u ∈ T ε, u ≠ p → u ≠ q → 0 < u.2) ∧
      (let a := thinApex p q n ε
       0 < (q.1 - p.1) * (a.2 - p.2) - (q.2 - p.2) * (a.1 - p.1)) := by
  obtain ⟨δ, hδ, h⟩ :=
    finite_thinTriangle_placement pos left right attach bases_distinct pair vertex_clear side
  refine ⟨δ, hδ, fun ε hε hbound => ?_⟩
  obtain ⟨hpair, hv, hkeep, hside, harea⟩ := h ε hε hbound
  have h3 : attach 3 = true := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    have he' : attach e = false := by simp [attach, he]
    have sep := hpair 3 e (Ne.symm he)
    rw [hkeep e he'] at sep
    simpa only [h3, ite_true] using sep
  · simpa only [h3, ite_true] using hv 3
  · simpa only [h3, ite_true] using hside 3 h3
  · simpa only [h3, ite_true] using harea 3 h3

end Join
end FractionalPlanar.Recursion
