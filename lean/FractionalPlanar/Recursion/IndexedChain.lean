import FractionalPlanar.Recursion.SimpleChain
import FractionalPlanar.Recursion.BendSector

/-! # Indexed view of polygonal chains

A vertex list `L` is read as the function `i ↦ L.getD i 0`, and its trace is
the union of the segments between consecutive entries. A simple chain satisfies
three index conditions: consecutive vertices are distinct, adjacent segments
meet only in their common vertex, and nonadjacent segments are disjoint. These
conditions are all the side construction (blueprint block C) uses, and they are
stated for an arbitrary `Q : ℕ → ℝ × ℝ` with `m` segments, so that the two
radial arms of an edge can be appended as segments `0` and `m - 1`. -/

namespace FractionalPlanar.Recursion
open Set

/-- The `i`-th segment of the indexed chain `Q`. -/
def chainSeg (Q : ℕ → ℝ × ℝ) (i : ℕ) : Set (ℝ × ℝ) := segment ℝ (Q i) (Q (i + 1))

/-- The indexed chain `Q` with `m` segments is simple. -/
structure IsSimpleIndexed (Q : ℕ → ℝ × ℝ) (m : ℕ) : Prop where
  ne : ∀ i, i < m → Q i ≠ Q (i + 1)
  adj : ∀ i, i + 1 < m → chainSeg Q i ∩ chainSeg Q (i + 1) ⊆ {Q (i + 1)}
  nonadj : ∀ i j, i + 1 < j → j < m → Disjoint (chainSeg Q i) (chainSeg Q j)

/-- The trace of a vertex list is the union of its indexed segments. -/
theorem chainSet_eq_biUnion (L : List (ℝ × ℝ)) :
    chainSet L = ⋃ i, ⋃ (_ : i < L.length - 1), chainSeg (fun j => L.getD j 0) i := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y rest' =>
      rw [chainSet_cons_cons, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [biUnion_lt_succ']
      rfl

theorem chainSeg_subset_chainSet (L : List (ℝ × ℝ)) {i : ℕ} (hi : i < L.length - 1) :
    chainSeg (fun j => L.getD j 0) i ⊆ chainSet L := by
  rw [chainSet_eq_biUnion]
  exact subset_iUnion₂ (s := fun i (_ : i < L.length - 1) => chainSeg (fun j => L.getD j 0) i) i hi

/-- The head of a simple chain is not on the rest of the chain. -/
theorem SimpleChain.head_notMem {x y : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (h : SimpleChain (x :: y :: rest)) : x ∉ chainSet (y :: rest) := by
  obtain ⟨hxy, -, hmeet⟩ := h
  intro hx
  exact hxy (hmeet ⟨left_mem_segment ℝ x y, hx⟩)

/-- A simple vertex list is a simple indexed chain. -/
theorem SimpleChain.isSimpleIndexed : ∀ (L : List (ℝ × ℝ)), SimpleChain L →
    IsSimpleIndexed (fun j => L.getD j 0) (L.length - 1)
  | [], _ => ⟨fun i hi => by simp at hi, fun i hi => by simp at hi, fun i j hij hj => by simp at hj⟩
  | [_], _ => ⟨fun i hi => by simp at hi, fun i hi => by simp at hi, fun i j hij hj => by simp at hj⟩
  | x :: y :: rest, h => by
    obtain ⟨hxy, h', hmeet⟩ := h
    have ih := SimpleChain.isSimpleIndexed (y :: rest) h'
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have segSucc (i : ℕ) :
        chainSeg (fun j => (x :: y :: rest).getD j 0) (i + 1) =
          chainSeg (fun j => (y :: rest).getD j 0) i := by
      simp [chainSeg, List.getD_cons_succ]
    have seg0 : chainSeg (fun j => (x :: y :: rest).getD j 0) 0 = segment ℝ x y := by
      simp [chainSeg]
    have tailSub {k : ℕ} (hk : k < rest.length) :
        chainSeg (fun j => (y :: rest).getD j 0) k ⊆ chainSet (y :: rest) :=
      chainSeg_subset_chainSet (y :: rest) (by simpa using hk)
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
    · cases i with
      | zero => simpa using hxy
      | succ i =>
        have := ih.ne i (by omega)
        simpa [List.getD_cons_succ] using this
    · cases i with
      | zero =>
        rw [seg0, segSucc]
        intro z hz
        have := hmeet ⟨hz.1, tailSub (by omega) hz.2⟩
        simpa using this
      | succ i =>
        rw [segSucc, segSucc]
        have := ih.adj i (by omega)
        simpa [List.getD_cons_succ] using this
    · cases i with
      | zero =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [seg0, segSucc, disjoint_left]
        intro z hz hz'
        have hzy : z = y := hmeet ⟨hz, tailSub (by omega) hz'⟩
        rw [hzy] at hz'
        -- `y` is the first vertex of the tail and lies on a later segment
        have y0 : y ∈ chainSeg (fun j => (y :: rest).getD j 0) 0 := by
          simpa [chainSeg] using left_mem_segment ℝ y ((y :: rest).getD 1 0)
        rcases Nat.lt_or_ge 1 j' with h1 | h1
        · exact (disjoint_left.mp (ih.nonadj 0 j' (by omega) (by omega))) y0 hz'
        · have hj1 : j' = 1 := by omega
          subst hj1
          have := ih.adj 0 (by omega) ⟨y0, hz'⟩
          exact ih.ne 0 (by omega) (by simpa using this)
      | succ i =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [segSucc, segSucc]
        exact ih.nonadj i j' (by omega) (by omega)

namespace IsSimpleIndexed

variable {Q : ℕ → ℝ × ℝ} {m : ℕ} (h : IsSimpleIndexed Q m)
include h

/-- A vertex lies on no segment other than the two it bounds. -/
theorem vertex_notMem_seg {i j : ℕ} (hi : i < m) (hj : j ≤ m) (h1 : i + 1 ≠ j) (h2 : i ≠ j) :
    Q j ∉ chainSeg Q i := by
  intro hmem
  rcases Nat.lt_or_ge i j with hij | hij
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hr : Q (j' + 1) ∈ chainSeg Q j' := right_mem_segment ℝ _ _
    rcases Nat.lt_or_ge (i + 1) j' with hlt | hge
    · exact disjoint_left.mp (h.nonadj i j' hlt (by omega)) hmem hr
    · have : i + 1 = j' := by omega
      subst this
      have := h.adj i (by omega) ⟨hmem, hr⟩
      exact h.ne (i + 1) (by omega) (mem_singleton_iff.mp this).symm
  · have hl : Q j ∈ chainSeg Q j := left_mem_segment ℝ _ _
    rcases Nat.lt_or_ge (j + 1) i with hlt | hge
    · exact disjoint_left.mp (h.nonadj j i hlt hi) hl hmem
    · have : i = j + 1 := by omega
      subst this
      have := h.adj j hi ⟨hl, hmem⟩
      exact h.ne j (by omega) (by simpa using this)

/-- An interior point of a segment lies on no other segment. -/
theorem interior_notMem_seg {i j : ℕ} (hi : i < m) (hj : j < m) (hij : j ≠ i) {z : ℝ × ℝ}
    (hz : z ∈ openSegment ℝ (Q i) (Q (i + 1))) : z ∉ chainSeg Q j := by
  intro hmem
  have hz' : z ∈ chainSeg Q i := openSegment_subset_segment ℝ _ _ hz
  rcases Nat.lt_or_ge i j with hlt | hge
  · rcases Nat.lt_or_ge (i + 1) j with hlt' | hge'
    · exact disjoint_left.mp (h.nonadj i j hlt' hj) hz' hmem
    · have : j = i + 1 := by omega
      subst this
      have := h.adj i hj ⟨hz', hmem⟩
      have e : z = Q (i + 1) := by simpa using this
      subst e
      exact h.ne i hi ((right_mem_openSegment_iff).1 hz)
  · rcases Nat.lt_or_ge (j + 1) i with hlt' | hge'
    · exact disjoint_left.mp (h.nonadj j i hlt' hi) hmem hz'
    · have : i = j + 1 := by omega
      subst this
      have := h.adj j hi ⟨hmem, hz'⟩
      have e : z = Q (j + 1) := by simpa using this
      subst e
      exact h.ne (j + 1) hi ((left_mem_openSegment_iff).1 hz)

/-- No fold-back at an interior bend: the incoming and outgoing directions are
not opposite. -/
theorem nofold {j : ℕ} (hj0 : 1 ≤ j) (hj : j < m) :
    cross (Q j - Q (j - 1)) (Q (j + 1) - Q j) ≠ 0 ∨
      0 < dot (Q j - Q (j - 1)) (Q (j + 1) - Q j) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hdot⟩ := hcon
  set u := Q j - Q (j - 1) with hu
  set w := Q (j + 1) - Q j with hw
  have ej : j - 1 + 1 = j := by omega
  have une : u ≠ 0 := by
    have := h.ne (j - 1) (by omega)
    rw [ej] at this
    exact sub_ne_zero.mpr this.symm
  have wne : w ≠ 0 := sub_ne_zero.mpr (h.ne j hj).symm
  obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero une h0
  have cne : c ≠ 0 := by
    rintro rfl
    simp at hc
    exact wne hc
  have cneg : c < 0 := by
    rw [hc, dot_smul_self] at hdot
    have hp := sq_sum_pos une
    rcases lt_or_gt_of_ne cne with hneg | hpos
    · exact hneg
    · exact absurd hdot (not_le.mpr (mul_pos hpos hp))
  -- a point a little along the outgoing segment is also on the incoming one
  have cpos : 0 < -c := neg_pos.mpr cneg
  set s : ℝ := min 1 (1 / (-c)) / 2 with hs
  have spos : 0 < s := by positivity
  have s1 : s ≤ 1 / 2 := by
    have := min_le_left 1 (1 / (-c))
    rw [hs]
    linarith
  have sc : s * (-c) ≤ 1 / 2 := by
    have hmin : min 1 (1 / (-c)) ≤ 1 / (-c) := min_le_right _ _
    have : min 1 (1 / (-c)) * (-c) ≤ 1 := by
      calc min 1 (1 / (-c)) * (-c) ≤ 1 / (-c) * (-c) := by gcongr
        _ = 1 := by field_simp
    rw [hs]
    linarith
  set z := Q j + s • w with hz
  have z_out : z ∈ chainSeg Q j :=
    (mem_segment_right_iff _ _ _).2 ⟨s, spos.le, by linarith, rfl⟩
  have z_in : z ∈ chainSeg Q (j - 1) := by
    unfold chainSeg
    rw [ej, mem_segment_left_iff]
    refine ⟨s * (-c), by positivity, by linarith, ?_⟩
    rw [hz, hc, smul_smul]
    simp only [mul_neg, neg_smul, sub_neg_eq_add]
    rfl
  have hadj := h.adj (j - 1) (by omega)
  rw [ej] at hadj
  have hzj : z = Q j := by simpa using hadj ⟨z_in, z_out⟩
  have : s • w = 0 := by
    have := congrArg (fun p => p - Q j) hzj
    simpa [hz] using this
  rcases smul_eq_zero.mp this with h' | h'
  · exact spos.ne' h'
  · exact wne h'

end IsSimpleIndexed

end FractionalPlanar.Recursion
