import FractionalPlanar.Recursion.PolygonalChain
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Order.Compact

/-! # Simple polygonal chains and chain simplification

Blueprint A1 (`SimpleChain` and `simplify_chain`): every polygonal chain
contains a simple polygonal chain with the same endpoints. The recursion
shortcuts the first segment at the point of the remaining chain nearest to the
start, then simplifies the remaining chain from that point. -/

namespace FractionalPlanar.Recursion
open Set

/-- A polygonal chain is simple when consecutive vertices are distinct and each
segment meets the rest of the chain after it only at its own end vertex. -/
def SimpleChain : List (ℝ × ℝ) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≠ y ∧ SimpleChain (y :: rest) ∧ segment ℝ x y ∩ chainSet (y :: rest) ⊆ {y}

theorem isCompact_segment' (x y : ℝ × ℝ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem chainSet_isCompact : ∀ L : List (ℝ × ℝ), IsCompact (chainSet L)
  | [] => isCompact_empty
  | [_] => isCompact_empty
  | x :: y :: rest => (isCompact_segment' x y).union (chainSet_isCompact (y :: rest))

theorem chainSet_tail_subset (m : ℝ × ℝ) (L : List (ℝ × ℝ)) : chainSet L ⊆ chainSet (m :: L) := by
  cases L with
  | nil => simp
  | cons y rest => exact subset_union_right

theorem chainSet_append_right (M N : List (ℝ × ℝ)) : chainSet N ⊆ chainSet (M ++ N) := by
  induction M with
  | nil => simp
  | cons m M ih => exact ih.trans (chainSet_tail_subset m (M ++ N))

/-- A chain point lies on some segment of the chain. -/
theorem mem_chainSet_split {L : List (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ chainSet L) :
    ∃ (M₁ M₂ : List (ℝ × ℝ)) (p q : ℝ × ℝ), L = M₁ ++ p :: q :: M₂ ∧ z ∈ segment ℝ p q := by
  induction L with
  | nil => simp at hz
  | cons x rest ih =>
    cases rest with
    | nil => simp at hz
    | cons y rest' =>
      rw [chainSet_cons_cons] at hz
      rcases hz with h | h
      · exact ⟨[], rest', x, y, rfl, h⟩
      · obtain ⟨M₁, M₂, p, q, eq, hpq⟩ := ih h
        exact ⟨x :: M₁, M₂, p, q, by rw [eq]; rfl, hpq⟩

/-- On the segment from `x` to `z`, the only point at least as far from `x` as
`z` is `z` itself. -/
theorem eq_of_mem_segment_of_dist_ge {x z w : ℝ × ℝ} (hw : w ∈ segment ℝ x z)
    (h : dist z x ≤ dist w x) : w = z := by
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hw
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs0, dist_comm x z] at h
  by_cases hz : dist z x = 0
  · rw [dist_eq_zero] at hz
    subst hz
    exact AffineMap.lineMap_same_apply _ _
  · have hpos : 0 < dist z x := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
    have : s = 1 := by nlinarith
    rw [this, AffineMap.lineMap_apply_one]

/-- Blueprint A1 (`simplify_chain`): “for every `L` with `2 ≤ L.length`, there is
`L'` with `L'.head = L.head`, `L'.getLast = L.getLast`, `chainSet L' ⊆ chainSet L`,
`SimpleChain L'`.” Stated for every nonempty list; the result may be a single
vertex only when the endpoints coincide. -/
theorem simplify_chain (L : List (ℝ × ℝ)) (hL : L ≠ []) :
    ∃ L' : List (ℝ × ℝ), L' ≠ [] ∧ SimpleChain L' ∧ L'.head? = L.head? ∧
      L'.getLast? = L.getLast? ∧ chainSet L' ⊆ chainSet L := by
  induction h : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  have IH : ∀ K : List (ℝ × ℝ), K ≠ [] → K.length < n →
      ∃ K' : List (ℝ × ℝ), K' ≠ [] ∧ SimpleChain K' ∧ K'.head? = K.head? ∧
        K'.getLast? = K.getLast? ∧ chainSet K' ⊆ chainSet K :=
    fun K hK hlen => ih K.length hlen K hK rfl
  rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact (hL rfl).elim
  · exact ⟨[x], List.cons_ne_nil _ _, trivial, rfl, rfl, subset_rfl⟩
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨L', hne, simple, hh, hl, sub⟩ := IH (x :: rest) (List.cons_ne_nil _ _)
      (by simp only [List.length_cons] at h ⊢; omega)
    exact ⟨L', hne, simple, by rw [hh]; rfl, by rw [hl, List.getLast?_cons_cons],
      sub.trans (chainSet_tail_subset _ _)⟩
  rcases rest with _ | ⟨r₀, rest'⟩
  · exact ⟨[x, y], List.cons_ne_nil _ _, ⟨hxy, trivial, by simp⟩, rfl, rfl, subset_rfl⟩
  -- the rest of the chain and the nearest point of the first segment on it
  have Kc : IsCompact (chainSet (y :: r₀ :: rest')) := chainSet_isCompact _
  have yK : y ∈ chainSet (y :: r₀ :: rest') := Or.inl (left_mem_segment ℝ y r₀)
  have Sc : IsCompact (segment ℝ x y ∩ chainSet (y :: r₀ :: rest')) :=
    (isCompact_segment' x y).inter_right Kc.isClosed
  have Sne : (segment ℝ x y ∩ chainSet (y :: r₀ :: rest')).Nonempty :=
    ⟨y, right_mem_segment ℝ x y, yK⟩
  obtain ⟨z, hzS, hzmin⟩ := Sc.exists_isMinOn Sne
    (continuous_id.dist continuous_const).continuousOn
  have zseg : z ∈ segment ℝ x y := hzS.1
  have zK : z ∈ chainSet (y :: r₀ :: rest') := hzS.2
  have xz_sub : segment ℝ x z ⊆ segment ℝ x y :=
    (convex_segment x y).segment_subset (left_mem_segment ℝ x y) zseg
  have claim : segment ℝ x z ∩ chainSet (y :: r₀ :: rest') ⊆ {z} := by
    rintro w ⟨hw, hwK⟩
    exact eq_of_mem_segment_of_dist_ge hw ((isMinOn_iff.mp hzmin) w ⟨xz_sub hw, hwK⟩)
  obtain ⟨M₁, M₂, p, q, eq, hz⟩ := mem_chainSet_split zK
  have sub1 : chainSet (z :: q :: M₂) ⊆ chainSet (y :: r₀ :: rest') := by
    rw [chainSet_cons_cons, eq]
    have h1 : segment ℝ p q ⊆ chainSet (p :: q :: M₂) := by
      rw [chainSet_cons_cons]
      exact subset_union_left
    refine union_subset ?_ ?_
    · exact ((convex_segment p q).segment_subset hz (right_mem_segment ℝ p q)).trans
        (h1.trans (chainSet_append_right M₁ _))
    · exact (chainSet_tail_subset p (q :: M₂)).trans (chainSet_append_right M₁ _)
  have hlen : (z :: q :: M₂).length < n := by
    have := congrArg List.length eq
    simp only [List.length_cons, List.length_append] at this h ⊢
    omega
  obtain ⟨L'', hne'', simple'', hh'', hl'', sub''⟩ := IH (z :: q :: M₂) (List.cons_ne_nil _ _) hlen
  have lastEq : L''.getLast? = (x :: y :: r₀ :: rest').getLast? := by
    rw [hl'', List.getLast?_cons_cons, List.getLast?_cons_cons, eq, List.getLast?_append,
      List.getLast?_cons_cons, List.getLast?_eq_getLast (List.cons_ne_nil q M₂)]
    rfl
  have subK : chainSet L'' ⊆ chainSet (y :: r₀ :: rest') := sub''.trans sub1
  by_cases hzx : z = x
  · refine ⟨L'', hne'', simple'', ?_, lastEq, subK.trans (chainSet_tail_subset _ _)⟩
    rw [hh'', List.head?_cons, List.head?_cons, hzx]
  · obtain ⟨tail, rfl⟩ : ∃ tail, L'' = z :: tail := by
      cases L'' with
      | nil => exact (hne'' rfl).elim
      | cons a tail =>
        refine ⟨tail, ?_⟩
        simp only [List.head?_cons, Option.some.injEq] at hh''
        rw [hh'']
    refine ⟨x :: z :: tail, List.cons_ne_nil _ _,
      ⟨fun h => hzx h.symm, simple'', fun w hw => claim ⟨hw.1, subK hw.2⟩⟩, rfl, ?_, ?_⟩
    · rw [List.getLast?_cons_cons, lastEq]
    · rw [chainSet_cons_cons, chainSet_cons_cons]
      exact union_subset_union xz_sub subK

end FractionalPlanar.Recursion
