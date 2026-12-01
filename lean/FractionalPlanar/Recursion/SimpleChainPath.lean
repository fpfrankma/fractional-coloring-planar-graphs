import FractionalPlanar.Recursion.SimpleChain
import Mathlib.Analysis.Convex.PathConnected

/-! # Simple chains as embedded paths

Blueprint A2 (`simpleChain_path`): a simple polygonal chain with at least two
vertices is the range of an injective path between its endpoints. -/

namespace FractionalPlanar.Recursion
open Set

/-- Joining two injective paths that meet only at the junction gives an
injective path (the two-fold case of blueprint A2). -/
theorem path_trans_injective {X : Type*} [TopologicalSpace X] {x y z : X}
    (P : Path x y) (Q : Path y z) (hp : Function.Injective P) (hq : Function.Injective Q)
    (meet : range P ∩ range Q ⊆ {y}) : Function.Injective (P.trans Q) := by
  have cross {i j : unitInterval} (h : P i = Q j) : j = 0 := by
    apply hq
    rw [Q.source, ← h]
    exact meet ⟨⟨i,rfl⟩,⟨j,h.symm⟩⟩
  intro s t h
  apply Subtype.ext
  simp only [Path.trans_apply] at h
  split at h <;> split at h
  · have := congrArg Subtype.val (hp h)
    dsimp at this
    linarith
  · have := congrArg Subtype.val (cross h)
    dsimp at this
    linarith
  · have := congrArg Subtype.val (cross h.symm)
    dsimp at this
    linarith
  · have := congrArg Subtype.val (hq h)
    dsimp at this
    linarith

theorem path_segment_injective {x y : ℝ × ℝ} (ne : x ≠ y) :
    Function.Injective (Path.segment x y) :=
  fun _ _ h => Subtype.ext (AffineMap.lineMap_injective (k := ℝ) ne h)

/-- Blueprint A2 (`simpleChain_path`): “A `SimpleChain L` with `2 ≤ L.length`
gives `P : Path L.head L.getLast` with `Function.Injective P` and
`range P = chainSet L`.” -/
theorem simpleChain_path : ∀ (L : List (ℝ × ℝ)) {x z : ℝ × ℝ}, SimpleChain L →
    L.head? = some x → L.getLast? = some z → 2 ≤ L.length →
    ∃ P : Path x z, Function.Injective P ∧ range P = chainSet L := by
  intro L
  induction L with
  | nil => intro x z _ hh; simp at hh
  | cons a rest ih =>
    intro x z simple hh hl hlen
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      obtain ⟨hab, simple', meet⟩ := simple
      cases rest' with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        exact ⟨Path.segment a b, path_segment_injective hab, by
          rw [Path.range_segment, chainSet_pair]⟩
      | cons c rest'' =>
        rw [List.getLast?_cons_cons] at hl
        obtain ⟨Q, hQ, hQr⟩ := ih simple' rfl hl (by simp)
        refine ⟨(Path.segment a b).trans Q, ?_, ?_⟩
        · apply path_trans_injective _ _ (path_segment_injective hab) hQ
          rw [Path.range_segment, hQr]
          exact meet
        · rw [Path.trans_range, Path.range_segment, hQr]
          rfl

end FractionalPlanar.Recursion
