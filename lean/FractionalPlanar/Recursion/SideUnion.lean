import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! # Alternating unions of sectors and strips

Blueprint C4(i): the side of a polygonal edge is the union of the sectors at its
bends and the strips along its segments, listed alternately. We build the union
bend by bend; when consecutive pieces overlap and each piece is preconnected,
the union is preconnected. The module also records a finite positive-minimum
helper used to choose the side constants. -/

namespace FractionalPlanar.Recursion
open Set

/-- Positive constants for finitely many antitone conditions can be chosen
simultaneously. -/
theorem exists_pos_forall_lt_of_antitone {P : ℕ → ℝ → Prop}
    (anti : ∀ i d d', 0 < d → d ≤ d' → P i d' → P i d) :
    ∀ n : ℕ, (∀ i < n, ∃ d > 0, P i d) → ∃ d > 0, ∀ i < n, P i d
  | 0, _ => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, h => by
    obtain ⟨d, hd, hP⟩ :=
      exists_pos_forall_lt_of_antitone anti n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨d', hd', hP'⟩ := h n (Nat.lt_succ_self n)
    refine ⟨min d d', lt_min hd hd', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact anti i _ d (lt_min hd hd') (min_le_left _ _) (hP i hi)
    · exact anti i _ d' (lt_min hd hd') (min_le_right _ _) hP'

/-- The side built from the sectors `sec 1, …, sec (b + 1)` at the bends and the
strips `str 1, …, str b` along the segments between them. -/
def sideUpTo (sec str : ℕ → Set (ℝ × ℝ)) : ℕ → Set (ℝ × ℝ)
  | 0 => sec 1
  | b + 1 => sideUpTo sec str b ∪ str (b + 1) ∪ sec (b + 2)

variable {sec str : ℕ → Set (ℝ × ℝ)}

theorem sec_subset_sideUpTo {b j : ℕ} (hj : 1 ≤ j) (hjb : j ≤ b + 1) :
    sec j ⊆ sideUpTo sec str b := by
  induction b with
  | zero =>
    have : j = 1 := by omega
    subst this
    exact subset_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge j (b + 2) with hlt | hge
    · exact (ih (by omega)).trans (subset_union_left.trans subset_union_left)
    · have : j = b + 2 := by omega
      subst this
      exact subset_union_right

theorem str_subset_sideUpTo {b i : ℕ} (hi : 1 ≤ i) (hib : i ≤ b) :
    str i ⊆ sideUpTo sec str b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge i (b + 1) with hlt | hge
    · exact (ih (by omega)).trans (subset_union_left.trans subset_union_left)
    · have : i = b + 1 := by omega
      subst this
      exact subset_union_right.trans subset_union_left

theorem mem_sideUpTo {b : ℕ} {z : ℝ × ℝ} (hz : z ∈ sideUpTo sec str b) :
    (∃ j, 1 ≤ j ∧ j ≤ b + 1 ∧ z ∈ sec j) ∨ ∃ i, 1 ≤ i ∧ i ≤ b ∧ z ∈ str i := by
  induction b with
  | zero => exact Or.inl ⟨1, le_rfl, le_rfl, hz⟩
  | succ b ih =>
    rcases hz with (hz | hz) | hz
    · rcases ih hz with ⟨j, hj, hjb, hzj⟩ | ⟨i, hi, hib, hzi⟩
      · exact Or.inl ⟨j, hj, by omega, hzj⟩
      · exact Or.inr ⟨i, hi, by omega, hzi⟩
    · exact Or.inr ⟨b + 1, by omega, le_rfl, hz⟩
    · exact Or.inl ⟨b + 2, by omega, le_rfl, hz⟩

theorem sideUpTo_subset {b : ℕ} {F : Set (ℝ × ℝ)} (hsec : ∀ j, 1 ≤ j → j ≤ b + 1 → sec j ⊆ F)
    (hstr : ∀ i, 1 ≤ i → i ≤ b → str i ⊆ F) : sideUpTo sec str b ⊆ F := by
  intro z hz
  rcases mem_sideUpTo hz with ⟨j, hj, hjb, hzj⟩ | ⟨i, hi, hib, hzi⟩
  · exact hsec j hj hjb hzj
  · exact hstr i hi hib hzi

/-- Blueprint C4(i): with preconnected pieces and nonempty consecutive overlaps
the alternating union is preconnected. -/
theorem sideUpTo_isPreconnected {b : ℕ}
    (hsec : ∀ j, 1 ≤ j → j ≤ b + 1 → IsPreconnected (sec j))
    (hstr : ∀ i, 1 ≤ i → i ≤ b → IsPreconnected (str i))
    (o₁ : ∀ i, 1 ≤ i → i ≤ b → (sec i ∩ str i).Nonempty)
    (o₂ : ∀ i, 1 ≤ i → i ≤ b → (str i ∩ sec (i + 1)).Nonempty) :
    IsPreconnected (sideUpTo sec str b) := by
  induction b with
  | zero => exact hsec 1 le_rfl le_rfl
  | succ b ih =>
    have ih' := ih (fun j hj hjb => hsec j hj (by omega)) (fun i hi hib => hstr i hi (by omega))
      (fun i hi hib => o₁ i hi (by omega)) (fun i hi hib => o₂ i hi (by omega))
    obtain ⟨x₁, hx₁⟩ := o₁ (b + 1) (by omega) le_rfl
    obtain ⟨x₂, hx₂⟩ := o₂ (b + 1) (by omega) le_rfl
    have h1 : IsPreconnected (sideUpTo sec str b ∪ str (b + 1)) :=
      IsPreconnected.union x₁ (sec_subset_sideUpTo (by omega) le_rfl hx₁.1) hx₁.2 ih'
        (hstr (b + 1) (by omega) le_rfl)
    exact IsPreconnected.union x₂ (Or.inr hx₂.1) hx₂.2 h1 (hsec (b + 2) (by omega) le_rfl)

end FractionalPlanar.Recursion
