import Mathlib.Order.Monotone.Basic
import Lean.Elab.Tactic.Omega

/-! A finite cyclic order can be represented by distinct integer ranks in a bounded interval.
Reading the ranks in increasing order and wrapping at the end gives the cyclic order.
The predicates here express only order and alternation. The implication to a straight-line
drawing, or to incidence with an unbounded complementary component, is not proved here. -/

namespace FractionalPlanar.CyclicOrder

variable {V : Type}

/-- No two disjoint edges have alternating endpoints in the cyclic order of the ranks.
The edge relation is interpreted in either orientation. -/
def Nonalternating (edge : V → V → Prop) (rank : V → Int) : Prop :=
  ∀ ⦃a b c d⦄, rank a < rank b → rank b < rank c → rank c < rank d →
    (edge a c ∨ edge c a) → (edge b d ∨ edge d b) → False

private theorem rotate_nonalternating {edge : V → V → Prop} {child : V → Int}
    {k n : Int} (bound : ∀ v w, edge v w → 0 ≤ child v ∧ child v < n ∧
      0 ≤ child w ∧ child w < n)
    (h : Nonalternating edge child) :
    Nonalternating edge (fun v => if child v < k then child v - k + n else child v - k) := by
  intro a b c d hab hbc hcd hac hbd
  have endpoints : ∀ {v w}, edge v w ∨ edge w v →
      0 ≤ child v ∧ child v < n ∧ 0 ≤ child w ∧ child w < n := by
    rintro v w (hv | hv)
    · exact bound _ _ hv
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := bound _ _ hv
      exact ⟨h₃,h₄,h₁,h₂⟩
  obtain ⟨ha₀, haₙ, hc₀, hcₙ⟩ := endpoints hac
  obtain ⟨hb₀, hbₙ, hd₀, hdₙ⟩ := endpoints hbd
  by_cases ha : child a < k <;> by_cases hb : child b < k <;>
    by_cases hc : child c < k <;> by_cases hd : child d < k <;>
    simp only [ha, hb, hc, hd, ite_true, ite_false] at hab hbc hcd <;>
    first
    | exact h (by omega) (by omega) (by omega) hac hbd
    | exact h (by omega) (by omega) (by omega) hbd (hac.symm)
    | exact h (by omega) (by omega) (by omega) (hac.symm) (hbd.symm)
    | exact h (by omega) (by omega) (by omega) (hbd.symm) hac

/-- “At each such one-vertex join, rotate the child order to begin at the shared vertex and
insert its remaining list immediately after that vertex in the parent order.”
The resulting ranks are injective on the union and have no alternating pair of edges. -/
theorem one_vertex_insertion {P Q : V → Prop} {E F : V → V → Prop}
    (s : V) (parent child : V → Int) (m n : Int)
    (hsP : P s) (hsQ : Q s) (overlap : ∀ v, P v → Q v → v = s)
    (hp : ∀ v w, P v → P w → parent v = parent w → v = w)
    (hq : ∀ v w, Q v → Q w → child v = child w → v = w)
    (parentBounds : ∀ v, P v → 0 ≤ parent v ∧ parent v < m)
    (bounds : ∀ v, Q v → 0 ≤ child v ∧ child v < n)
    (eP : ∀ v w, E v w → P v ∧ P w) (eQ : ∀ v w, F v w → Q v ∧ Q w)
    (hE : Nonalternating E parent) (hF : Nonalternating F child) :
    ∃ rank : V → Int,
      (∀ v w, (P v ∨ Q v) → (P w ∨ Q w) → rank v = rank w → v = w) ∧
      (∀ v, (P v ∨ Q v) → 0 ≤ rank v ∧ rank v < m + n) ∧
      Nonalternating (fun v w => E v w ∨ F v w) rank := by
  classical
  let k := parent s
  let shift : Int → Int := fun r => if r ≤ k then r else r + n
  let rot : Int → Int := fun r => if r < child s then r - child s + n else r - child s
  let rank : V → Int := fun v => if P v then shift (parent v) else k + rot (child v)
  have hn := (bounds s hsQ).2
  have npos : 0 < n := by have := (bounds s hsQ).1; omega
  have shift_mono : StrictMono shift := by
    intro a b h
    unfold shift
    split <;> split <;> omega
  have left_rank (v : V) (hv : P v) : rank v = shift (parent v) := ite_eq_left hv
  have rot_bound (v : V) (hv : Q v) : 0 ≤ rot (child v) ∧ rot (child v) < n := by
    have := bounds v hv
    have := bounds s hsQ
    unfold rot
    split <;> omega
  have right_rank (v : V) (hv : Q v) : rank v = k + rot (child v) := by
    by_cases hh : P v
    · rw [overlap v hh hv]
      simp [rank, shift, rot, k, hsP]
    · exact ite_eq_right hh
  have gap (v : V) (hv : P v) : rank v ≤ k ∨ k + n < rank v := by
    rw [left_rank v hv]
    unfold shift
    split <;> omega
  have interval (v : V) (hv : Q v) : k ≤ rank v ∧ rank v < k + n := by
    rw [right_rank v hv]
    have := rot_bound v hv
    omega
  have meet (v w : V) (hv : P v) (hw : Q w) (eq : rank v = rank w) : v = w := by
    have g := gap v hv
    have i := interval w hw
    have ev : rank v = k := by omega
    have ew : rank w = k := by omega
    have eqs : rank s = k := by simp [rank, shift, k, hsP]
    have sv : v = s := hp v s hv hsP
      (shift_mono.injective ((left_rank v hv).symm.trans (ev.trans (eqs.symm.trans (left_rank s hsP)))))
    have sw : w = s := by
      apply hq w s hw hsQ
      have rr := right_rank w hw
      have bw := bounds w hw
      have bs := bounds s hsQ
      unfold rot at rr
      split at rr <;> omega
    exact sv.trans sw.symm
  refine ⟨rank, ?_, ?_, ?_⟩
  · intro v w hv hw eq
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact hp v w hv hw (shift_mono.injective
        ((left_rank v hv).symm.trans (eq.trans (left_rank w hw))))
    · exact meet v w hv hw eq
    · exact (meet w v hw hv eq.symm).symm
    · apply hq v w hv hw
      rw [right_rank v hv, right_rank w hw] at eq
      have bv := bounds v hv
      have bw := bounds w hw
      unfold rot at eq
      split at eq <;> split at eq <;> omega
  · rintro v (hv | hv)
    · rw [left_rank v hv]
      have := parentBounds v hv
      unfold shift
      split <;> omega
    · have := interval v hv
      have hs := parentBounds s hsP
      change 0 ≤ k ∧ k < m at hs
      omega
  · intro a b c d hab hbc hcd hac hbd
    have endpoints {G : V → V → Prop} {S : V → Prop}
        (hG : ∀ v w, G v w → S v ∧ S w) {v w : V}
        (h : G v w ∨ G w v) : S v ∧ S w :=
      h.elim (hG v w) (fun h => (hG w v h).symm)
    have edges {v w : V} :
        ((E v w ∨ F v w) ∨ (E w v ∨ F w v)) →
        (E v w ∨ E w v) ∨ (F v w ∨ F w v) := by
      rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    rcases edges hac with he | hf <;> rcases edges hbd with he' | hf'
    · obtain ⟨ha, hc⟩ := endpoints eP he
      obtain ⟨hb, hd⟩ := endpoints eP he'
      rw [left_rank a ha, left_rank b hb] at hab
      rw [left_rank b hb, left_rank c hc] at hbc
      rw [left_rank c hc, left_rank d hd] at hcd
      exact hE (shift_mono.lt_iff_lt.mp hab) (shift_mono.lt_iff_lt.mp hbc)
        (shift_mono.lt_iff_lt.mp hcd) he he'
    · obtain ⟨_, hc⟩ := endpoints eP he
      obtain ⟨hb, hd⟩ := endpoints eQ hf'
      have := gap c hc
      have := interval b hb
      have := interval d hd
      omega
    · obtain ⟨ha, hc⟩ := endpoints eQ hf
      obtain ⟨hb, _⟩ := endpoints eP he'
      have := gap b hb
      have := interval a ha
      have := interval c hc
      omega
    · obtain ⟨ha, hc⟩ := endpoints eQ hf
      obtain ⟨hb, hd⟩ := endpoints eQ hf'
      rw [right_rank a ha, right_rank b hb] at hab
      rw [right_rank b hb, right_rank c hc] at hbc
      rw [right_rank c hc, right_rank d hd] at hcd
      have ordered := rotate_nonalternating (k := child s) (n := n) (by
        intro v w he
        exact ⟨(bounds v (eQ v w he).1).1, (bounds v (eQ v w he).1).2,
          bounds w (eQ v w he).2⟩) hF
      change Nonalternating F (fun v => rot (child v)) at ordered
      have ab : rot (child a) < rot (child b) := by omega
      have bc : rot (child b) < rot (child c) := by omega
      have cd : rot (child c) < rot (child d) := by omega
      exact ordered ab bc cd hf hf'

end FractionalPlanar.CyclicOrder
