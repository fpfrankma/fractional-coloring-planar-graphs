import FractionalPlanar.Recursion.SectorApproach
import FractionalPlanar.Recursion.PerimeterParam

/-! # Orientation of the port sectors on the square perimeter

Blueprint C5 (`port_sector_marks`), phrased with the arclength parametrization
of the square perimeter. At a port `p` of the square with centre `c`, let the
edge leave through `p` towards an exterior point `q` beyond a side containing
`p`. Then the perimeter points slightly clockwise of `p` (parameter slightly
below that of `p`, wrapping at the bottom-left corner) lie in the right sector
of the bend `c → p → q`, and the perimeter points slightly counterclockwise of
`p` lie in the right sector of the reversed bend `q → p → c`. This ties the
orientation convention "marks on the right of a dart" to the key order. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- `q` lies strictly beyond a side of the square `closedBall c r` that contains `p`
(the conclusion of `port_escape_side`). -/
def EscapesThrough (c : ℝ × ℝ) (r : ℝ) (p q : ℝ × ℝ) : Prop :=
  (p.1 = c.1 + r ∧ c.1 + r < q.1) ∨ (p.1 = c.1 - r ∧ q.1 < c.1 - r) ∨
    (p.2 = c.2 + r ∧ c.2 + r < q.2) ∨ (p.2 = c.2 - r ∧ q.2 < c.2 - r)

/-- The escape condition is invariant under positive rescaling of `q - p`. -/
theorem EscapesThrough.of_smul {c p q : ℝ × ℝ} {r : ℝ} {l : ℝ} (hl : 0 < l)
    (h : EscapesThrough c r p (p + l • (q - p))) : EscapesThrough c r p q := by
  simp only [EscapesThrough, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by nlinarith⟩
  · exact Or.inr (Or.inl ⟨h1, by nlinarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, by nlinarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, by nlinarith⟩))

theorem norm_pair_lt {a b ε : ℝ} (ha : |a| < ε) (hb : |b| < ε) : ‖((a, b) : ℝ × ℝ)‖ < ε := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt ha hb

/-- Membership in the right sector of a displaced bend point, with the displacement
written as a vector. -/
theorem add_mem_rightSector_of' {p x q d : ℝ × ℝ} {ε : ℝ} (hd : ‖d‖ < ε)
    (hu : cross (x - p) d < 0) (hw : cross (x - p) (q - x) < 0 → cross (q - x) d < 0) :
    x + d ∈ rightSector p x q ε := by
  refine mem_rightSector_of' ?_ ?_ ?_
  · rw [mem_ball, dist_self_add_left]; exact hd
  · simp only [rightHalf, mem_setOf_eq, add_sub_cancel_left]; exact hu
  · intro h; simp only [rightHalf, mem_setOf_eq, add_sub_cancel_left]; exact hw h

theorem add_mem_rightSector_of {p x q d : ℝ × ℝ} {ε : ℝ} (hd : ‖d‖ < ε)
    (hw : cross (q - x) d < 0) (hu : cross (x - p) (q - x) ≤ 0 → cross (x - p) d < 0) :
    x + d ∈ rightSector p x q ε := by
  refine mem_rightSector_of ?_ ?_ ?_
  · rw [mem_ball, dist_self_add_left]; exact hd
  · simp only [rightHalf, mem_setOf_eq, add_sub_cancel_left]; exact hw
  · intro h; simp only [rightHalf, mem_setOf_eq, add_sub_cancel_left]; exact hu h

variable {c : ℝ × ℝ} {r s : ℝ}

theorem perimeterPoint_bottom (hs : s ≤ 2 * r) :
    perimeterPoint c r s = (c.1 - r + s, c.2 - r) := by
  unfold perimeterPoint; rw [if_pos hs]

theorem perimeterPoint_right (hs1 : ¬ s ≤ 2 * r) (hs2 : s ≤ 4 * r) :
    perimeterPoint c r s = (c.1 + r, c.2 - r + (s - 2 * r)) := by
  unfold perimeterPoint; rw [if_neg hs1, if_pos hs2]

theorem perimeterPoint_top (hs1 : ¬ s ≤ 2 * r) (hs2 : ¬ s ≤ 4 * r) (hs3 : s ≤ 6 * r) :
    perimeterPoint c r s = (c.1 + r - (s - 4 * r), c.2 + r) := by
  unfold perimeterPoint; rw [if_neg hs1, if_neg hs2, if_pos hs3]

theorem perimeterPoint_left (hs1 : ¬ s ≤ 2 * r) (hs2 : ¬ s ≤ 4 * r) (hs3 : ¬ s ≤ 6 * r) :
    perimeterPoint c r s = (c.1 - r, c.2 + r - (s - 6 * r)) := by
  unfold perimeterPoint; rw [if_neg hs1, if_neg hs2, if_neg hs3]

/-- Blueprint C5, source port: the perimeter points slightly clockwise of the port
(parameter `σp - t`, wrapping to `σp - t + 8r` at the bottom-left corner) lie in the
right sector of the bend from the centre through the port to an escaping point. -/
theorem clockwise_mem_rightSector (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) {σp : ℝ}
    (hσ : σp ∈ Ico 0 (8 * r)) {q : ℝ × ℝ} (E : EscapesThrough c r (perimeterPoint c r σp) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → ∃ s ∈ Ico 0 (8 * r),
      ((σp - t ≤ s ∧ s < σp) ∨ σp + 8 * r - t ≤ s) ∧
      perimeterPoint c r s ∈ rightSector c (perimeterPoint c r σp) q ε := by
  obtain ⟨hσ0, hσ8⟩ := hσ
  by_cases h2 : σp ≤ 2 * r
  · rw [perimeterPoint_bottom h2] at E ⊢
    rcases eq_or_lt_of_le hσ0 with h0 | h0
    · -- the bottom-left corner: wrap to the left side, moving up
      subst h0
      refine ⟨min ε (2 * r), lt_min hε (by positivity), fun t ht htt => ?_⟩
      have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
      have ht2 : t < 2 * r := lt_of_lt_of_le htt (min_le_right _ _)
      refine ⟨8 * r - t, ⟨by linarith, by linarith⟩, Or.inr (by linarith), ?_⟩
      rw [perimeterPoint_left (by linarith) (by linarith) (by linarith)]
      have e : ((c.1 - r, c.2 + r - (8 * r - t - 6 * r)) : ℝ × ℝ) =
          (c.1 - r + 0, c.2 - r) + ((0 : ℝ), t) := by ext <;> simp <;> ring
      rw [e]
      refine add_mem_rightSector_of' (norm_pair_lt (by simpa using hε) (by rwa [abs_of_pos ht]))
        ?_ ?_
      · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
      · intro hturn
        simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
        simp only [EscapesThrough] at E
        rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso; linarith
        · nlinarith [mul_pos ht (sub_pos.mpr h2)]
        · exfalso; linarith
        · have key : q.1 - (c.1 - r + 0) < q.2 - (c.2 - r) := by nlinarith
          have hpos : 0 < (c.1 - r + 0) - q.1 := by linarith
          nlinarith [mul_pos ht hpos]
    · -- bottom side, moving left
      refine ⟨min ε σp, lt_min hε h0, fun t ht htt => ?_⟩
      have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
      have htσ : t < σp := lt_of_lt_of_le htt (min_le_right _ _)
      refine ⟨σp - t, ⟨by linarith, by linarith⟩, Or.inl ⟨le_rfl, by linarith⟩, ?_⟩
      rw [perimeterPoint_bottom (by linarith)]
      have e : ((c.1 - r + (σp - t), c.2 - r) : ℝ × ℝ) =
          (c.1 - r + σp, c.2 - r) + ((-t : ℝ), (0 : ℝ)) := by ext <;> simp <;> ring
      rw [e]
      refine add_mem_rightSector_of' (norm_pair_lt (by rwa [abs_neg, abs_of_pos ht])
        (by simpa using hε)) ?_ ?_
      · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
      · intro hturn
        simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
        simp only [EscapesThrough] at E
        rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hσ : σp = 2 * r := by linarith
          subst hσ
          have key : (q.2 - (c.2 - r)) + (q.1 - (c.1 - r + 2 * r)) < 0 := by nlinarith
          have hpos : 0 < (c.2 - r) - q.2 := by linarith
          nlinarith [mul_pos ht hpos]
        · exfalso; linarith
        · exfalso; linarith
        · nlinarith [mul_pos ht (sub_pos.mpr h2)]
  · by_cases h4 : σp ≤ 4 * r
    · -- right side, moving down
      rw [perimeterPoint_right h2 h4] at E ⊢
      push_neg at h2
      refine ⟨min ε (σp - 2 * r), lt_min hε (by linarith), fun t ht htt => ?_⟩
      have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
      have htσ : t < σp - 2 * r := lt_of_lt_of_le htt (min_le_right _ _)
      refine ⟨σp - t, ⟨by linarith, by linarith⟩, Or.inl ⟨le_rfl, by linarith⟩, ?_⟩
      rw [perimeterPoint_right (by linarith) (by linarith)]
      have e : ((c.1 + r, c.2 - r + (σp - t - 2 * r)) : ℝ × ℝ) =
          (c.1 + r, c.2 - r + (σp - 2 * r)) + ((0 : ℝ), (-t : ℝ)) := by ext <;> simp <;> ring
      rw [e]
      refine add_mem_rightSector_of' (norm_pair_lt (by simpa using hε)
        (by rwa [abs_neg, abs_of_pos ht])) ?_ ?_
      · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
      · intro hturn
        simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
        simp only [EscapesThrough] at E
        rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · nlinarith [mul_pos ht (sub_pos.mpr h2)]
        · exfalso; linarith
        · have hσ : σp = 4 * r := by linarith
          subst hσ
          have key : (q.2 - (c.2 - r + (4 * r - 2 * r))) - (q.1 - (c.1 + r)) < 0 := by nlinarith
          have hpos : 0 < q.1 - (c.1 + r) := by linarith
          nlinarith [mul_pos ht hpos]
        · exfalso; linarith
    · by_cases h6 : σp ≤ 6 * r
      · -- top side, moving right
        rw [perimeterPoint_top h2 h4 h6] at E ⊢
        push_neg at h2 h4
        refine ⟨min ε (σp - 4 * r), lt_min hε (by linarith), fun t ht htt => ?_⟩
        have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
        have htσ : t < σp - 4 * r := lt_of_lt_of_le htt (min_le_right _ _)
        refine ⟨σp - t, ⟨by linarith, by linarith⟩, Or.inl ⟨le_rfl, by linarith⟩, ?_⟩
        rw [perimeterPoint_top (by linarith) (by linarith) (by linarith)]
        have e : ((c.1 + r - (σp - t - 4 * r), c.2 + r) : ℝ × ℝ) =
            (c.1 + r - (σp - 4 * r), c.2 + r) + ((t : ℝ), (0 : ℝ)) := by ext <;> simp <;> ring
        rw [e]
        refine add_mem_rightSector_of' (norm_pair_lt (by rwa [abs_of_pos ht])
          (by simpa using hε)) ?_ ?_
        · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
        · intro hturn
          simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
          simp only [EscapesThrough] at E
          rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso; linarith
          · have hσ : σp = 6 * r := by linarith
            subst hσ
            have key : 0 < (q.2 - (c.2 + r)) + (q.1 - (c.1 + r - (6 * r - 4 * r))) := by
              nlinarith
            have hpos : 0 < q.2 - (c.2 + r) := by linarith
            nlinarith [mul_pos ht hpos]
          · nlinarith [mul_pos ht (sub_pos.mpr h2)]
          · exfalso; linarith
      · -- left side, moving up
        rw [perimeterPoint_left h2 h4 h6] at E ⊢
        push_neg at h2 h4 h6
        refine ⟨min ε (σp - 6 * r), lt_min hε (by linarith), fun t ht htt => ?_⟩
        have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
        have htσ : t < σp - 6 * r := lt_of_lt_of_le htt (min_le_right _ _)
        refine ⟨σp - t, ⟨by linarith, by linarith⟩, Or.inl ⟨le_rfl, by linarith⟩, ?_⟩
        rw [perimeterPoint_left (by linarith) (by linarith) (by linarith)]
        have e : ((c.1 - r, c.2 + r - (σp - t - 6 * r)) : ℝ × ℝ) =
            (c.1 - r, c.2 + r - (σp - 6 * r)) + ((0 : ℝ), (t : ℝ)) := by ext <;> simp <;> ring
        rw [e]
        refine add_mem_rightSector_of' (norm_pair_lt (by simpa using hε)
          (by rwa [abs_of_pos ht])) ?_ ?_
        · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
        · intro hturn
          simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
          simp only [EscapesThrough] at E
          rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso; linarith
          · nlinarith [mul_pos ht (sub_pos.mpr h2)]
          · exfalso; linarith
          · exfalso; linarith

/-- Blueprint C5, target port: the perimeter points slightly counterclockwise of the
port (parameter `σp + t`) lie in the right sector of the bend from an escaping point
through the port to the centre. -/
theorem counterclockwise_mem_rightSector (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) {σp : ℝ}
    (hσ : σp ∈ Ico 0 (8 * r)) {q : ℝ × ℝ} (E : EscapesThrough c r (perimeterPoint c r σp) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → ∃ s ∈ Ico 0 (8 * r), σp < s ∧ s ≤ σp + t ∧
      perimeterPoint c r s ∈ rightSector q (perimeterPoint c r σp) c ε := by
  obtain ⟨hσ0, hσ8⟩ := hσ
  by_cases h2 : σp ≤ 2 * r
  · rw [perimeterPoint_bottom h2] at E ⊢
    rcases eq_or_lt_of_le h2 with h2e | h2l
    · -- bottom-right corner: continue up the right side
      subst h2e
      refine ⟨min ε (2 * r), lt_min hε (by positivity), fun t ht htt => ?_⟩
      have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
      have ht2 : t < 2 * r := lt_of_lt_of_le htt (min_le_right _ _)
      refine ⟨2 * r + t, ⟨by linarith, by linarith⟩, by linarith, le_rfl, ?_⟩
      rw [perimeterPoint_right (by linarith) (by linarith)]
      have e : ((c.1 + r, c.2 - r + (2 * r + t - 2 * r)) : ℝ × ℝ) =
          (c.1 - r + 2 * r, c.2 - r) + ((0 : ℝ), (t : ℝ)) := by ext <;> simp <;> ring
      rw [e]
      refine add_mem_rightSector_of (norm_pair_lt (by simpa using hε) (by rwa [abs_of_pos ht]))
        ?_ ?_
      · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
      · intro hturn
        simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
        simp only [EscapesThrough] at E
        rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hpos : 0 < q.1 - (c.1 - r + 2 * r) := by linarith
          nlinarith [mul_pos ht hpos]
        · exfalso; linarith
        · exfalso; linarith
        · have key : (c.1 - r + 2 * r - q.1) + (c.2 - r - q.2) ≤ 0 := by nlinarith
          have hpos : 0 < q.1 - (c.1 - r + 2 * r) := by linarith
          nlinarith [mul_pos ht hpos]
    · -- bottom side, moving right
      refine ⟨min ε (2 * r - σp), lt_min hε (by linarith), fun t ht htt => ?_⟩
      have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
      have htσ : t < 2 * r - σp := lt_of_lt_of_le htt (min_le_right _ _)
      refine ⟨σp + t, ⟨by linarith, by linarith⟩, by linarith, le_rfl, ?_⟩
      rw [perimeterPoint_bottom (by linarith)]
      have e : ((c.1 - r + (σp + t), c.2 - r) : ℝ × ℝ) =
          (c.1 - r + σp, c.2 - r) + ((t : ℝ), (0 : ℝ)) := by ext <;> simp <;> ring
      rw [e]
      refine add_mem_rightSector_of (norm_pair_lt (by rwa [abs_of_pos ht]) (by simpa using hε))
        ?_ ?_
      · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
      · intro hturn
        simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
        simp only [EscapesThrough] at E
        rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso; linarith
        · have hσ : σp = 0 := by linarith
          subst hσ
          have key : (c.1 - r + 0 - q.1) - (c.2 - r - q.2) ≤ 0 := by nlinarith
          have hpos : 0 < c.2 - r - q.2 := by linarith
          nlinarith [mul_pos ht hpos]
        · exfalso; linarith
        · nlinarith [mul_pos ht (sub_pos.mpr h2)]
  · by_cases h4 : σp ≤ 4 * r
    · rw [perimeterPoint_right h2 h4] at E ⊢
      push_neg at h2
      rcases eq_or_lt_of_le h4 with h4e | h4l
      · -- top-right corner: continue left along the top
        subst h4e
        refine ⟨min ε (2 * r), lt_min hε (by positivity), fun t ht htt => ?_⟩
        have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
        have ht2 : t < 2 * r := lt_of_lt_of_le htt (min_le_right _ _)
        refine ⟨4 * r + t, ⟨by linarith, by linarith⟩, by linarith, le_rfl, ?_⟩
        rw [perimeterPoint_top (by linarith) (by linarith) (by linarith)]
        have e : ((c.1 + r - (4 * r + t - 4 * r), c.2 + r) : ℝ × ℝ) =
            (c.1 + r, c.2 - r + (4 * r - 2 * r)) + ((-t : ℝ), (0 : ℝ)) := by
          ext <;> simp <;> ring
        rw [e]
        refine add_mem_rightSector_of (norm_pair_lt (by rwa [abs_neg, abs_of_pos ht])
          (by simpa using hε)) ?_ ?_
        · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
        · intro hturn
          simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
          simp only [EscapesThrough] at E
          rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have key : (q.1 - (c.1 + r)) + ((c.2 - r + (4 * r - 2 * r)) - q.2) ≤ 0 := by
              nlinarith
            have hpos : 0 < q.2 - (c.2 - r + (4 * r - 2 * r)) := by linarith
            nlinarith [mul_pos ht hpos]
          · exfalso; linarith
          · have hpos : 0 < q.2 - (c.2 - r + (4 * r - 2 * r)) := by linarith
            nlinarith [mul_pos ht hpos]
          · exfalso; linarith
      · -- right side, moving up
        refine ⟨min ε (4 * r - σp), lt_min hε (by linarith), fun t ht htt => ?_⟩
        have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
        have htσ : t < 4 * r - σp := lt_of_lt_of_le htt (min_le_right _ _)
        refine ⟨σp + t, ⟨by linarith, by linarith⟩, by linarith, le_rfl, ?_⟩
        rw [perimeterPoint_right (by linarith) (by linarith)]
        have e : ((c.1 + r, c.2 - r + (σp + t - 2 * r)) : ℝ × ℝ) =
            (c.1 + r, c.2 - r + (σp - 2 * r)) + ((0 : ℝ), (t : ℝ)) := by ext <;> simp <;> ring
        rw [e]
        refine add_mem_rightSector_of (norm_pair_lt (by simpa using hε) (by rwa [abs_of_pos ht]))
          ?_ ?_
        · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
        · intro hturn
          simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
          simp only [EscapesThrough] at E
          rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · nlinarith [mul_pos ht (sub_pos.mpr h2)]
          · exfalso; linarith
          · exfalso; linarith
          · exfalso; linarith
    · by_cases h6 : σp ≤ 6 * r
      · rw [perimeterPoint_top h2 h4 h6] at E ⊢
        push_neg at h2 h4
        rcases eq_or_lt_of_le h6 with h6e | h6l
        · -- top-left corner: continue down the left side
          subst h6e
          refine ⟨min ε (2 * r), lt_min hε (by positivity), fun t ht htt => ?_⟩
          have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
          have ht2 : t < 2 * r := lt_of_lt_of_le htt (min_le_right _ _)
          refine ⟨6 * r + t, ⟨by linarith, by linarith⟩, by linarith, le_rfl, ?_⟩
          rw [perimeterPoint_left (by linarith) (by linarith) (by linarith)]
          have e : ((c.1 - r, c.2 + r - (6 * r + t - 6 * r)) : ℝ × ℝ) =
              (c.1 + r - (6 * r - 4 * r), c.2 + r) + ((0 : ℝ), (-t : ℝ)) := by
            ext <;> simp <;> ring
          rw [e]
          refine add_mem_rightSector_of (norm_pair_lt (by simpa using hε)
            (by rwa [abs_neg, abs_of_pos ht])) ?_ ?_
          · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
          · intro hturn
            simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
            simp only [EscapesThrough] at E
            rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exfalso; linarith
            · have hpos : 0 < (c.1 + r - (6 * r - 4 * r)) - q.1 := by linarith
              nlinarith [mul_pos ht hpos]
            · have key : 0 ≤ (c.1 + r - (6 * r - 4 * r) - q.1) + (c.2 + r - q.2) := by
                nlinarith
              have hpos : 0 < (c.1 + r - (6 * r - 4 * r)) - q.1 := by linarith
              nlinarith [mul_pos ht hpos]
            · exfalso; linarith
        · -- top side, moving left
          refine ⟨min ε (6 * r - σp), lt_min hε (by linarith), fun t ht htt => ?_⟩
          have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
          have htσ : t < 6 * r - σp := lt_of_lt_of_le htt (min_le_right _ _)
          refine ⟨σp + t, ⟨by linarith, by linarith⟩, by linarith, le_rfl, ?_⟩
          rw [perimeterPoint_top (by linarith) (by linarith) (by linarith)]
          have e : ((c.1 + r - (σp + t - 4 * r), c.2 + r) : ℝ × ℝ) =
              (c.1 + r - (σp - 4 * r), c.2 + r) + ((-t : ℝ), (0 : ℝ)) := by
            ext <;> simp <;> ring
          rw [e]
          refine add_mem_rightSector_of (norm_pair_lt (by rwa [abs_neg, abs_of_pos ht])
            (by simpa using hε)) ?_ ?_
          · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
          · intro hturn
            simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
            simp only [EscapesThrough] at E
            rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exfalso; linarith
            · exfalso; linarith
            · nlinarith [mul_pos ht (sub_pos.mpr h2)]
            · exfalso; linarith
      · -- left side, moving down
        rw [perimeterPoint_left h2 h4 h6] at E ⊢
        push_neg at h2 h4 h6
        refine ⟨min ε (8 * r - σp), lt_min hε (by linarith), fun t ht htt => ?_⟩
        have htε : t < ε := lt_of_lt_of_le htt (min_le_left _ _)
        have htσ : t < 8 * r - σp := lt_of_lt_of_le htt (min_le_right _ _)
        refine ⟨σp + t, ⟨by linarith, by linarith⟩, by linarith, le_rfl, ?_⟩
        rw [perimeterPoint_left (by linarith) (by linarith) (by linarith)]
        have e : ((c.1 - r, c.2 + r - (σp + t - 6 * r)) : ℝ × ℝ) =
            (c.1 - r, c.2 + r - (σp - 6 * r)) + ((0 : ℝ), (-t : ℝ)) := by ext <;> simp <;> ring
        rw [e]
        refine add_mem_rightSector_of (norm_pair_lt (by simpa using hε)
          (by rwa [abs_neg, abs_of_pos ht])) ?_ ?_
        · simp only [cross, Prod.fst_sub, Prod.snd_sub]; nlinarith [mul_pos hr ht]
        · intro hturn
          simp only [cross, Prod.fst_sub, Prod.snd_sub] at hturn ⊢
          simp only [EscapesThrough] at E
          rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso; linarith
          · nlinarith [mul_pos ht (sub_pos.mpr h2)]
          · exfalso; linarith
          · exfalso; linarith

end FractionalPlanar.Recursion
