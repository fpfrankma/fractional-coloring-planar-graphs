import FractionalPlanar.Recursion.PerimeterParam

/-! # Perimeter gap arcs between consecutive ports

Blueprint block B (revision 2), phrased with `squareKey`. The gap after a port
`p` consists of the perimeter points strictly between `p` and the next port in
key order, wrapping from the last port to the first. Via the arclength
parametrization each gap is the image of an interval (or of a wrapped
interval), hence preconnected; the gaps cover the perimeter minus the ports;
near a port the perimeter is covered by the port and its two adjacent gaps. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- Blueprint B2: the perimeter gap counterclockwise after the port `p`, up to
the next port in key order; after the port of largest key the gap wraps to the
port of least key. -/
def gapAfter (c : ℝ × ℝ) (r : ℝ) (P : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {m | m ∈ sphere c r ∧ m ∉ P ∧
    ((squareKey c r p < squareKey c r m ∧
        ∀ q ∈ P, squareKey c r p < squareKey c r q → squareKey c r m < squareKey c r q) ∨
      ((∀ q ∈ P, squareKey c r q ≤ squareKey c r p) ∧
        ∀ q ∈ P, squareKey c r m < squareKey c r q))}

/-- `q` is the counterclockwise successor of `p` among the ports `P` in key
order: the least key above `p`, or the least key overall when `p` has the
largest key. This is the shape of `perimeterRotation_cases`. -/
def IsKeySucc (c : ℝ × ℝ) (r : ℝ) (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  (squareKey c r p < squareKey c r q ∧
      ∀ m ∈ P, squareKey c r p < squareKey c r m → squareKey c r q ≤ squareKey c r m) ∨
    ((∀ m ∈ P, squareKey c r m ≤ squareKey c r p) ∧
      ∀ m ∈ P, squareKey c r q ≤ squareKey c r m)

variable {c : ℝ × ℝ} {r : ℝ} {P : Set (ℝ × ℝ)}

/-- Blueprint B2(i): a gap lies in the punctured perimeter. -/
theorem gapAfter_subset (c : ℝ × ℝ) (r : ℝ) (P : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    gapAfter c r P p ⊆ sphere c r \ P :=
  fun _ h => ⟨h.1, h.2.1⟩

private theorem exists_max_key (fin : P.Finite) {S : Set (ℝ × ℝ)} (hS : S ⊆ P)
    (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, squareKey c r b ≤ squareKey c r a := by
  classical
  have finS := fin.subset hS
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, h⟩ := finS.toFinset.exists_max_image (squareKey c r)
    ⟨x, finS.mem_toFinset.2 hx⟩
  exact ⟨a, finS.mem_toFinset.1 ha, fun b hb => h b (finS.mem_toFinset.2 hb)⟩

/-- Blueprint B3 (`gapArcs_cover`): the gaps after the ports cover exactly the
perimeter minus the ports. -/
theorem gapAfter_cover (c : ℝ × ℝ) (r : ℝ) (fin : P.Finite) (hne : P.Nonempty) :
    ⋃ p : P, gapAfter c r P p = sphere c r \ P := by
  apply Subset.antisymm
  · intro m hm
    obtain ⟨p, h⟩ := mem_iUnion.mp hm
    exact gapAfter_subset c r P p h
  · rintro m ⟨hm, hmP⟩
    by_cases below : ∃ q ∈ P, squareKey c r q < squareKey c r m
    · obtain ⟨p, ⟨hp, hpm⟩, hmax⟩ := exists_max_key fin
        (show {q ∈ P | squareKey c r q < squareKey c r m} ⊆ P from fun _ h => h.1) below
      refine mem_iUnion.mpr ⟨⟨p, hp⟩, hm, hmP, Or.inl ⟨hpm, fun q hq hpq => ?_⟩⟩
      by_contra hle
      rcases (not_lt.mp hle).lt_or_eq with hlt | heq
      · exact absurd (hmax q ⟨hq, hlt⟩) (not_le.mpr hpq)
      · exact hmP (squareKey_injective c r heq ▸ hq)
    · push Not at below
      obtain ⟨p, hp, hmax⟩ := exists_max_key fin (subset_refl P) hne
      refine mem_iUnion.mpr ⟨⟨p, hp⟩, hm, hmP, Or.inr ⟨hmax, fun q hq => ?_⟩⟩
      rcases (below q hq).lt_or_eq with hlt | heq
      · exact hlt
      · exact (hmP (squareKey_injective c r heq ▸ hq)).elim

section Param

variable (hr : 0 < r) (hP : P ⊆ sphere c r) (σ : ℝ × ℝ → ℝ)
  (hσ : ∀ m ∈ sphere c r, σ m ∈ Ico 0 (8 * r) ∧ perimeterPoint c r (σ m) = m)
include hr hσ

private theorem key_lt_param {a : ℝ × ℝ} (ha : a ∈ sphere c r) {s : ℝ} (hs : s ∈ Ico 0 (8 * r)) :
    squareKey c r a < squareKey c r (perimeterPoint c r s) ↔ σ a < s := by
  have := squareKey_perimeterPoint_lt_iff c hr (hσ a ha).1 hs
  rwa [(hσ a ha).2] at this

private theorem param_lt_key {a : ℝ × ℝ} (ha : a ∈ sphere c r) {s : ℝ} (hs : s ∈ Ico 0 (8 * r)) :
    squareKey c r (perimeterPoint c r s) < squareKey c r a ↔ s < σ a := by
  have := squareKey_perimeterPoint_lt_iff c hr hs (hσ a ha).1
  rwa [(hσ a ha).2] at this

private theorem key_lt_key {a b : ℝ × ℝ} (ha : a ∈ sphere c r) (hb : b ∈ sphere c r) :
    squareKey c r a < squareKey c r b ↔ σ a < σ b := by
  have := squareKey_perimeterPoint_lt_iff c hr (hσ a ha).1 (hσ b hb).1
  rwa [(hσ a ha).2, (hσ b hb).2] at this

private theorem key_le_key {a b : ℝ × ℝ} (ha : a ∈ sphere c r) (hb : b ∈ sphere c r) :
    squareKey c r a ≤ squareKey c r b ↔ σ a ≤ σ b := by
  rw [← not_lt, ← not_lt, key_lt_key hr σ hσ hb ha]

private theorem param_self {s : ℝ} (hs : s ∈ Ico 0 (8 * r)) :
    σ (perimeterPoint c r s) = s := by
  have sph : perimeterPoint c r s ∈ sphere c r := perimeterPoint_mem_sphere c hr ⟨hs.1, hs.2.le⟩
  exact perimeterPoint_injOn c hr (hσ _ sph).1 hs (hσ _ sph).2

include hP in
/-- Membership in a gap, read on parameters. -/
theorem mem_gapAfter_param {p : ℝ × ℝ} (hp : p ∈ P) {s : ℝ} (hs : s ∈ Ico 0 (8 * r)) :
    perimeterPoint c r s ∈ gapAfter c r P p ↔
      (σ p < s ∧ ∀ q ∈ P, σ p < σ q → s < σ q) ∨
        ((∀ q ∈ P, σ q ≤ σ p) ∧ ∀ q ∈ P, s < σ q) := by
  have sph : perimeterPoint c r s ∈ sphere c r := perimeterPoint_mem_sphere c hr ⟨hs.1, hs.2.le⟩
  have A := fun (a : ℝ × ℝ) (ha : a ∈ P) => key_lt_param hr σ hσ (hP ha) hs
  have B := fun (a : ℝ × ℝ) (ha : a ∈ P) => param_lt_key hr σ hσ (hP ha) hs
  have C := fun (a b : ℝ × ℝ) (ha : a ∈ P) (hb : b ∈ P) => key_lt_key hr σ hσ (hP ha) (hP hb)
  have C' := fun (a b : ℝ × ℝ) (ha : a ∈ P) (hb : b ∈ P) => key_le_key hr σ hσ (hP ha) (hP hb)
  constructor
  · rintro ⟨-, -, h | h⟩
    · exact Or.inl ⟨(A p hp).1 h.1, fun q hq hlt => (B q hq).1 (h.2 q hq ((C p q hp hq).2 hlt))⟩
    · exact Or.inr ⟨fun q hq => (C' q p hq hp).1 (h.1 q hq), fun q hq => (B q hq).1 (h.2 q hq)⟩
  · intro h
    refine ⟨sph, ?_, ?_⟩
    · intro hin
      have e := param_self hr σ hσ hs
      rcases h with h | h
      · have := h.2 _ hin
        rw [e] at this
        exact lt_irrefl s (this h.1)
      · have := h.2 _ hin
        rw [e] at this
        exact lt_irrefl s this
    · rcases h with h | h
      · exact Or.inl ⟨(A p hp).2 h.1, fun q hq hlt => (B q hq).2 (h.2 q hq ((C p q hp hq).1 hlt))⟩
      · exact Or.inr ⟨fun q hq => (C' q p hq hp).2 (h.1 q hq), fun q hq => (B q hq).2 (h.2 q hq)⟩

include hP in
/-- The gap is the image of its parameter set. -/
theorem gapAfter_eq_image {p : ℝ × ℝ} (hp : p ∈ P) :
    gapAfter c r P p = perimeterPoint c r ''
      {s ∈ Ico 0 (8 * r) | (σ p < s ∧ ∀ q ∈ P, σ p < σ q → s < σ q) ∨
        ((∀ q ∈ P, σ q ≤ σ p) ∧ ∀ q ∈ P, s < σ q)} := by
  ext m
  constructor
  · intro hm
    have sph := (gapAfter_subset c r P p hm).1
    refine ⟨σ m, ⟨(hσ m sph).1, ?_⟩, (hσ m sph).2⟩
    rw [← mem_gapAfter_param hr hP σ hσ hp (hσ m sph).1, (hσ m sph).2]
    exact hm
  · rintro ⟨s, ⟨hs, h⟩, rfl⟩
    exact (mem_gapAfter_param hr hP σ hσ hp hs).2 h

include hP in
/-- Blueprint B2(ii): every gap is preconnected. -/
theorem gapAfter_isPreconnected_of_param (fin : P.Finite) {p : ℝ × ℝ} (hp : p ∈ P) :
    IsPreconnected (gapAfter c r P p) := by
  classical
  rw [gapAfter_eq_image hr hP σ hσ hp]
  have cont := (perimeterPoint_continuous c hr).continuousOn (s := univ)
  have hp8 := (hσ p (hP hp)).1
  by_cases above : ∃ q ∈ P, σ p < σ q
  · -- the next port in parameter order
    have finS : {q ∈ P | σ p < σ q}.Finite := fin.subset fun _ h => h.1
    obtain ⟨q, ⟨hq, hpq⟩, hmin⟩ := Set.exists_min_image {q ∈ P | σ p < σ q} σ finS above
    have hq8 := (hσ q (hP hq)).1
    have eq : {s ∈ Ico 0 (8 * r) | (σ p < s ∧ ∀ q ∈ P, σ p < σ q → s < σ q) ∨
        ((∀ q ∈ P, σ q ≤ σ p) ∧ ∀ q ∈ P, s < σ q)} = Ioo (σ p) (σ q) := by
      ext s
      constructor
      · rintro ⟨hs, h | h⟩
        · exact ⟨h.1, h.2 q hq hpq⟩
        · exact absurd (h.1 q hq) (not_le.mpr hpq)
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by linarith [hp8.1], by linarith [hq8.2]⟩, Or.inl ⟨h1, fun q' hq' hlt => ?_⟩⟩
        exact lt_of_lt_of_le h2 (hmin q' ⟨hq', hlt⟩)
    rw [eq]
    exact isPreconnected_Ioo.image _ (cont.mono (subset_univ _))
  · push Not at above
    obtain ⟨q₀, hq₀, hmin⟩ := Set.exists_min_image P σ fin ⟨p, hp⟩
    have hq8 := (hσ q₀ (hP hq₀)).1
    have eq : {s ∈ Ico 0 (8 * r) | (σ p < s ∧ ∀ q ∈ P, σ p < σ q → s < σ q) ∨
        ((∀ q ∈ P, σ q ≤ σ p) ∧ ∀ q ∈ P, s < σ q)} = Ioo (σ p) (8 * r) ∪ Ico 0 (σ q₀) := by
      ext s
      constructor
      · rintro ⟨hs, h | h⟩
        · exact Or.inl ⟨h.1, hs.2⟩
        · exact Or.inr ⟨hs.1, h.2 q₀ hq₀⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨by linarith [hp8.1], h2⟩, Or.inl ⟨h1, fun q hq hlt => absurd hlt (not_lt.mpr (above q hq))⟩⟩
        · exact ⟨⟨h1, by linarith [hq8.2]⟩, Or.inr ⟨above, fun q hq => lt_of_lt_of_le h2 (hmin q hq)⟩⟩
    rw [eq]
    rcases hq8.1.lt_or_eq with hpos | hzero
    · have corner : perimeterPoint c r (8 * r) ∈ perimeterPoint c r '' Ico 0 (σ q₀) :=
        ⟨0, ⟨le_rfl, hpos⟩, by rw [perimeterPoint_period c hr, perimeterPoint_zero c hr]⟩
      have split : perimeterPoint c r '' (Ioo (σ p) (8 * r) ∪ Ico 0 (σ q₀)) =
          perimeterPoint c r '' Ioc (σ p) (8 * r) ∪ perimeterPoint c r '' Ico 0 (σ q₀) := by
        rw [image_union]
        apply Subset.antisymm
        · exact union_subset_union_left _ (image_mono Ioo_subset_Ioc_self)
        · rintro x (⟨s, hs, rfl⟩ | h)
          · rcases hs.2.lt_or_eq with hlt | heq
            · exact Or.inl ⟨s, ⟨hs.1, hlt⟩, rfl⟩
            · exact Or.inr (heq ▸ corner)
          · exact Or.inr h
      rw [split]
      refine IsPreconnected.union (perimeterPoint c r (8 * r)) ⟨8 * r, ⟨hp8.2, le_rfl⟩, rfl⟩ corner
        (isPreconnected_Ioc.image _ (cont.mono (subset_univ _)))
        (isPreconnected_Ico.image _ (cont.mono (subset_univ _)))
    · rw [← hzero, Ico_self, union_empty]
      exact isPreconnected_Ioo.image _ (cont.mono (subset_univ _))

/-- A positive parameter margin around a port that excludes every other port,
also modulo the period, and is at most the radius. -/
theorem exists_gap_margin (fin : P.Finite) {p : ℝ × ℝ} (hp : p ∈ P) (hP : P ⊆ sphere c r) :
    ∃ ε > 0, ε ≤ r ∧ ∀ q ∈ P, q ≠ p →
      ε ≤ |σ q - σ p| ∧ ε ≤ |σ q - σ p - 8 * r| ∧ ε ≤ |σ q - σ p + 8 * r| := by
  classical
  let f : ℝ × ℝ → ℝ := fun q => min |σ q - σ p| (min |σ q - σ p - 8 * r| |σ q - σ p + 8 * r|)
  have pos : ∀ q ∈ P, q ≠ p → 0 < f q := by
    intro q hq hne
    have hq8 := (hσ q (hP hq)).1
    have hp8 := (hσ p (hP hp)).1
    have ne : σ q ≠ σ p := by
      intro h
      apply hne
      rw [← (hσ q (hP hq)).2, ← (hσ p (hP hp)).2, h]
    refine lt_min (abs_pos.mpr (sub_ne_zero.mpr ne)) (lt_min (abs_pos.mpr ?_) (abs_pos.mpr ?_))
    · linarith [hq8.2, hp8.1]
    · linarith [hq8.1, hp8.2]
  by_cases hne : (P \ {p}).Nonempty
  · obtain ⟨q, hq, hmin⟩ := Set.exists_min_image (P \ {p}) f (fin.subset diff_subset) hne
    refine ⟨min r (f q), lt_min hr (pos q hq.1 hq.2), min_le_left _ _, fun q' hq' hne' => ?_⟩
    have h := hmin q' ⟨hq', hne'⟩
    have := min_le_right r (f q)
    exact ⟨by linarith [min_le_left |σ q' - σ p| (min |σ q' - σ p - 8 * r| |σ q' - σ p + 8 * r|)],
      by linarith [min_le_right |σ q' - σ p| (min |σ q' - σ p - 8 * r| |σ q' - σ p + 8 * r|),
        min_le_left |σ q' - σ p - 8 * r| |σ q' - σ p + 8 * r|],
      by linarith [min_le_right |σ q' - σ p| (min |σ q' - σ p - 8 * r| |σ q' - σ p + 8 * r|),
        min_le_right |σ q' - σ p - 8 * r| |σ q' - σ p + 8 * r|]⟩
  · refine ⟨r, hr, le_rfl, fun q hq hne' => ?_⟩
    exact (hne ⟨q, hq, hne'⟩).elim

include hP in
/-- Blueprint B4, parameter form, right side: parameters just above the port's
parameter land in the gap after the port. -/
theorem param_mem_gapAfter_right (fin : P.Finite) {p : ℝ × ℝ} (hp : p ∈ P) {ε : ℝ}
    (hε : ∀ q ∈ P, q ≠ p → ε ≤ |σ q - σ p|) {s : ℝ} (hs : s ∈ Ico 0 (8 * r))
    (h1 : σ p < s) (h2 : s < σ p + ε) : perimeterPoint c r s ∈ gapAfter c r P p := by
  rw [mem_gapAfter_param hr hP σ hσ hp hs]
  refine Or.inl ⟨h1, fun q hq hlt => ?_⟩
  have ne : q ≠ p := fun h => (lt_irrefl _ (h ▸ hlt))
  have := hε q hq ne
  rw [abs_of_pos (sub_pos.mpr hlt)] at this
  linarith

include hP in
/-- Blueprint B4, parameter form, wrapped right side: when the port is at the
end of the period, parameters just after the corner land in its gap. -/
theorem param_mem_gapAfter_right_wrap (fin : P.Finite) {p : ℝ × ℝ} (hp : p ∈ P) {ε : ℝ}
    (hεr : ε ≤ r)
    (hε : ∀ q ∈ P, q ≠ p → ε ≤ |σ q - σ p| ∧ ε ≤ |σ q - σ p + 8 * r|) {s : ℝ}
    (hs : s ∈ Ico 0 (8 * r)) (h2 : s < σ p - 8 * r + ε) :
    perimeterPoint c r s ∈ gapAfter c r P p := by
  rw [mem_gapAfter_param hr hP σ hσ hp hs]
  have hp8 := (hσ p (hP hp)).1
  refine Or.inr ⟨fun q hq => ?_, fun q hq => ?_⟩
  · by_contra hlt
    push Not at hlt
    have ne : q ≠ p := fun h => (lt_irrefl _ (h ▸ hlt))
    have := (hε q hq ne).1
    rw [abs_of_pos (sub_pos.mpr hlt)] at this
    have hq8 := (hσ q (hP hq)).1
    linarith [hs.1, hq8.2]
  · by_contra hle
    push Not at hle
    have hq8 := (hσ q (hP hq)).1
    by_cases ne : q = p
    · subst ne
      linarith [hs.1]
    · have := (hε q hq ne).2
      rw [abs_of_pos (by linarith [hq8.1, hp8.2])] at this
      linarith

include hP in
/-- Blueprint B4, parameter form, left side: parameters just below the port's
parameter land in the gap after its predecessor. -/
theorem param_mem_gapAfter_left (fin : P.Finite) {p q : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P)
    (succ : IsKeySucc c r P q p) {ε : ℝ}
    (hε : ∀ q' ∈ P, q' ≠ p → ε ≤ |σ q' - σ p|) {s : ℝ} (hs : s ∈ Ico 0 (8 * r))
    (h1 : σ p - ε < s) (h2 : s < σ p) : perimeterPoint c r s ∈ gapAfter c r P q := by
  rw [mem_gapAfter_param hr hP σ hσ hq hs]
  have K := fun (a b : ℝ × ℝ) (ha : a ∈ P) (hb : b ∈ P) => key_lt_key hr σ hσ (hP ha) (hP hb)
  have K' := fun (a b : ℝ × ℝ) (ha : a ∈ P) (hb : b ∈ P) => key_le_key hr σ hσ (hP ha) (hP hb)
  rcases succ with ⟨hlt, least⟩ | ⟨hmax, hmin⟩
  · rw [K q p hq hp] at hlt
    have ne : q ≠ p := fun h => (lt_irrefl _ (h ▸ hlt))
    have := hε q hq ne
    rw [abs_of_neg (sub_neg.mpr hlt)] at this
    refine Or.inl ⟨by linarith, fun q' hq' hlt' => ?_⟩
    have := (K' p q' hp hq').1 (least q' hq' ((K q q' hq hq').2 hlt'))
    linarith
  · refine Or.inr ⟨fun q' hq' => (K' q' q hq' hq).1 (hmax q' hq'), fun q' hq' => ?_⟩
    have := (K' p q' hp hq').1 (hmin q' hq')
    linarith

include hP in
/-- Blueprint B4, parameter form, wrapped left side: when the port is at the
start of the period, parameters just before the corner land in the gap after
its predecessor. -/
theorem param_mem_gapAfter_left_wrap (fin : P.Finite) {p q : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P)
    (succ : IsKeySucc c r P q p) {ε : ℝ} (hεr : ε ≤ r)
    (hε : ∀ q' ∈ P, q' ≠ p → ε ≤ |σ q' - σ p| ∧ ε ≤ |σ q' - σ p - 8 * r|) {s : ℝ}
    (hs : s ∈ Ico 0 (8 * r)) (h1 : σ p + 8 * r - ε < s) :
    perimeterPoint c r s ∈ gapAfter c r P q := by
  rw [mem_gapAfter_param hr hP σ hσ hq hs]
  have K := fun (a b : ℝ × ℝ) (ha : a ∈ P) (hb : b ∈ P) => key_lt_key hr σ hσ (hP ha) (hP hb)
  have K' := fun (a b : ℝ × ℝ) (ha : a ∈ P) (hb : b ∈ P) => key_le_key hr σ hσ (hP ha) (hP hb)
  have hp8 := (hσ p (hP hp)).1
  have hq8 := (hσ q (hP hq)).1
  rcases succ with ⟨hlt, _⟩ | ⟨hmax, _⟩
  · exfalso
    rw [K q p hq hp] at hlt
    have ne : q ≠ p := fun h => (lt_irrefl _ (h ▸ hlt))
    have := (hε q hq ne).1
    rw [abs_of_neg (sub_neg.mpr hlt)] at this
    linarith [hs.2, hq8.1]
  · refine Or.inl ⟨?_, fun q' hq' hlt' => ?_⟩
    · by_cases ne : q = p
      · subst ne
        linarith [hs.2]
      · have := (hε q hq ne).2
        rw [abs_of_neg (by linarith [hq8.2, hp8.1])] at this
        linarith
    · exact absurd hlt' (not_lt.mpr ((K' q' q hq' hq).1 (hmax q' hq')))

end Param

/-- Choose arclength parameters for perimeter points. -/
theorem exists_perimeter_param (c : ℝ × ℝ) (hr : 0 < r) :
    ∃ σ : ℝ × ℝ → ℝ, ∀ m ∈ sphere c r, σ m ∈ Ico 0 (8 * r) ∧ perimeterPoint c r (σ m) = m := by
  have : ∀ m : ℝ × ℝ, ∃ s : ℝ, m ∈ sphere c r → s ∈ Ico 0 (8 * r) ∧ perimeterPoint c r s = m := by
    intro m
    by_cases hm : m ∈ sphere c r
    · obtain ⟨s, hs, h⟩ := perimeterPoint_surj c hr hm
      exact ⟨s, fun _ => ⟨hs, h⟩⟩
    · exact ⟨0, fun h => (hm h).elim⟩
  choose σ hσ using this
  exact ⟨σ, hσ⟩

/-- Blueprint B2(ii): every gap after a port is preconnected. -/
theorem gapAfter_isPreconnected (hr : 0 < r) (hP : P ⊆ sphere c r) (fin : P.Finite)
    {p : ℝ × ℝ} (hp : p ∈ P) : IsPreconnected (gapAfter c r P p) := by
  obtain ⟨σ, hσ⟩ := exists_perimeter_param c hr
  exact gapAfter_isPreconnected_of_param hr hP σ hσ fin hp

/-- Blueprint B4 (`sphere_near_port`): near a port the perimeter consists of the
port and points of its two adjacent gaps. Here `q` is the port whose gap ends at
`p`, so that `p` is the key successor of `q`. -/
theorem gapAfter_near_port (hr : 0 < r) (hP : P ⊆ sphere c r) (fin : P.Finite)
    {p q : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P) (succ : IsKeySucc c r P q p) :
    ∃ η > 0, sphere c r ∩ ball p η ⊆ gapAfter c r P q ∪ {p} ∪ gapAfter c r P p := by
  obtain ⟨σ, hσ⟩ := exists_perimeter_param c hr
  obtain ⟨ε, hε, hεr, margin⟩ := exists_gap_margin hr σ hσ fin hp hP
  have hp8 := (hσ p (hP hp)).1
  obtain ⟨η, hη, near⟩ := perimeterPoint_local c hr hp8 hε
  refine ⟨η, hη, ?_⟩
  rintro m ⟨hm, hd⟩
  rw [mem_ball, ← (hσ p (hP hp)).2] at hd
  obtain ⟨s, hs, rfl, close⟩ := near m hm hd
  rcases close with h | h | h
  · rw [abs_lt] at h
    rcases lt_trichotomy s (σ p) with hlt | heq | hgt
    · exact Or.inl (Or.inl (param_mem_gapAfter_left hr hP σ hσ fin hp hq succ
        (fun q' hq' hne => (margin q' hq' hne).1) hs (by linarith) hlt))
    · rw [heq, (hσ p (hP hp)).2]
      exact Or.inl (Or.inr rfl)
    · exact Or.inr (param_mem_gapAfter_right hr hP σ hσ fin hp
        (fun q' hq' hne => (margin q' hq' hne).1) hs hgt (by linarith))
  · rw [abs_lt] at h
    exact Or.inl (Or.inl (param_mem_gapAfter_left_wrap hr hP σ hσ fin hp hq succ hεr
      (fun q' hq' hne => ⟨(margin q' hq' hne).1, (margin q' hq' hne).2.1⟩) hs (by linarith)))
  · rw [abs_lt] at h
    exact Or.inr (param_mem_gapAfter_right_wrap hr hP σ hσ fin hp hεr
      (fun q' hq' hne => ⟨(margin q' hq' hne).1, (margin q' hq' hne).2.2⟩) hs (by linarith))

/-- Blueprint B2(iv), first half: a port lies in the closure of the gap after it. -/
theorem mem_closure_gapAfter_self (hr : 0 < r) (hP : P ⊆ sphere c r) (fin : P.Finite)
    {p : ℝ × ℝ} (hp : p ∈ P) : p ∈ closure (gapAfter c r P p) := by
  obtain ⟨σ, hσ⟩ := exists_perimeter_param c hr
  obtain ⟨ε, hε, _, margin⟩ := exists_gap_margin hr σ hσ fin hp hP
  have hp8 := (hσ p (hP hp)).1
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨θ, hθ, cont⟩ := Metric.continuousAt_iff.mp
    ((perimeterPoint_continuous c hr).continuousAt (x := σ p)) δ hδ
  have gap : 0 < 8 * r - σ p := sub_pos.mpr hp8.2
  set u := min (min θ ε) (8 * r - σ p) / 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < θ := by
    have := min_le_left (min θ ε) (8 * r - σ p)
    have := min_le_left θ ε
    linarith
  have hu2 : u < ε := by
    have := min_le_left (min θ ε) (8 * r - σ p)
    have := min_le_right θ ε
    linarith
  have hu3 : u < 8 * r - σ p := by
    have := min_le_right (min θ ε) (8 * r - σ p)
    linarith
  refine ⟨perimeterPoint c r (σ p + u), param_mem_gapAfter_right hr hP σ hσ fin hp
    (fun q' hq' hne => (margin q' hq' hne).1) ⟨by linarith [hp8.1], by linarith⟩
    (by linarith) (by linarith), ?_⟩
  have key := cont (x := σ p + u) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu0]
    exact hu1)
  rwa [(hσ p (hP hp)).2, dist_comm] at key

/-- Blueprint B2(iv), second half: a port lies in the closure of the gap after
its predecessor, the gap that ends at it. -/
theorem mem_closure_gapAfter_pred (hr : 0 < r) (hP : P ⊆ sphere c r) (fin : P.Finite)
    {p q : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P) (succ : IsKeySucc c r P q p) :
    p ∈ closure (gapAfter c r P q) := by
  obtain ⟨σ, hσ⟩ := exists_perimeter_param c hr
  obtain ⟨ε, hε, hεr, margin⟩ := exists_gap_margin hr σ hσ fin hp hP
  have hp8 := (hσ p (hP hp)).1
  rw [Metric.mem_closure_iff]
  intro δ hδ
  rcases hp8.1.lt_or_eq with hpos | hzero
  · obtain ⟨θ, hθ, cont⟩ := Metric.continuousAt_iff.mp
      ((perimeterPoint_continuous c hr).continuousAt (x := σ p)) δ hδ
    set u := min (min θ ε) (σ p) / 2 with hu
    have hu0 : 0 < u := by positivity
    have hu1 : u < θ := by
      have := min_le_left (min θ ε) (σ p)
      have := min_le_left θ ε
      linarith
    have hu2 : u < ε := by
      have := min_le_left (min θ ε) (σ p)
      have := min_le_right θ ε
      linarith
    have hu3 : u < σ p := by
      have := min_le_right (min θ ε) (σ p)
      linarith
    refine ⟨perimeterPoint c r (σ p - u), param_mem_gapAfter_left hr hP σ hσ fin hp hq succ
      (fun q' hq' hne => (margin q' hq' hne).1) ⟨by linarith, by linarith [hp8.2]⟩
      (by linarith) (by linarith), ?_⟩
    have key := cont (x := σ p - u) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu0]
      exact hu1)
    rwa [(hσ p (hP hp)).2, dist_comm] at key
  · -- the port is the bottom-left corner: approach it from the end of the period
    obtain ⟨θ, hθ, cont⟩ := Metric.continuousAt_iff.mp
      ((perimeterPoint_continuous c hr).continuousAt (x := 8 * r)) δ hδ
    set u := min θ ε / 2 with hu
    have hu0 : 0 < u := by positivity
    have hu1 : u < θ := by
      have := min_le_left θ ε
      linarith
    have hu2 : u < ε := by
      have := min_le_right θ ε
      linarith
    have corner : perimeterPoint c r (8 * r) = p := by
      rw [perimeterPoint_period c hr, ← perimeterPoint_zero c hr, hzero, (hσ p (hP hp)).2]
    refine ⟨perimeterPoint c r (8 * r - u), param_mem_gapAfter_left_wrap hr hP σ hσ fin hp hq succ
      hεr (fun q' hq' hne => ⟨(margin q' hq' hne).1, (margin q' hq' hne).2.1⟩)
      ⟨by linarith, by linarith⟩ (by rw [← hzero]; linarith), ?_⟩
    have key := cont (x := 8 * r - u) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu0]
      exact hu1)
    rwa [corner, dist_comm] at key

/-- Blueprint B2(i): every gap after a port is nonempty. -/
theorem gapAfter_nonempty (hr : 0 < r) (hP : P ⊆ sphere c r) (fin : P.Finite)
    {p : ℝ × ℝ} (hp : p ∈ P) : (gapAfter c r P p).Nonempty :=
  closure_nonempty_iff.mp ⟨p, mem_closure_gapAfter_self hr hP fin hp⟩

end FractionalPlanar.Recursion
