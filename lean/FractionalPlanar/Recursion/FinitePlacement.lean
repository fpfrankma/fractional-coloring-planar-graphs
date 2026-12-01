import FractionalPlanar.Recursion.ThinTriangle
import Mathlib.Data.Fintype.Prod

/-! # Placement in a finite straight-line drawing -/

namespace FractionalPlanar.Recursion

open Set

/-- A base, seen from one of its endpoints. Reversing the base leaves the
displacement vector and triangle unchanged. -/
def BaseFrom (p q x y : Point) : Prop :=
  (p = x ∧ q = y) ∨ (p = y ∧ q = x)

private theorem BaseFrom.triangle_eq {p q x y : Point} (h : BaseFrom p q x y)
    (n : Point) (ε : ℝ) : thinTriangle p q n ε = thinTriangle x y n ε := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact thinTriangle_symm ..

/-- Two closed base segments are disjoint or meet only at a shared endpoint.
This is a local straight-line drawing condition. It does not assert any
equivalence with planarity of a topological graph realization. -/
def ProperBasePair (p q r s : Point) : Prop :=
  Disjoint (segment ℝ p q) (segment ℝ r s) ∨
  ∃ x y z, BaseFrom p q x y ∧ BaseFrom r s x z ∧
    y ≠ x ∧ z ≠ x ∧ segment ℝ x y ∩ segment ℝ x z ⊆ {x}

/-- A simultaneous placement has no intersection away from common endpoints. -/
def EndpointOnly (p q r s : Point) (A B : Set Point) : Prop :=
  A ∩ B ⊆ ({p, q} : Set Point) ∩ {r, s}

private theorem BaseFrom.mem_ends {p q x y : Point} (h : BaseFrom p q x y) :
    x ∈ ({p, q} : Set Point) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem ProperBasePair.endpoint_only {p q r s n m : Point}
    (h : ProperBasePair p q r s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ,
      EndpointOnly p q r s (thinTriangle p q n ε) (thinTriangle r s m ε) := by
  rcases h with h | ⟨x, y, z, hx, hz, hy, hz', hmeet⟩
  · obtain ⟨δ, hδ, hguard⟩ := thinTriangle_disjoint (n := n) (m := m) h
    exact ⟨δ, hδ, fun ε hε _ hp => False.elim (Set.disjoint_left.mp (hguard ε hε) hp.1 hp.2)⟩
  · obtain ⟨δ, hδ, hguard⟩ := thinTriangle_shared (n := n) (m := m) hy hz' hmeet
    refine ⟨δ, hδ, fun ε hε w hw => ?_⟩
    have hw' : w = x := hguard ε hε ⟨hx.triangle_eq n ε ▸ hw.1, hz.triangle_eq m ε ▸ hw.2⟩
    exact hw'.symm ▸ ⟨hx.mem_ends, hz.mem_ends⟩

private theorem finite_width {I : Type*} (S : Finset I) (P : I → ℝ → Prop)
    (h : ∀ i ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ, P i ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ, ∀ i ∈ S, P i ε := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a, ha, hpa⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨b, hb, hpb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨min a b, lt_min ha hb, fun ε hε j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hpa ε ⟨(neg_le_neg (min_le_left ..)).trans_lt hε.1, hε.2.trans_le (min_le_left ..)⟩
    · exact hpb ε ⟨(neg_le_neg (min_le_right ..)).trans_lt hε.1, hε.2.trans_le (min_le_right ..)⟩ j hj

/-- A displacement normal to the base, of length equal to the base length.
Zero direction is used for segments that remain in the drawing. -/
noncomputable def baseNormal (p q : Point) : Point :=
  (p.2 - q.2, q.1 - p.1)

/-- The third corner of the triangle for a prescribed displacement. -/
noncomputable def thinApex (p q n : Point) (ε : ℝ) : Point :=
  (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q + ε • n

private theorem baseNormal_nondegenerate {p q : Point} (hpq : p ≠ q)
    {ε : ℝ} (hε : 0 < ε) :
    let a := thinApex p q (baseNormal p q) ε
    0 < (q.1 - p.1) * (a.2 - p.2) - (q.2 - p.2) * (a.1 - p.1) := by
  have hs : 0 < (q.1 - p.1)^2 + (q.2 - p.2)^2 := by
    by_contra! h
    have h₁ : q.1 - p.1 = 0 := by
      by_contra hn
      have := sq_pos_of_ne_zero hn
      linarith [sq_nonneg (q.2 - p.2)]
    have h₂ : q.2 - p.2 = 0 := by
      by_contra hn
      have := sq_pos_of_ne_zero hn
      linarith [sq_nonneg (q.1 - p.1)]
    exact hpq (Prod.ext (by linarith) (by linarith))
  change 0 < (q.1 - p.1) * ((1/2)*p.2 + (1/2)*q.2 + ε*(q.1-p.1) - p.2) -
    (q.2 - p.2) * ((1/2)*p.1 + (1/2)*q.1 + ε*(p.2-q.2) - p.1)
  convert mul_pos hε hs using 1 <;> ring

private theorem thinTriangle_supported {p q n : Point}
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hs : 0 < p.2 + q.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ, ∀ z ∈ thinTriangle p q n ε,
      z ≠ p → z ≠ q → 0 < z.2 := by
  let δ := (p.2 + q.2) / (2 * (|n.2| + 1))
  have hden : 0 < 2 * (|n.2| + 1) := by positivity
  have hδ : 0 < δ := div_pos hs hden
  refine ⟨δ, hδ, fun ε hε z hz hzp hzq => ?_⟩
  have habs : |ε| < δ := abs_lt.mpr hε
  have hεn : |ε * n.2| < (p.2 + q.2) / 2 := by
    rw [abs_mul]
    have hmul := (lt_div_iff₀ hden).mp habs
    nlinarith only [hmul, abs_nonneg ε]
  have hapex : 0 < (p.2 + q.2) / 2 + ε * n.2 := by
    linarith only [hεn, neg_abs_le (ε * n.2)]
  obtain ⟨t, ht, c, hc, hct, hcu, rfl⟩ := hz
  have htpos : 0 < t := by
    rcases ht.1.eq_or_lt with ht0 | h
    · have hc0 : c = 0 := by linarith [hc.1]
      exact False.elim (hzp (by simp [← ht0, hc0]))
    · exact h
  have htu : t < 1 := by
    rcases ht.2.eq_or_lt with ht1 | h
    · have hc0 : c = 0 := by linarith [hc.1]
      exact False.elim (hzq (by simp [ht1, hc0]))
    · exact h
  change 0 < (1-t) * p.2 + t * q.2 + (ε*c) * n.2
  rcases hc.1.eq_or_lt with hc0 | hcpos
  · rw [← hc0, mul_zero, zero_mul, add_zero]
    rcases hp.eq_or_lt with hp0 | hp'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hp)
        (mul_pos htpos (by linarith))
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hp') (mul_nonneg htpos.le hq)
  · have h₁ : 0 ≤ (1-t-c/2) * p.2 := mul_nonneg (by linarith) hp
    have h₂ : 0 ≤ (t-c/2) * q.2 := mul_nonneg (by linarith) hq
    have h₃ := mul_pos hcpos hapex
    linarith only [h₁, h₂, h₃, show
      (1-t) * p.2 + t * q.2 + (ε*c) * n.2 =
      (1-t-c/2) * p.2 + (t-c/2) * q.2 + c * ((p.2+q.2)/2 + ε*n.2) by ring]

-- “Finiteness therefore permits a single positive width small enough that the attachment
-- triangles meet the remaining drawing, and each other, only at intended terminals.”
-- “Choose the displacement small enough to preserve the strict side of the parent terminal line.”
theorem finite_thinTriangle_placement {V E : Type*} [Fintype V] [Fintype E]
    (pos : V → Point) (left right : E → V) (attach : E → Bool)
    (hbase : ∀ e, pos (left e) ≠ pos (right e))
    (hpair : ∀ e f, e ≠ f →
      ProperBasePair (pos (left e)) (pos (right e)) (pos (left f)) (pos (right f)))
    (hvertex : ∀ e v, v ≠ left e → v ≠ right e →
      pos v ∉ segment ℝ (pos (left e)) (pos (right e)))
    (hside : ∀ e, attach e = true →
      0 ≤ (pos (left e)).2 ∧ 0 ≤ (pos (right e)).2 ∧ 0 < (pos (left e)).2 + (pos (right e)).2) :
    let p := fun e => pos (left e)
    let q := fun e => pos (right e)
    let n := fun e => if attach e then baseNormal (p e) (q e) else 0
    let T := fun ε e => thinTriangle (p e) (q e) (n e) ε
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      (∀ e f, e ≠ f → EndpointOnly (p e) (q e) (p f) (q f) (T ε e) (T ε f)) ∧
      (∀ e v, v ≠ left e → v ≠ right e → pos v ∉ T ε e) ∧
      (∀ e, attach e = false → T ε e = segment ℝ (p e) (q e)) ∧
      (∀ e, attach e = true → ∀ z ∈ T ε e, z ≠ p e → z ≠ q e → 0 < z.2) ∧
      (∀ e, attach e = true → let a := thinApex (p e) (q e) (n e) ε
        0 < ((q e).1 - (p e).1) * (a.2 - (p e).2) -
            ((q e).2 - (p e).2) * (a.1 - (p e).1)) := by
  classical
  dsimp only
  let p := fun e => pos (left e)
  let q := fun e => pos (right e)
  let n := fun e => if attach e then baseNormal (p e) (q e) else 0
  let T := fun ε e => thinTriangle (p e) (q e) (n e) ε
  obtain ⟨a, ha, hpa⟩ := finite_width (Finset.univ : Finset (E × E))
    (fun ef ε => ef.1 ≠ ef.2 → EndpointOnly (p ef.1) (q ef.1) (p ef.2) (q ef.2)
      (T ε ef.1) (T ε ef.2)) (by
        rintro ⟨e,f⟩ _
        by_cases h : e = f
        · exact ⟨1, one_pos, fun _ _ h' => (h' h).elim⟩
        · obtain ⟨δ, hδ, hp⟩ := (hpair e f h).endpoint_only (n := n e) (m := n f)
          exact ⟨δ, hδ, fun ε hε _ => hp ε hε⟩)
  obtain ⟨b, hb, hpb⟩ := finite_width (Finset.univ : Finset (E × V))
    (fun ev ε => ev.2 ≠ left ev.1 → ev.2 ≠ right ev.1 → pos ev.2 ∉ T ε ev.1) (by
      rintro ⟨e,v⟩ _
      by_cases hv : v ≠ left e ∧ v ≠ right e
      · have hd : Disjoint (segment ℝ (p e) (q e)) (segment ℝ (pos v) (pos v)) := by
          simpa [segment_same, Set.disjoint_singleton_right] using hvertex e v hv.1 hv.2
        obtain ⟨δ, hδ, hd'⟩ := thinTriangle_disjoint (n := n e) (m := 0) hd
        refine ⟨δ, hδ, fun ε hε _ _ hmem => Set.disjoint_left.mp (hd' ε hε) hmem ?_⟩
        simp [segment_same]
      · exact ⟨1, one_pos, fun _ _ hl hr => (hv ⟨hl, hr⟩).elim⟩)
  obtain ⟨c, hc, hpc⟩ := finite_width (Finset.univ : Finset E)
    (fun e ε => attach e = true → ∀ z ∈ T ε e, z ≠ p e → z ≠ q e → 0 < z.2) (by
      intro e _
      by_cases h : attach e = true
      · obtain ⟨hp, hq, hs⟩ := hside e h
        obtain ⟨δ, hδ, hguard⟩ := thinTriangle_supported (n := n e) hp hq hs
        exact ⟨δ, hδ, fun ε hε _ => hguard ε hε⟩
      · exact ⟨1, one_pos, fun _ _ h' => (h h').elim⟩)
  refine ⟨min a (min b c), lt_min ha (lt_min hb hc), fun ε hε hbound => ?_⟩
  have ia : ε ∈ Ioo (-a) a := ⟨by linarith, hbound.trans_le (min_le_left ..)⟩
  have ib : ε ∈ Ioo (-b) b := ⟨by linarith,
    hbound.trans_le ((min_le_right ..).trans (min_le_left ..))⟩
  have ic : ε ∈ Ioo (-c) c := ⟨by linarith,
    hbound.trans_le ((min_le_right ..).trans (min_le_right ..))⟩
  refine ⟨fun e f => hpa ε ia (e,f) (Finset.mem_univ _),
    fun e v => hpb ε ib (e,v) (Finset.mem_univ _), ?_,
    (fun e => hpc ε ic e (Finset.mem_univ _)), ?_⟩
  · intro e he
    simp [he]
  · intro e he
    simpa [he] using baseNormal_nondegenerate (hbase e) hε

end FractionalPlanar.Recursion
