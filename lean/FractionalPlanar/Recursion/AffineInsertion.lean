import FractionalPlanar.Recursion.SegmentCertificate

/-! # Affine placement into the reserved triangle -/

namespace FractionalPlanar.Recursion

open Set

/-- Affine map from the normalized triangle to the triangle with corners p,q,a. -/
noncomputable def intoTriangle (p q a : Point) (z : Point) : Point :=
  p + (z.1 - z.2 / 2) • (q - p) + z.2 • (a - p)

private theorem intoTriangle_blend (p q a r s : Point) (t : ℝ) :
    intoTriangle p q a ((1-t) • r + t • s) =
      (1-t) • intoTriangle p q a r + t • intoTriangle p q a s := by
  apply Prod.ext <;> simp [intoTriangle, Prod.smul_def, smul_eq_mul] <;> ring

private theorem intoTriangle_injective {p q a : Point} (h : orient p q a ≠ 0) :
    Function.Injective (intoTriangle p q a) := by
  intro z w he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [intoTriangle, Prod.smul_def, smul_eq_mul] at hx hy
  have hd : (z.2 - w.2) * orient p q a = 0 := by
    unfold orient
    linear_combination (q.1 - p.1) * hy - (q.2 - p.2) * hx
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right h)
  have hu : (z.1 - w.1) * orient p q a = 0 := by
    rw [hv] at hx hy
    unfold orient
    linear_combination (a.2 - p.2) * hx - (a.1 - p.1) * hy
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right h)) hv

/-- Positive barycentric coordinates describe the usual open interior of a
nondegenerate triangle. The proofs here use the inequalities directly. -/
def triangleInterior (p q a : Point) : Set Point :=
  {z | ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ b + c < 1 ∧ z = p + b • (q-p) + c • (a-p)}

private theorem base_thinTriangle (p q n : Point) (ε : ℝ) :
    segment ℝ p q ⊆ thinTriangle p q n ε := by
  rw [segment_eq_image]
  rintro z ⟨t, ht, rfl⟩
  exact ⟨t, ht, 0, ⟨le_rfl, zero_le_one⟩, by linarith [ht.1],
    by linarith [ht.2], by simp⟩

private theorem interior_thinTriangle {p q n : Point} {ε : ℝ} :
    triangleInterior p q (thinApex p q n ε) ⊆ thinTriangle p q n ε := by
  rintro z ⟨b, c, hb, hc, hbc, rfl⟩
  refine ⟨b+c/2, ⟨by linarith, by linarith⟩, c, ⟨hc.le, by linarith⟩,
    by linarith, by linarith, ?_⟩
  apply Prod.ext <;> simp [thinApex, Prod.smul_def, smul_eq_mul] <;> ring

-- “An affine map now fits the patch to the requested triangle.”
-- “Convexity keeps its open edges inside its triangle, since neither patch has
-- an edge joining its terminals.”
theorem affine_insertion {p q n : Point} {ε : ℝ}
    (h : orient p q (thinApex p q n ε) ≠ 0) :
    let a := thinApex p q n ε
    let f := intoTriangle p q a
    Function.Injective f ∧ f (0, 0) = p ∧ f (1, 0) = q ∧
      (∀ r s, f '' segment ℝ r s = segment ℝ (f r) (f s)) ∧
      (∀ z ∈ openTriangle, f z ∈ triangleInterior p q a) ∧
      (∀ r s, r ∈ openTriangle → (s ∈ openTriangle ∨ s = (0,0) ∨ s = (1,0)) →
        openSegment ℝ (f r) (f s) ⊆ triangleInterior p q a) ∧
      (∀ r s, r ∈ openTriangle → (s ∈ openTriangle ∨ s = (0,0) ∨ s = (1,0)) →
        segment ℝ (f r) (f s) ⊆ thinTriangle p q n ε) := by
  dsimp only
  let a := thinApex p q n ε
  let f := intoTriangle p q a
  have hin : ∀ z ∈ openTriangle, f z ∈ triangleInterior p q a := by
    intro z hz
    change 0 < z.2 ∧ z.2/2 < z.1 ∧ z.1 < 1-z.2/2 at hz
    exact ⟨z.1-z.2/2, z.2, by linarith [hz.2.1], hz.1, by linarith [hz.2.2], rfl⟩
  have hleft : f (0,0) = p := by simp [f, intoTriangle]
  have hright : f (1,0) = q := by
    apply Prod.ext <;> simp [f, intoTriangle] <;> ring
  have hopen : ∀ r s, r ∈ openTriangle → (s ∈ openTriangle ∨ s = (0,0) ∨ s = (1,0)) →
      openSegment ℝ (f r) (f s) ⊆ triangleInterior p q a := by
    intro r s hr hs w hw
    rw [openSegment_eq_image] at hw
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hw
    change (1-t) • f r + t • f s ∈ triangleInterior p q a
    have hblend : f ((1-t) • r + t • s) = (1-t) • f r + t • f s :=
      intoTriangle_blend p q a r s t
    rw [← hblend]
    apply hin
    change 0 < (1-t)*r.2 + t*s.2 ∧
      ((1-t)*r.2 + t*s.2)/2 < (1-t)*r.1 + t*s.1 ∧
      (1-t)*r.1 + t*s.1 < 1-((1-t)*r.2 + t*s.2)/2
    change 0 < r.2 ∧ r.2/2 < r.1 ∧ r.1 < 1-r.2/2 at hr
    have hs' : 0 ≤ s.2 ∧ s.2/2 ≤ s.1 ∧ s.1 ≤ 1-s.2/2 := by
      rcases hs with hs | rfl | rfl
      · exact ⟨hs.1.le, hs.2.1.le, hs.2.2.le⟩
      all_goals norm_num
    have ht₀ : 0 < 1-t := sub_pos.mpr ht'
    refine ⟨add_pos_of_pos_of_nonneg (mul_pos ht₀ hr.1) (mul_nonneg ht.le hs'.1), ?_, ?_⟩
    · nlinarith only [mul_pos ht₀ (sub_pos.mpr hr.2.1),
        mul_nonneg ht.le (sub_nonneg.mpr hs'.2.1)]
    · nlinarith only [mul_pos ht₀ (sub_pos.mpr hr.2.2),
        mul_nonneg ht.le (sub_nonneg.mpr hs'.2.2)]
  refine ⟨intoTriangle_injective h, hleft, hright, ?_, hin, hopen, ?_⟩
  · intro r s
    rw [segment_eq_image, segment_eq_image, Set.image_image]
    exact Set.image_congr (fun _ _ => intoTriangle_blend ..)
  · intro r s hr hs
    have hl := interior_thinTriangle (hin r hr)
    have hrightMem : f s ∈ thinTriangle p q n ε := by
      rcases hs with hs' | rfl | rfl
      · exact interior_thinTriangle (hin s hs')
      · rw [hleft]
        exact base_thinTriangle p q n ε (left_mem_segment ℝ p q)
      · rw [hright]
        exact base_thinTriangle p q n ε (right_mem_segment ℝ p q)
    exact (openSegment_subset_iff_segment_subset hl hrightMem).mp
      ((hopen r s hr hs).trans interior_thinTriangle)

end FractionalPlanar.Recursion
