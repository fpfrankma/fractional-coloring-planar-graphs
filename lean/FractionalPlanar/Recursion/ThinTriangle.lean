import FractionalPlanar.Recursion.ProjectiveDrawing
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module

/-! # Simultaneous thin-triangle placement -/

namespace FractionalPlanar.Recursion

open Set

/-- Closed triangle over pq with apex the midpoint plus ε • n.
The parameters t,c give barycentric weights 1-t-c/2, t-c/2, c.
At zero displacement the same formula describes a segment. -/
def thinTriangle (p q n : Point) (ε : ℝ) : Set Point :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ c ∈ Icc (0 : ℝ) 1,
    c ≤ 2 * t ∧ c ≤ 2 * (1 - t) ∧ z = (1 - t) • p + t • q + (ε * c) • n}

-- “The four indirect spokes serve as temporary attachment bases.” A retained
-- segment has zero displacement and is represented by the original base.
@[simp] theorem thinTriangle_zeroDirection (p q : Point) (ε : ℝ) :
    thinTriangle p q 0 ε = segment ℝ p q := by
  rw [segment_eq_image]
  ext z
  constructor
  · rintro ⟨t, ht, c, _, _, _, rfl⟩
    exact ⟨t, ht, by simp⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, 0, ⟨le_rfl, zero_le_one⟩, by linarith [ht.1],
      by linarith [ht.2], by simp⟩

-- “At a shared endpoint, use a wedge ...” The same triangle can be viewed
-- from either end of the base with the displacement kept fixed.
theorem thinTriangle_symm (p q n : Point) (ε : ℝ) :
    thinTriangle p q n ε = thinTriangle q p n ε := by
  have incl (p q : Point) : thinTriangle p q n ε ⊆ thinTriangle q p n ε := by
    rintro z ⟨t, ht, c, hc, h₁, h₂, rfl⟩
    refine ⟨1-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, c, hc, h₂, ?_, ?_⟩
    · linarith
    · module
  exact Subset.antisymm (incl p q) (incl q p)

private theorem segment_param (p q : Point) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1-t) • p + t • q ∈ segment ℝ p q := by
  rw [segment_eq_image]
  exact ⟨t, ht, rfl⟩

private theorem positive_tube {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : ℝ × X → Point} (hf : Continuous f)
    (h : ∀ x ∈ K, f (0, x) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ, ∀ x ∈ K, f (ε, x) ≠ 0 := by
  let U : Set (ℝ × X) := f ⁻¹' {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hf
  have hsub : {0} ×ˢ K ⊆ U := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    have : ε = 0 := hε
    subst ε
    exact h x hx
  obtain ⟨V, W, hV, _, hzero, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hsub
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV 0 (hzero (mem_singleton 0))
  refine ⟨δ, hδ, ?_⟩
  intro ε hε x hx
  apply hVW
  refine ⟨hb ?_, hW hx⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hε

private def unitInterval : Set ℝ := Icc 0 1

-- “Away from the endpoint wedges, disjoint closed subsegments have positive separation.”
theorem thinTriangle_disjoint {p q r s n m : Point}
    (h : Disjoint (segment ℝ p q) (segment ℝ r s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ,
      Disjoint (thinTriangle p q n ε) (thinTriangle r s m ε) := by
  let K := (unitInterval ×ˢ unitInterval) ×ˢ (unitInterval ×ˢ unitInterval)
  let f : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → Point := fun a =>
    ((1-a.2.1.1) • p + a.2.1.1 • q + (a.1*a.2.1.2) • n) -
    ((1-a.2.2.1) • r + a.2.2.1 • s + (a.1*a.2.2.2) • m)
  have hc : IsCompact unitInterval := isCompact_Icc
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨δ, hδ, hδf⟩ := positive_tube ((hc.prod hc).prod (hc.prod hc)) hf (by
    rintro ⟨⟨t,c⟩,⟨u,d⟩⟩ ⟨⟨ht,_⟩,⟨hu,_⟩⟩ hz
    have he : (1-t) • p + t • q = (1-u) • r + u • s := by
      simpa [f, sub_eq_zero] using hz
    exact Set.disjoint_left.mp h (segment_param p q ht) (he ▸ segment_param r s hu))
  refine ⟨δ, hδ, fun ε hε => Set.disjoint_left.mpr ?_⟩
  rintro z ⟨t, ht, c, hc', _, _, hz⟩ ⟨u, hu, d, hd, _, _, hz'⟩
  exact hδf ε hε ((t,c),(u,d)) (show ((t,c),(u,d)) ∈ K from ⟨⟨ht,hc'⟩,⟨hu,hd⟩⟩)
    (sub_eq_zero.mpr (hz.symm.trans hz'))

/-- The closed wedge at p swept by rays in the directions from q-p to
q-p + 2ε • n. The ray parameter can be arbitrarily large. -/
def attachmentWedge (p q n : Point) (ε : ℝ) : Set Point :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ b ∈ Icc (0 : ℝ) 1,
    z = p + t • (q-p + (ε * (2*b)) • n)}

private theorem thinTriangle_subset_wedge (p q n : Point) (ε : ℝ) :
    thinTriangle p q n ε ⊆ attachmentWedge p q n ε := by
  rintro z ⟨t, ht, c, hc, hct, _, rfl⟩
  by_cases ht0 : t = 0
  · subst t
    have hc0 : c = 0 := by linarith [hc.1]
    exact ⟨0, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, by simp [hc0]⟩
  have htpos := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let b := c / (2*t)
  refine ⟨t, ht.1, b, ⟨div_nonneg hc.1 (by positivity),
    (div_le_one (by positivity)).mpr hct⟩, ?_⟩
  have hb : t * (ε * (2*b)) = ε*c := by dsimp [b]; field_simp
  rw [smul_add, smul_smul, hb]
  module

-- “At a shared endpoint, use a wedge narrower than the angle to every other incident ray.”
theorem attachmentWedge_shared {p q r n m : Point}
    (hq : q ≠ p) (hr : r ≠ p)
    (h : segment ℝ p q ∩ segment ℝ p r ⊆ {p}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ,
      attachmentWedge p q n ε ∩ attachmentWedge p r m ε ⊆ {p} := by
  let K := unitInterval ×ˢ (unitInterval ×ˢ unitInterval)
  let f : ℝ × (ℝ × (ℝ × ℝ)) → Point := fun a =>
    a.2.1 • (q - p + (a.1 * (2 * a.2.2.1)) • n) -
    (1-a.2.1) • (r - p + (a.1 * (2 * a.2.2.2)) • m)
  have hc : IsCompact unitInterval := isCompact_Icc
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨δ, hδ, hδf⟩ := positive_tube (hc.prod (hc.prod hc)) hf (by
    rintro ⟨a,b,d⟩ ⟨ha,_,_⟩ hz
    have he : a • (q-p) = (1-a) • (r-p) := by simpa [f, sub_eq_zero] using hz
    have hbase : (1-a) • p + a • q = (1-(1-a)) • p + (1-a) • r := by
      calc
        _ = p + a • (q-p) := by module
        _ = p + (1-a) • (r-p) := by rw [he]
        _ = _ := by module
    have hp : (1-a) • p + a • q = p := h
      ⟨segment_param p q ha, hbase.symm ▸ segment_param p r
        (show 1-a ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ha.2], by linarith [ha.1]⟩)⟩
    have hzq : a • (q-p) = 0 := by
      calc
        _ = ((1-a) • p + a • q) - p := by module
        _ = _ := by rw [hp, sub_self]
    rcases smul_eq_zero.mp hzq with hzero | hdeg
    · exact hr (sub_eq_zero.mp (by simpa [hzero] using he.symm))
    · exact hq (sub_eq_zero.mp hdeg))
  refine ⟨δ, hδ, fun ε hε z hz => ?_⟩
  obtain ⟨⟨t, ht, b, hb, hz⟩, ⟨u, hu, e, he, hz'⟩⟩ := hz
  by_cases ht0 : t = 0
  · simpa [ht0] using hz
  by_cases hu0 : u = 0
  · simpa [hu0] using hz'
  have htpos := lt_of_le_of_ne ht (Ne.symm ht0)
  have hupos := lt_of_le_of_ne hu (Ne.symm hu0)
  have hsum : 0 < t + u := add_pos htpos hupos
  let a := t / (t + u)
  have ha' : 1-a = u / (t+u) := by dsimp [a]; field_simp; ring
  have hbox : (a,b,e) ∈ K :=
    ⟨⟨div_nonneg ht hsum.le, (div_le_one hsum).mpr (by linarith)⟩, hb, he⟩
  have hleft : t • (q-p + (ε * (2*b)) • n) = z-p := by rw [hz]; module
  have hright : u • (r-p + (ε * (2*e)) • m) = z-p := by rw [hz']; module
  apply False.elim (hδf ε hε (a,b,e) hbox ?_)
  change a • (q-p + (ε * (2*b)) • n) -
    (1-a) • (r-p + (ε * (2*e)) • m) = 0
  rw [sub_eq_zero, ha']
  change (t / (t+u)) • (q-p + (ε * (2*b)) • n) =
    (u / (t+u)) • (r-p + (ε * (2*e)) • m)
  have move (v : Point) (s : ℝ) :
      (s / (t+u)) • v = (t+u)⁻¹ • (s • v) := by
    rw [smul_smul, div_eq_mul_inv, mul_comm s _]
  rw [move, move, hleft, hright]

-- “At a shared endpoint, use a wedge narrower than the angle to every other incident ray.”
theorem thinTriangle_shared {p q r n m : Point}
    (hq : q ≠ p) (hr : r ≠ p)
    (h : segment ℝ p q ∩ segment ℝ p r ⊆ {p}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ,
      thinTriangle p q n ε ∩ thinTriangle p r m ε ⊆ {p} := by
  obtain ⟨δ, hδ, hguard⟩ := attachmentWedge_shared (n := n) (m := m) hq hr h
  exact ⟨δ, hδ, fun ε hε _ hz => hguard ε hε
    ⟨thinTriangle_subset_wedge p q n ε hz.1, thinTriangle_subset_wedge p r m ε hz.2⟩⟩

end FractionalPlanar.Recursion
