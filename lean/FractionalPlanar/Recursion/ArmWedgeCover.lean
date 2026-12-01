import FractionalPlanar.Recursion.SquareGapCover

/-! # Terminal arms: wedges in the complement, attached to prescribed marks

Blueprint block E (revision 2), stated for an arbitrary trace set `T` whose
intersection with the open vertex square is the centre plus the open radial
arms to the ports (the E1 equation is a hypothesis here), and whose
intersection with the perimeter is the port set. -/

namespace FractionalPlanar.Recursion
open Set Metric

variable {c : ℝ × ℝ} {r : ℝ} {T P : Set (ℝ × ℝ)}

/-- The radial projection of a punctured-square point lies on the perimeter. -/
theorem projectToSquare_mem_sphere (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ}
    (hx : x ≠ c) : projectToSquare c r x ∈ sphere c r := by
  have hd : ‖x-c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  simp [projectToSquare, norm_smul, Real.norm_eq_abs, hd, hr.le]

/-- The radial projection is continuous away from the centre. -/
theorem projectToSquare_continuousAt (c : ℝ × ℝ) (r : ℝ) {y : ℝ × ℝ} (hy : y ≠ c) :
    ContinuousAt (projectToSquare c r) y := by
  have hd : ‖y - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  unfold projectToSquare
  fun_prop (disch := assumption)

/-- Blueprint E2 (`wedge_subset_complement`): “For `A ⊆ sphere c r \ P`:
`gapWedge c A ⊆ F`.” Here `F = Tᶜ` and the trace inside the open square is
the centre plus the open arms (E1). -/
theorem gapWedge_subset_compl (hr : 0 < r) (hP : P ⊆ sphere c r)
    (inside : T ∩ ball c r = insert c (gapWedge c P)) {A : Set (ℝ × ℝ)}
    (hA : A ⊆ sphere c r \ P) : gapWedge c A ⊆ Tᶜ := by
  intro x hx hT
  have hA' : A ⊆ sphere c r := fun a ha => (hA ha).1
  obtain ⟨hc, hb, hproj⟩ := (mem_gapWedge_iff c hr hA' x).1 hx
  have : x ∈ insert c (gapWedge c P) := inside ▸ ⟨hT, hb⟩
  rcases this with h | h
  · exact hc h
  · exact (hA hproj).2 ((mem_gapWedge_iff c hr hP x).1 h).2.2

/-- Blueprint E3 (`wedge_mark_attachment`): “For `A ⊆ sphere c r \ P` and a mark
`m ∈ A` ... `lineMap c m (1/2) ∈ gapWedge c A ∩ connectedComponentIn F m`.”
The open radial segment to the mark and the mark itself form a preconnected
subset of the complement. -/
theorem gapWedge_mark_attachment (hr : 0 < r) (hP : P ⊆ sphere c r)
    (inside : T ∩ ball c r = insert c (gapWedge c P))
    (perimeter : T ∩ sphere c r = P) {A : Set (ℝ × ℝ)}
    (hA : A ⊆ sphere c r \ P) {m : ℝ × ℝ} (hm : m ∈ A) :
    AffineMap.lineMap c m (1/2 : ℝ) ∈ gapWedge c A ∩ connectedComponentIn Tᶜ m := by
  have mem : m ∈ Tᶜ := fun hT => (hA hm).2 (perimeter ▸ ⟨hT, (hA hm).1⟩)
  have seg : AffineMap.lineMap c m '' Ioc (0 : ℝ) 1 ⊆ Tᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with h | h
    · rw [h, AffineMap.lineMap_apply_one]
      exact mem
    · exact gapWedge_subset_compl hr hP inside hA ⟨(m, t), ⟨hm, ht.1, h⟩, rfl⟩
  have pre : IsPreconnected (AffineMap.lineMap c m '' Ioc (0 : ℝ) 1) :=
    isPreconnected_Ioc.image _ AffineMap.lineMap_continuous.continuousOn
  refine ⟨⟨(m, 1/2), ⟨hm, by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  exact pre.subset_connectedComponentIn ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩ seg
    ⟨1/2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Blueprint E4 (`arm_in_closure_wedge`): “For `m ∈ closure A` and `t ∈ Ioo 0 1`:
`lineMap c m t ∈ closure (gapWedge c A)`.” -/
theorem arm_mem_closure_gapWedge (c : ℝ × ℝ) {A : Set (ℝ × ℝ)} {m : ℝ × ℝ}
    (hm : m ∈ closure A) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AffineMap.lineMap c m t ∈ closure (gapWedge c A) := by
  have hc : Continuous fun q : ℝ × ℝ => AffineMap.lineMap c q t := by
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have maps : MapsTo (fun q : ℝ × ℝ => AffineMap.lineMap c q t) A (gapWedge c A) :=
    fun q hq => ⟨(q, t), ⟨hq, ht⟩, rfl⟩
  have key := map_mem_closure hc hm maps
  exact key

/-- Blueprint E5 (`arm_point_cover`), the covering clause: at a point of the
open arm to a port `p`, if the perimeter near `p` is covered by two sets and
the port, then a small ball meets the complement only inside the two wedges. -/
theorem arm_point_cover (hr : 0 < r) (hP : P ⊆ sphere c r)
    (inside : T ∩ ball c r = insert c (gapWedge c P)) {p : ℝ × ℝ} (hp : p ∈ P)
    {A₁ A₂ : Set (ℝ × ℝ)} (hA₁ : A₁ ⊆ sphere c r) (hA₂ : A₂ ⊆ sphere c r) {η : ℝ}
    (hη : 0 < η) (near : sphere c r ∩ ball p η ⊆ A₁ ∪ {p} ∪ A₂) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ > 0, ball (AffineMap.lineMap c p t) ρ ∩ Tᶜ ⊆ gapWedge c A₁ ∪ gapWedge c A₂ := by
  set y := AffineMap.lineMap c p t with hy
  have hsing : ({p} : Set (ℝ × ℝ)) ⊆ sphere c r := singleton_subset_iff.mpr (hP hp)
  obtain ⟨hyc, hyb, hyp⟩ := (mem_gapWedge_iff c hr hsing y).1 ⟨(p, t), ⟨rfl, ht⟩, rfl⟩
  rw [mem_singleton_iff] at hyp
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (projectToSquare_continuousAt c r hyc) η hη
  have dyc : 0 < dist y c := dist_pos.mpr hyc
  have dyr : 0 < r - dist y c := sub_pos.mpr (mem_ball.mp hyb)
  refine ⟨min δ (min (dist y c) (r - dist y c)), by positivity, ?_⟩
  rintro x ⟨hx, hxT⟩
  rw [mem_ball, lt_min_iff, lt_min_iff] at hx
  obtain ⟨hxδ, hxc, hxr⟩ := hx
  have xc : x ≠ c := by
    rintro rfl
    rw [dist_comm] at hxc
    exact lt_irrefl _ hxc
  have xb : x ∈ ball c r := by
    rw [mem_ball]
    linarith [dist_triangle x y c]
  have xout : x ∉ insert c (gapWedge c P) := by
    intro h
    rw [← inside] at h
    exact hxT h.1
  have proj_notP : projectToSquare c r x ∉ P := fun h =>
    xout (Or.inr ((mem_gapWedge_iff c hr hP x).2 ⟨xc, xb, h⟩))
  have proj_near : projectToSquare c r x ∈ sphere c r ∩ ball p η :=
    ⟨projectToSquare_mem_sphere c hr xc, by
      rw [mem_ball, ← hyp]
      exact hcont hxδ⟩
  rcases near proj_near with (h | h) | h
  · exact Or.inl ((mem_gapWedge_iff c hr hA₁ x).2 ⟨xc, xb, h⟩)
  · exact (proj_notP (mem_singleton_iff.mp h ▸ hp)).elim
  · exact Or.inr ((mem_gapWedge_iff c hr hA₂ x).2 ⟨xc, xb, h⟩)

/-- Blueprint E6 (`centre_cover`), the covering clause: with the trace inside the
open square being the centre plus the open arms, any exact perimeter gap cover
makes the wedges cover exactly the open square minus the trace. -/
theorem centre_cover {ι : Type*} (hr : 0 < r) (hP : P ⊆ sphere c r)
    (inside : T ∩ ball c r = insert c (gapWedge c P)) (A : ι → Set (ℝ × ℝ))
    (cover : ⋃ i, A i = sphere c r \ P) :
    ball c r ∩ Tᶜ = ⋃ i, gapWedge c (A i) := by
  rw [← square_gap_cover c hr P hP A cover, ← inside]
  ext x
  constructor
  · rintro ⟨hb, hT⟩
    exact ⟨hb, fun h => hT h.1⟩
  · rintro ⟨hb, hT⟩
    exact ⟨hb, fun h => hT ⟨h, hb⟩⟩

end FractionalPlanar.Recursion
