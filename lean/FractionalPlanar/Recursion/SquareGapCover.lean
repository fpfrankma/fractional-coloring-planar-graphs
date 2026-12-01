import FractionalPlanar.Recursion.WedgeProjection

/-! # Open-square coverage from a perimeter gap cover -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- “Inside the open square the trace ... is exactly the arms ... a point
off the arms projects radially to a nonport perimeter point.” With the
centre and open radial arms as trace inside the square, any perimeter
gap cover gives the following exact equality. -/
theorem square_gap_cover {ι : Type*} (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    (P : Set (ℝ × ℝ)) (hp : P ⊆ sphere c r) (A : ι → Set (ℝ × ℝ))
    (cover : ⋃ i, A i = sphere c r \ P) :
    ball c r \ (insert c (gapWedge c P)) = ⋃ i, gapWedge c (A i) := by
  have hA (i : ι) : A i ⊆ sphere c r := by
    intro x hx
    have h := mem_iUnion_of_mem i hx
    rw [cover] at h
    exact h.1
  ext x
  constructor
  · rintro ⟨hx,hout⟩
    have hc : x ≠ c := fun h => hout (Or.inl h)
    have hd : ‖x-c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hc)
    have hs : projectToSquare c r x ∈ sphere c r := by
      simp [projectToSquare, norm_smul, Real.norm_eq_abs, hd, hr.le]
    have hn : projectToSquare c r x ∉ P := fun h =>
      hout (Or.inr ((mem_gapWedge_iff c hr hp x).2 ⟨hc,hx,h⟩))
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.symm ▸ (show _ ∈ sphere c r \ P from ⟨hs,hn⟩))
    exact mem_iUnion_of_mem i ((mem_gapWedge_iff c hr (hA i) x).2 ⟨hc,hx,hi⟩)
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨hc,hx,ha⟩ := (mem_gapWedge_iff c hr (hA i) x).1 hi
    have hm := mem_iUnion_of_mem i ha
    rw [cover] at hm
    exact ⟨hx, fun h => h.elim hc (fun hw => hm.2 ((mem_gapWedge_iff c hr hp x).1 hw).2.2)⟩

end FractionalPlanar.Recursion
