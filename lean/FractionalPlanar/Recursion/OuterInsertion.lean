import FractionalPlanar.Recursion.RecursiveInsertion

/-! # Simultaneous placement of the outer join -/

namespace FractionalPlanar.Recursion
open Set

/-- Retained skeleton edges exclude the four temporary spokes. -/
abbrev RetainedSpokeSkeletonEdge := {e : Skeleton.Edge // Skeleton.attach e = false}

/-- Assembled outer-layer edges, retaining the edge labels of each copy. -/
abbrev LayerEdge (E : Type*) := RetainedSpokeSkeletonEdge ⊕ (Fin 4 × E)

def layerEnds {V E : Type*} [DecidableEq V] (x t : V) (ends : E → V × V) :
    LayerEdge E → LayerVertex V x t × LayerVertex V x t
  | .inl e => (.inl (Skeleton.left e), .inl (Skeleton.right e))
  | .inr (i,e) => (layerChild x t i (ends e).1, layerChild x t i (ends e).2)

-- “Replace each indirect spoke inside its own thin disk by its cofacial D_j copy,
-- preserving both incident sectors at its terminals. These disks can meet only at x.”
theorem outer_reservations {V : Type*} [Fintype V] (pos : V → Point)
    (x t : V) (hinj : Function.Injective pos)
    (hx : pos x = (0,0)) (ht : pos t = (1,0))
    (hs : ∀ v, v ≠ x → v ≠ t → 0 < (pos v).2) :
    ∃ f : Fin 4 → Point → Point, ∃ T : Fin 4 → Set Point,
      (∀ i, InjOn (f i) upperHalfPlane) ∧
      (∀ i, f i (pos x) = Skeleton.pos (layerTerminal i false)) ∧
      (∀ i, f i (pos t) = Skeleton.pos (layerTerminal i true)) ∧
      (∀ i, Function.Injective (f i ∘ pos)) ∧
      (∀ i v, v ≠ x → v ≠ t → f i (pos v) ∈ T i) ∧
      (∀ i u v, u ≠ v → f i '' segment ℝ (pos u) (pos v) =
        segment ℝ (f i (pos u)) (f i (pos v))) ∧
      (∀ i u v, u ≠ x → u ≠ t →
        segment ℝ (f i (pos u)) (f i (pos v)) ⊆ T i) ∧
      (∀ i v, v ≠ layerTerminal i false → v ≠ layerTerminal i true →
        Skeleton.pos v ∉ T i) ∧
      (∀ i p, p ∈ T i → p ≠ Skeleton.pos (layerTerminal i false) →
        p ≠ Skeleton.pos (layerTerminal i true) → 0 < p.2) ∧
      (∀ i j, i ≠ j → EndpointOnly
        (Skeleton.pos (layerTerminal i false)) (Skeleton.pos (layerTerminal i true))
        (Skeleton.pos (layerTerminal j false)) (Skeleton.pos (layerTerminal j true))
        (T i) (T j)) ∧
      (∀ i (e : RetainedSpokeSkeletonEdge), EndpointOnly
        (Skeleton.pos (layerTerminal i false)) (Skeleton.pos (layerTerminal i true))
        (Skeleton.pos (Skeleton.left e)) (Skeleton.pos (Skeleton.right e))
        (T i) (segment ℝ (Skeleton.pos (Skeleton.left e)) (Skeleton.pos (Skeleton.right e)))) := by
  obtain ⟨δ, hδ, h⟩ := Skeleton.attachment_triangles
  let ε := δ / 2
  obtain ⟨hpair, hclear, hkeep, hside, harea⟩ :=
    h ε (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
  have ha (i : Fin 4) : Skeleton.attach (indirectSpoke i) = true :=
    (indirect_labels.1 i).1
  let p := fun i => Skeleton.pos (layerTerminal i false)
  let q := fun i => Skeleton.pos (layerTerminal i true)
  let T := fun i => thinTriangle (p i) (q i) (baseNormal (p i) (q i)) ε
  have localPlacement (i : Fin 4) := supported_insertion pos x t hinj hx ht hs
    (ne_of_gt (by
      simpa [ha i, p, q, T, layerTerminal] using harea (indirectSpoke i) (ha i) :
      0 < orient (p i) (q i) (thinApex (p i) (q i) (baseNormal (p i) (q i)) ε)))
  choose f hf hfx hft hfi hmem hseg hclosed using localPlacement
  refine ⟨f, T, hf, hfx, hft, hfi, hmem, hseg, fun i u v hu hv => hclosed i u v ⟨hu,hv⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i v hl hr
    simpa [ha i, p, q, T, layerTerminal] using hclear (indirectSpoke i) v hl hr
  · intro i v
    simpa [ha i, p, q, T, layerTerminal] using hside (indirectSpoke i) (ha i) v
  · intro i j hij
    have hne : indirectSpoke i ≠ indirectSpoke j := fun he =>
      hij (indirect_labels.2 (congrArg Skeleton.right he))
    simpa [ha i, ha j, p, q, T, layerTerminal] using hpair (indirectSpoke i) (indirectSpoke j) hne
  · intro i e
    have hne : indirectSpoke i ≠ e.val := by
      intro he
      have hh := ha i
      rw [he, e.property] at hh
      contradiction
    have hh := hpair (indirectSpoke i) e.val hne
    rw [hkeep e.val e.property] at hh
    simpa [ha i, p, q, T, layerTerminal] using hh


/-- Incidence conditions for straight segments on a labelled edge table.
This predicate does not identify a topological realization or certify an
outerplanar deletion. -/
structure SegmentDrawing {V E : Type*} (pos : V → Point) (ends : E → V × V) : Prop where
  injective : Function.Injective pos
  distinct : ∀ e, (ends e).1 ≠ (ends e).2
  edges : ∀ e d, e ≠ d → EndpointOnly
    (pos (ends e).1) (pos (ends e).2) (pos (ends d).1) (pos (ends d).2)
    (segment ℝ (pos (ends e).1) (pos (ends e).2))
    (segment ℝ (pos (ends d).1) (pos (ends d).2))
  foreign : ∀ e v, v ≠ (ends e).1 → v ≠ (ends e).2 →
    pos v ∉ segment ℝ (pos (ends e).1) (pos (ends e).2)

theorem point_mem_ends {V E : Type*} {P : V → Point} {ends : E → V × V}
    (h : SegmentDrawing P ends) {e : E} {v : V}
    (hv : P v ∈ segment ℝ (P (ends e).1) (P (ends e).2)) :
    P v ∈ ({P (ends e).1, P (ends e).2} : Set Point) := by
  by_cases hl : v = (ends e).1
  · simp [hl]
  by_cases hr : v = (ends e).2
  · simp [hr]
  exact (h.foreign e v hl hr hv).elim

theorem upper_points {V : Type*} {P : V → Point} {x t : V}
    (hx : P x = (0,0)) (ht : P t = (1,0))
    (hs : ∀ v, v ≠ x → v ≠ t → 0 < (P v).2) (v : V) :
    P v ∈ upperHalfPlane := by
  change 0 ≤ (P v).2
  by_cases hl : v = x
  · simp [hl, hx]
  by_cases hr : v = t
  · simp [hr, ht]
  exact (hs v hl hr).le

theorem transport_drawing {V E : Type*} {P : V → Point} {ends : E → V × V}
    (h : SegmentDrawing P ends) {f : Point → Point} (hf : InjOn f upperHalfPlane)
    (hp : ∀ v, P v ∈ upperHalfPlane)
    (hseg : ∀ u v, u ≠ v → f '' segment ℝ (P u) (P v) =
      segment ℝ (f (P u)) (f (P v))) :
    SegmentDrawing (f ∘ P) ends := by
  have hupper (e : E) :
      segment ℝ (P (ends e).1) (P (ends e).2) ⊆ upperHalfPlane := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hz
    change 0 ≤ (1-t)*(P (ends e).1).2 + t*(P (ends e).2).2
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp _)) (mul_nonneg ht (hp _))
  refine ⟨fun u v huv => h.injective (hf (hp u) (hp v) huv), h.distinct, ?_, ?_⟩
  · intro e d hed z hz
    change z ∈ segment ℝ (f (P (ends e).1)) (f (P (ends e).2)) ∩
      segment ℝ (f (P (ends d).1)) (f (P (ends d).2)) at hz
    obtain ⟨he, hd⟩ := hz
    rw [← hseg _ _ (h.distinct e)] at he
    rw [← hseg _ _ (h.distinct d)] at hd
    obtain ⟨u, hu, rfl⟩ := he
    obtain ⟨v, hv, hvu⟩ := hd
    have huv := hf (hupper d hv) (hupper e hu) hvu
    subst v
    obtain ⟨he, hd⟩ := h.edges e d hed ⟨hu, hv⟩
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at he hd ⊢
    exact ⟨he.imp (congrArg f) (congrArg f), hd.imp (congrArg f) (congrArg f)⟩
  · intro e v hl hr hv
    change f (P v) ∈ segment ℝ (f (P (ends e).1)) (f (P (ends e).2)) at hv
    rw [← hseg _ _ (h.distinct e)] at hv
    obtain ⟨u, hu, he⟩ := hv
    have := hf (hupper e hu) (hp v) he
    subst u
    exact h.foreign e v hl hr hu

theorem segment_endpoints_of_proper {p q r s : Point} (h : ProperBasePair p q r s) :
    EndpointOnly p q r s (segment ℝ p q) (segment ℝ r s) := by
  intro z hz
  rcases h with h | ⟨a,b,c,hp,hr,_,_,hmeet⟩
  · exact (Set.disjoint_left.mp h hz.1 hz.2).elim
  · rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      have ha := hmeet ⟨by first | exact hz.1 | rw [segment_symm]; exact hz.1,
        by first | exact hz.2 | rw [segment_symm]; exact hz.2⟩
      simp only [mem_singleton_iff] at ha
      simp [ha]
-- “Replace each indirect spoke inside its own thin disk by its cofacial D_j copy”.
-- The outer drawing uses exactly the retained skeleton edges and the four
-- copies of the supplied child edge table.
theorem outer_layer_drawing {V E : Type*} [Fintype V] [DecidableEq V]
    (P : V → Point) (x t : V) (ends : E → V × V)
    (h : SegmentDrawing P ends) (hx : P x = (0,0)) (ht : P t = (1,0))
    (hs : ∀ v, v ≠ x → v ≠ t → 0 < (P v).2)
    (hfresh : ∀ e, ((ends e).1 ≠ x ∧ (ends e).1 ≠ t) ∨
      ((ends e).2 ≠ x ∧ (ends e).2 ≠ t)) :
    ∃ Q : LayerVertex V x t → Point, SegmentDrawing Q (layerEnds x t ends) ∧
      Q (.inl 17) = (0,0) ∧ Q (.inl 0) = (1,0) ∧
      (∀ v, v ≠ .inl 17 → v ≠ .inl 0 → 0 < (Q v).2) := by
  obtain ⟨f,T,hf,hfx,hft,hfi,hm,himage,hclosed,hclear,hside,hsep,hkeep⟩ :=
    outer_reservations P x t h.injective hx ht hs
  obtain ⟨hzero, hapex, hsk, hskheight, hskdistinct, hpair, hforeign, _⟩ :=
    Skeleton.placement_hypotheses
  let F := fun i => f i ∘ P
  let Q : LayerVertex V x t → Point := Sum.elim Skeleton.pos (fun v => F v.1 v.2)
  have hxt : x ≠ t := by
    intro he
    have hh := congrArg Prod.fst (hx.symm.trans ((congrArg P he).trans ht))
    norm_num at hh
  have hchild (i : Fin 4) (v : V) : Q (layerChild x t i v) = F i v := by
    by_cases hv : v = x
    · subst v
      simpa [layerChild, Q, F] using (hfx i).symm
    by_cases hw : v = t
    · subst v
      simpa [layerChild, Q, F, hv] using (hft i).symm
    simp [layerChild, Q, hv, hw]
  have hlocal (i : Fin 4) : SegmentDrawing (F i) ends :=
    transport_drawing h (hf i) (upper_points hx ht hs) (himage i)
  have hregion (i : Fin 4) (e : E) :
      segment ℝ (F i (ends e).1) (F i (ends e).2) ⊆ T i := by
    rcases hfresh e with he | he
    · exact hclosed i _ _ he.1 he.2
    · rw [segment_symm]
      exact hclosed i _ _ he.1 he.2
  have hterminal (i : Fin 4) {z : Point}
      (hz : z ∈ ({Skeleton.pos (layerTerminal i false),
        Skeleton.pos (layerTerminal i true)} : Set Point))
      (e : E) (he : z ∈ segment ℝ (F i (ends e).1) (F i (ends e).2)) :
      z ∈ ({F i (ends e).1, F i (ends e).2} : Set Point) := by
    simp only [mem_insert_iff, mem_singleton_iff, ← hfx i, ← hft i] at hz
    rcases hz with rfl | rfl
    · exact point_mem_ends (hlocal i) (e := e) (v := x) he
    · exact point_mem_ends (hlocal i) (e := e) (v := t) he
  have hfreshpoint (i : Fin 4) (v : {v : V // v ≠ x ∧ v ≠ t}) :
      F i v ∉ ({Skeleton.pos (layerTerminal i false),
        Skeleton.pos (layerTerminal i true)} : Set Point) := by
    simp only [mem_insert_iff, mem_singleton_iff, ← hfx i, ← hft i, not_or]
    exact ⟨fun he => v.2.1 (hfi i he), fun he => v.2.2 (hfi i he)⟩
  have hinj : Function.Injective Q :=
    layer_injective Skeleton.pos F T hsk hfi hfx hft hm hclear hsep
  have mixed (i : Fin 4) (e : E) (d : RetainedSpokeSkeletonEdge) :
      EndpointOnly (F i (ends e).1) (F i (ends e).2)
        (Skeleton.pos (Skeleton.left d)) (Skeleton.pos (Skeleton.right d))
        (segment ℝ (F i (ends e).1) (F i (ends e).2))
        (segment ℝ (Skeleton.pos (Skeleton.left d)) (Skeleton.pos (Skeleton.right d))) := by
    intro z hz
    obtain ⟨ht', hd⟩ := hkeep i d ⟨hregion i e hz.1, hz.2⟩
    exact ⟨hterminal i ht' e hz.1, hd⟩
  have hedges : ∀ e d, e ≠ d → EndpointOnly
      (Q (layerEnds x t ends e).1) (Q (layerEnds x t ends e).2)
      (Q (layerEnds x t ends d).1) (Q (layerEnds x t ends d).2)
      (segment ℝ (Q (layerEnds x t ends e).1) (Q (layerEnds x t ends e).2))
      (segment ℝ (Q (layerEnds x t ends d).1) (Q (layerEnds x t ends d).2)) := by
    rintro (e | ⟨i,e⟩) (d | ⟨j,d⟩) hd
    · have hh : e.val ≠ d.val := fun he => hd (congrArg Sum.inl (Subtype.ext he))
      change EndpointOnly (Skeleton.pos (Skeleton.left e)) (Skeleton.pos (Skeleton.right e))
        (Skeleton.pos (Skeleton.left d)) (Skeleton.pos (Skeleton.right d)) _ _
      exact segment_endpoints_of_proper (hpair e d hh)
    · simp only [layerEnds, hchild]
      intro z hz
      exact ⟨(mixed j d e ⟨hz.2,hz.1⟩).2, (mixed j d e ⟨hz.2,hz.1⟩).1⟩
    · simp only [layerEnds, hchild]
      exact mixed i e d
    · simp only [layerEnds, hchild]
      by_cases hij : i = j
      · subst j
        exact (hlocal i).edges e d (fun he => hd (by rw [he]))
      · intro z hz
        obtain ⟨hi,hj⟩ := hsep i j hij ⟨hregion i e hz.1, hregion j d hz.2⟩
        exact ⟨hterminal i hi e hz.1, hterminal j hj d hz.2⟩
  have havoid : ∀ e v, v ≠ (layerEnds x t ends e).1 → v ≠ (layerEnds x t ends e).2 →
      Q v ∉ segment ℝ (Q (layerEnds x t ends e).1) (Q (layerEnds x t ends e).2) := by
    rintro (e | ⟨i,e⟩) (v | ⟨j,v⟩) hl hr hv
    · exact hforeign e v (fun he => hl (congrArg Sum.inl he))
        (fun he => hr (congrArg Sum.inl he)) hv
    · exact hfreshpoint j v (hkeep j e ⟨hm j v v.2.1 v.2.2, hv⟩).1
    · simp only [layerEnds, hchild] at hv
      have hv' : Skeleton.pos v ∈ T i := hregion i e hv
      have hend : Skeleton.pos v ∈
          ({Skeleton.pos (layerTerminal i false), Skeleton.pos (layerTerminal i true)} : Set Point) := by
        by_cases h₁ : v = layerTerminal i false
        · simp [h₁]
        by_cases h₂ : v = layerTerminal i true
        · simp [h₂]
        exact (hclear i v h₁ h₂ hv').elim
      have hh := hterminal i hend e hv
      simp only [mem_insert_iff, mem_singleton_iff] at hh
      exact hh.elim (fun he => hl (hinj (he.trans (hchild i _).symm)))
        (fun he => hr (hinj (he.trans (hchild i _).symm)))
    · simp only [layerEnds, hchild] at hv
      by_cases hij : i = j
      · subst j
        have hh := point_mem_ends (hlocal i) (e := e) (v := v.val) hv
        simp only [mem_insert_iff, mem_singleton_iff] at hh
        exact hh.elim (fun he => hl (hinj (he.trans (hchild i _).symm)))
          (fun he => hr (hinj (he.trans (hchild i _).symm)))
      · exact hfreshpoint j v
          (hsep i j hij ⟨hregion i e hv, hm j v v.2.1 v.2.2⟩).2
  let N : Point → Point := fun z => ((z.1+300)/300, z.2/300)
  have hn : InjOn N upperHalfPlane := by
    intro u _ v _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [N] at h₁ h₂
    exact Prod.ext (by linarith) (by linarith)
  have hheight : ∀ v, v ≠ (.inl 17 : LayerVertex V x t) → v ≠ .inl 0 → 0 < (Q v).2 := by
    rintro (v | ⟨i,v⟩) hv hw
    · exact hskheight v (fun he => hw (congrArg Sum.inl he)) (fun he => hv (congrArg Sum.inl he))
    · apply hside i _ (hm i v v.2.1 v.2.2)
      · exact fun he => v.2.1 (hfi i (he.trans (hfx i).symm))
      · exact fun he => v.2.2 (hfi i (he.trans (hft i).symm))
  have hQup (v : LayerVertex V x t) : Q v ∈ upperHalfPlane := by
    change 0 ≤ (Q v).2
    by_cases hv : v = .inl 17
    · simp [hv,Q,hapex]
    by_cases hw : v = .inl 0
    · simp [hw,Q,hzero]
    exact (hheight v hv hw).le
  have hNseg (u v : LayerVertex V x t) :
      N '' segment ℝ (Q u) (Q v) = segment ℝ (N (Q u)) (N (Q v)) := by
    have blend (a b : Point) (s : ℝ) :
        N ((1-s) • a + s • b) = (1-s) • N a + s • N b := by
      apply Prod.ext
      · change ((1-s)*a.1+s*b.1+300)/300 =
          (1-s)*((a.1+300)/300)+s*((b.1+300)/300)
        ring
      · change ((1-s)*a.2+s*b.2)/300 = (1-s)*(a.2/300)+s*(b.2/300)
        ring
    rw [segment_eq_image, segment_eq_image, image_image]
    exact image_congr (fun s _ => blend _ _ s)
  refine ⟨N ∘ Q, transport_drawing ⟨hinj, ?_, hedges, havoid⟩ hn hQup
    (fun u v _ => hNseg u v), ?_, ?_, ?_⟩
  · rintro (e | ⟨i,e⟩) he
    · have hh := congrArg Q he
      change Skeleton.pos (Skeleton.left e) = Skeleton.pos (Skeleton.right e) at hh
      exact hskdistinct e hh
    · have hh := congrArg Q he
      simp only [layerEnds, hchild] at hh
      exact h.distinct e (hfi i hh)
  · norm_num [N, Q, hapex]
  · norm_num [N, Q, hzero]
  · intro v hv hw
    exact div_pos (hheight v hv hw) (by norm_num)

end FractionalPlanar.Recursion
