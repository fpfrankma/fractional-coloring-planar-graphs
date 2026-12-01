import FractionalPlanar.Recursion.ArmWedgeCover
import FractionalPlanar.Recursion.GapArc
import FractionalPlanar.Recursion.PerimeterCorner
import FractionalPlanar.Recursion.PerimeterRank
import FractionalPlanar.Recursion.LocalSideCover

/-! # Local sides inside the vertex squares

Blueprint blocks D1–D3 and E5–E6 assembled: for a drawing whose trace meets each
open vertex square in the centre plus the open radial arms to its ports, and
each perimeter in its ports, the forward perimeter marks of
`exists_perimeter_corner_marks` satisfy the vertex-side premise and the orbit
transport implication, and, given the along-dart premise, the local side-cover
premise of `walk_frontier_of_local_sides` holds at every edge point inside an
open vertex square. The sides are radial wedges over the key-order gap arcs. -/

namespace FractionalPlanar.Recursion
open Set Metric
open Classical

/-- Blueprint D4 inside the vertex squares, for given marks: if `inMark d` lies in
the key-order gap after the port of `d.symm` (the forward-mark key bounds of
`exists_perimeter_corner_marks`), `outMark (s d) = inMark d`, the vertex-side premise
holds, and each dart's two marks lie in a common preconnected subset of the complement
(the along-dart premise), then the local side-cover premise holds at every edge point
inside an open vertex square, with radial wedges over the key-order gap arcs as
sides. -/
theorem vertex_square_local_sides_of_marks {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} {D D' : PlanarArcDrawing ends} {r : V → ℝ}
    {a b : G.edgeSet → unitInterval} (hr : ∀ v, 0 < r v)
    (hv : D'.vertex = D.vertex)
    (norm : ∀ e : G.edgeSet, s((ends e).1, (ends e).2) = e.val)
    (trace : ∀ v, arcTrace D' ∩ sphere (D.vertex v) (r v) = cutPorts D a b v)
    (inside : ∀ v, arcTrace D' ∩ ball (D.vertex v) (r v) =
      insert (D.vertex v) (gapWedge (D.vertex v) (cutPorts D a b v)))
    (ports : ∀ v, Based G v ≃ ↥(cutPorts D a b v))
    (arm : ∀ (d : G.Dart) (f : G.edgeSet),
      ∀ y ∈ openSegment ℝ (D.vertex d.fst) (ports d.fst ⟨d, rfl⟩).val,
        y ∈ range (D'.edge f) ↔ f = ⟨d.edge, d.edge_mem⟩)
    (outMark inMark : G.Dart → ℝ × ℝ)
    (keys : ∀ d, let k := squareKey (D.vertex d.snd) (r d.snd)
      let u := (ports d.snd ⟨d.symm,rfl⟩).val
      k u < k (inMark d) ∧ ∀ q ∈ cutPorts D a b d.snd, k u < k q → k (inMark d) < k q)
    (matchMark : ∀ d, outMark (dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
      ((ports v).toEmbedding.trans (Function.Embedding.subtype _))) d) = inMark d)
    (corner : ∀ d, outMark (dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
      ((ports v).toEmbedding.trans (Function.Embedding.subtype _))) d) ∈
      connectedComponentIn (sphere (D.vertex d.snd) (r d.snd) \ cutPorts D a b d.snd) (inMark d))
    (along : ∀ d, ∃ K ⊆ (arcTrace D')ᶜ, IsPreconnected K ∧ outMark d ∈ K ∧ inMark d ∈ K) :
    ∀ v, ∀ y ∈ ball (D.vertex v) (r v), (∃ e, y ∈ range (D'.edge e)) →
      LocalSideCover D' outMark y := by
  set s := dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
    ((ports v).toEmbedding.trans (Function.Embedding.subtype _))) with hs
  set F := (arcTrace D')ᶜ with hF
  set gap := fun v => sphere (D.vertex v) (r v) \ cutPorts D a b v with hgap
  intro v y hy hedge
  -- ports of darts and basic facts
  let port : G.Dart → ℝ × ℝ := fun d => (ports d.fst ⟨d, rfl⟩).val
  have portMem (d : G.Dart) : port d ∈ cutPorts D a b d.fst := (ports d.fst ⟨d, rfl⟩).property
  have portEq (d : G.Dart) (w : V) (hw : d.fst = w) : port d = (ports w ⟨d, hw⟩).val := by
    subst hw
    rfl
  have portMem' (d : G.Dart) (w : V) (hw : d.fst = w) : port d ∈ cutPorts D a b w := by
    subst hw
    exact portMem d
  have Pfin (w : V) : (cutPorts D a b w).Finite := by
    haveI := Finite.of_equiv _ (ports w)
    exact Set.toFinite _
  have Psph (w : V) : cutPorts D a b w ⊆ sphere (D.vertex w) (r w) := by
    intro q hq
    have : q ∈ arcTrace D' ∩ sphere (D.vertex w) (r w) := by
      rw [trace]
      exact hq
    exact this.2
  have sfst (d : G.Dart) : (s d).fst = d.snd :=
    (perimeterRotation (D.vertex d.snd) (r d.snd)
      ((ports d.snd).toEmbedding.trans (Function.Embedding.subtype _))
      (⟨d.symm, rfl⟩ : Based G d.snd)).property
  have reach (d : G.Dart) : inMark d ∈ connectedComponentIn F (outMark d) := by
    obtain ⟨K, hK, pre, ho, hi⟩ := along d
    exact pre.subset_connectedComponentIn ho hK hi
  have inGap (d : G.Dart) :
      inMark d ∈ gapAfter (D.vertex d.snd) (r d.snd) (cutPorts D a b d.snd) (port d.symm) := by
    have hm : inMark d ∈ gap d.snd := connectedComponentIn_nonempty_iff.mp ⟨_, corner d⟩
    exact ⟨hm.1, hm.2, Or.inl (keys d)⟩
  have outEq (d : G.Dart) : outMark d = inMark (s.symm d) := by
    have := matchMark (s.symm d)
    rwa [Equiv.apply_symm_apply] at this
  have succ (d : G.Dart) : IsKeySucc (D.vertex d.snd) (r d.snd) (cutPorts D a b d.snd)
      (port d.symm) (port (s d)) := by
    obtain ⟨h, -⟩ := perimeterRotation_cases (D.vertex d.snd) (r d.snd)
      ((ports d.snd).toEmbedding.trans (Function.Embedding.subtype _))
      (⟨d.symm, rfl⟩ : Based G d.snd)
    have tEq : port (s d) = (ports d.snd (perimeterRotation (D.vertex d.snd) (r d.snd)
        ((ports d.snd).toEmbedding.trans (Function.Embedding.subtype _)) ⟨d.symm, rfl⟩)).val :=
      portEq (s d) d.snd (sfst d)
    have all (m : ℝ × ℝ) (hm : m ∈ cutPorts D a b d.snd) :
        ∃ j : Based G d.snd, (ports d.snd j).val = m :=
      ⟨(ports d.snd).symm ⟨m, hm⟩, congrArg Subtype.val ((ports d.snd).apply_symm_apply _)⟩
    rcases h with ⟨hlt, least⟩ | ⟨hmax, hmin⟩
    · refine Or.inl ⟨by rw [tEq]; exact hlt, fun m hm hpm => ?_⟩
      obtain ⟨j, rfl⟩ := all m hm
      rw [tEq]
      exact least j hpm
    · refine Or.inr ⟨fun m hm => ?_, fun m hm => ?_⟩
      · obtain ⟨j, rfl⟩ := all m hm
        exact hmax j
      · obtain ⟨j, rfl⟩ := all m hm
        rw [tEq]
        exact hmin j
  have incident (w : V) (d : G.Dart) :
      D.vertex w ∈ range (D'.edge ⟨d.edge, d.edge_mem⟩) ↔ d.fst = w ∨ d.snd = w := by
    rw [← hv, D'.vertex_incidence]
    have h := norm ⟨d.edge, d.edge_mem⟩
    change _ = s(d.fst, d.snd) at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> constructor <;> rintro (h | h) <;>
      first | exact Or.inl h.symm | exact Or.inr h.symm
  -- facts about the wedge over a gap arc at `v`
  have wedgeFacts (q : ℝ × ℝ) (hq : q ∈ cutPorts D a b v) :
      IsPreconnected (gapWedge (D.vertex v) (gapAfter (D.vertex v) (r v) (cutPorts D a b v) q)) ∧
      gapWedge (D.vertex v) (gapAfter (D.vertex v) (r v) (cutPorts D a b v) q) ⊆ F ∧
      D.vertex v ∈ closure (gapWedge (D.vertex v)
        (gapAfter (D.vertex v) (r v) (cutPorts D a b v) q)) ∧
      (∀ m ∈ gapAfter (D.vertex v) (r v) (cutPorts D a b v) q,
        AffineMap.lineMap (D.vertex v) m (1/2 : ℝ) ∈
          gapWedge (D.vertex v) (gapAfter (D.vertex v) (r v) (cutPorts D a b v) q) ∩
            connectedComponentIn F m) ∧
      ∀ m ∈ closure (gapAfter (D.vertex v) (r v) (cutPorts D a b v) q), ∀ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (D.vertex v) m t ∈
          closure (gapWedge (D.vertex v) (gapAfter (D.vertex v) (r v) (cutPorts D a b v) q)) := by
    have geo := gapWedge_geometry (D.vertex v)
      (gapAfter_nonempty (hr v) (Psph v) (Pfin v) hq)
      (gapAfter_isPreconnected (hr v) (Psph v) (Pfin v) hq)
    exact ⟨geo.1, gapWedge_subset_compl (hr v) (Psph v) (inside v) (gapAfter_subset _ _ _ _),
      geo.2.1,
      fun m hm => gapWedge_mark_attachment (hr v) (Psph v) (inside v) (trace v)
        (gapAfter_subset _ _ _ _) hm,
      fun m hm t ht => arm_mem_closure_gapWedge (D.vertex v) hm ht⟩
  -- classify the point: the centre or an open-arm point
  have ytrace : y ∈ insert (D.vertex v) (gapWedge (D.vertex v) (cutPorts D a b v)) := by
    rw [← inside]
    exact ⟨Or.inr (mem_iUnion.mpr hedge), hy⟩
  unfold LocalSideCover
  rcases ytrace with rfl | ⟨⟨p, t⟩, ⟨hp, ht⟩, hyp⟩
  · -- the centre
    obtain ⟨e₀, he₀⟩ := hedge
    have adj₀ : G.Adj (ends e₀).1 (ends e₀).2 := G.mem_edgeSet.mp (norm e₀ ▸ e₀.property)
    let d₀ : G.Dart := ⟨((ends e₀).1, (ends e₀).2), adj₀⟩
    have e₀eq : (⟨d₀.edge, d₀.edge_mem⟩ : G.edgeSet) = e₀ := Subtype.ext (norm e₀)
    have inc₀ : d₀.fst = v ∨ d₀.snd = v := (incident v d₀).1 (e₀eq ▸ he₀)
    have Pne : (cutPorts D a b v).Nonempty := by
      rcases inc₀ with h | h
      · exact ⟨port d₀, portMem' d₀ v h⟩
      · exact ⟨port d₀.symm, portMem' d₀.symm v h⟩
    have cover := centre_cover (hr v) (Psph v) (inside v)
      (fun q : ↥(cutPorts D a b v) => gapAfter (D.vertex v) (r v) (cutPorts D a b v) q.val)
      (gapAfter_cover (D.vertex v) (r v) (Pfin v) Pne)
    let sideAt : G.Dart → Set (ℝ × ℝ) := fun d =>
      if d.snd = v then
        gapWedge (D.vertex v) (gapAfter (D.vertex v) (r v) (cutPorts D a b v) (port d.symm))
      else gapWedge (D.vertex v)
        (gapAfter (D.vertex v) (r v) (cutPorts D a b v) (port (s.symm d).symm))
    refine ⟨ball (D.vertex v) (r v), isOpen_ball, mem_ball_self (hr v),
      fun i => sideAt i.val, ?_, ?_⟩
    · intro x hx
      rw [cover] at hx
      obtain ⟨⟨q, hq⟩, hxq⟩ := mem_iUnion.mp hx
      let j : Based G v := (ports v).symm ⟨q, hq⟩
      have jq : port j.val = q := by
        rw [portEq j.val v j.property]
        exact congrArg Subtype.val ((ports v).apply_symm_apply ⟨q, hq⟩)
      have mem : D.vertex v ∈ range (D'.edge ⟨j.val.symm.edge, j.val.symm.edge_mem⟩) :=
        (incident v j.val.symm).2 (Or.inr j.property)
      refine mem_iUnion.mpr ⟨⟨j.val.symm, mem⟩, ?_⟩
      change x ∈ sideAt j.val.symm
      simp only [sideAt, if_pos (show j.val.symm.snd = v from j.property),
        SimpleGraph.Dart.symm_symm, jq]
      exact hxq
    · rintro ⟨i, hi⟩
      change IsPreconnected (sideAt i) ∧ sideAt i ⊆ F ∧ D.vertex v ∈ closure (sideAt i) ∧
        ∃ p ∈ sideAt i, p ∈ connectedComponentIn F (outMark i)
      have inc := (incident v i).1 hi
      by_cases hs' : i.snd = v
      · simp only [sideAt, if_pos hs']
        have hq : port i.symm ∈ cutPorts D a b v := portMem' i.symm v hs'
        obtain ⟨pre, sub, cl, att, -⟩ := wedgeFacts _ hq
        have hin : inMark i ∈ gapAfter (D.vertex v) (r v) (cutPorts D a b v) (port i.symm) := by
          have := inGap i
          rw [hs'] at this
          exact this
        refine ⟨pre, sub, cl, _, (att _ hin).1, ?_⟩
        rw [connectedComponentIn_eq (reach i)]
        exact (att _ hin).2
      · simp only [sideAt, if_neg hs']
        have hf : i.fst = v := inc.resolve_right hs'
        have hd : (s.symm i).snd = v := by
          rw [← sfst, Equiv.apply_symm_apply]
          exact hf
        have hq : port (s.symm i).symm ∈ cutPorts D a b v := portMem' _ v hd
        obtain ⟨pre, sub, cl, att, -⟩ := wedgeFacts _ hq
        have hin : inMark (s.symm i) ∈
            gapAfter (D.vertex v) (r v) (cutPorts D a b v) (port (s.symm i).symm) := by
          have := inGap (s.symm i)
          rw [hd] at this
          exact this
        refine ⟨pre, sub, cl, _, (att _ hin).1, ?_⟩
        rw [outEq i]
        exact (att _ hin).2
  · -- an open-arm point
    simp only at hyp
    subst hyp
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ht
    let jj : Based G v := (ports v).symm ⟨p, hp⟩
    let j : G.Dart := jj.val
    have hj : j.fst = v := jj.property
    have jp : port j = p := by
      rw [portEq j v hj]
      exact congrArg Subtype.val ((ports v).apply_symm_apply ⟨p, hp⟩)
    let d := s.symm j
    have sd : s d = j := Equiv.apply_symm_apply s j
    have hd : d.snd = v := by
      rw [← sfst d, sd]
      exact hj
    have hq : port d.symm ∈ cutPorts D a b v := portMem' d.symm v hd
    have succ' : IsKeySucc (D.vertex v) (r v) (cutPorts D a b v) (port d.symm) p := by
      have := succ d
      rw [hd, sd, jp] at this
      exact this
    have yarm : AffineMap.lineMap (D.vertex v) p t ∈ openSegment ℝ (D.vertex j.fst) (port j) := by
      rw [hj, jp, openSegment_eq_image_lineMap]
      exact ⟨t, ht', rfl⟩
    have idx (f : G.edgeSet) : AffineMap.lineMap (D.vertex v) p t ∈ range (D'.edge f) ↔
        f = ⟨j.edge, j.edge_mem⟩ := arm j f _ yarm
    have memj : AffineMap.lineMap (D.vertex v) p t ∈ range (D'.edge ⟨j.edge, j.edge_mem⟩) :=
      (idx _).2 rfl
    have memj' : AffineMap.lineMap (D.vertex v) p t ∈
        range (D'.edge ⟨j.symm.edge, j.symm.edge_mem⟩) :=
      (idx _).2 (Subtype.ext (SimpleGraph.Dart.edge_symm j))
    obtain ⟨η, hη, near⟩ := gapAfter_near_port (hr v) (Psph v) (Pfin v) hp hq succ'
    obtain ⟨ρ, hρ, cov⟩ := arm_point_cover (hr v) (Psph v) (inside v) hp
      ((gapAfter_subset _ _ _ _).trans diff_subset) ((gapAfter_subset _ _ _ _).trans diff_subset)
      hη near ht'
    let sideAt : G.Dart → Set (ℝ × ℝ) := fun i =>
      if i = j then
        gapWedge (D.vertex v) (gapAfter (D.vertex v) (r v) (cutPorts D a b v) (port d.symm))
      else gapWedge (D.vertex v) (gapAfter (D.vertex v) (r v) (cutPorts D a b v) p)
    refine ⟨ball _ ρ, isOpen_ball, mem_ball_self hρ, fun i => sideAt i.val, ?_, ?_⟩
    · intro x hx
      rcases cov hx with h | h
      · refine mem_iUnion.mpr ⟨⟨j, memj⟩, ?_⟩
        change x ∈ sideAt j
        simp only [sideAt, if_pos rfl]
        exact h
      · refine mem_iUnion.mpr ⟨⟨j.symm, memj'⟩, ?_⟩
        change x ∈ sideAt j.symm
        simp only [sideAt, if_neg (SimpleGraph.Dart.symm_ne j)]
        exact h
    · rintro ⟨i, hi⟩
      have hij : i = j ∨ i = j.symm :=
        (SimpleGraph.dart_edge_eq_iff i j).1 (congrArg Subtype.val ((idx _).1 hi))
      change IsPreconnected (sideAt i) ∧ sideAt i ⊆ F ∧
        AffineMap.lineMap (D.vertex v) p t ∈ closure (sideAt i) ∧
        ∃ q ∈ sideAt i, q ∈ connectedComponentIn F (outMark i)
      rcases hij with rfl | rfl
      · simp only [sideAt, if_pos rfl]
        obtain ⟨pre, sub, -, att, cl⟩ := wedgeFacts _ hq
        have hin : inMark d ∈ gapAfter (D.vertex v) (r v) (cutPorts D a b v) (port d.symm) := by
          have := inGap d
          rw [hd] at this
          exact this
        refine ⟨pre, sub,
          cl p (mem_closure_gapAfter_pred (hr v) (Psph v) (Pfin v) hp hq succ') t ht', _,
          (att _ hin).1, ?_⟩
        rw [outEq j]
        exact (att _ hin).2
      · simp only [sideAt, if_neg (SimpleGraph.Dart.symm_ne j)]
        obtain ⟨pre, sub, -, att, cl⟩ := wedgeFacts _ hp
        have hin : inMark j.symm ∈ gapAfter (D.vertex v) (r v) (cutPorts D a b v) p := by
          have := inGap j.symm
          have e : j.symm.snd = v := hj
          rw [SimpleGraph.Dart.symm_symm, jp, e] at this
          exact this
        refine ⟨pre, sub,
          cl p (mem_closure_gapAfter_self (hr v) (Psph v) (Pfin v) hp) t ht', _,
          (att _ hin).1, ?_⟩
        rw [connectedComponentIn_eq (reach j.symm)]
        exact (att _ hin).2

/-- “D4 `local_side_cover` ... open-arm point: E5; centre: E6.” Inside the open
vertex squares of a drawing with the stated trace, the local side-cover premise
holds for the forward perimeter marks, provided each dart's two marks lie in a
common preconnected subset of the complement (the along-dart premise). The
polygonal construction of such a drawing and the sides along the retained
chains are separate. -/
theorem vertex_square_local_sides {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} {D D' : PlanarArcDrawing ends} {r : V → ℝ}
    {a b : G.edgeSet → unitInterval} (hr : ∀ v, 0 < r v)
    (hv : D'.vertex = D.vertex)
    (norm : ∀ e : G.edgeSet, s((ends e).1, (ends e).2) = e.val)
    (trace : ∀ v, arcTrace D' ∩ sphere (D.vertex v) (r v) = cutPorts D a b v)
    (inside : ∀ v, arcTrace D' ∩ ball (D.vertex v) (r v) =
      insert (D.vertex v) (gapWedge (D.vertex v) (cutPorts D a b v)))
    (ports : ∀ v, Based G v ≃ ↥(cutPorts D a b v))
    (arm : ∀ (d : G.Dart) (f : G.edgeSet),
      ∀ y ∈ openSegment ℝ (D.vertex d.fst) (ports d.fst ⟨d, rfl⟩).val,
        y ∈ range (D'.edge f) ↔ f = ⟨d.edge, d.edge_mem⟩) :
    let s := dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
      ((ports v).toEmbedding.trans (Function.Embedding.subtype _)))
    let F := (arcTrace D')ᶜ
    let gap := fun v => sphere (D.vertex v) (r v) \ cutPorts D a b v
    ∃ outMark inMark : G.Dart → ℝ × ℝ,
      (∀ d, outMark (s d) = inMark d) ∧
      (∀ d, outMark (s d) ∈ connectedComponentIn (gap d.snd) (inMark d)) ∧
      ((∀ d, ∃ K ⊆ F, IsPreconnected K ∧ outMark d ∈ K ∧ inMark d ∈ K) →
        ∀ d e, s.SameCycle d e → outMark e ∈ connectedComponentIn F (outMark d)) ∧
      ((∀ d, ∃ K ⊆ F, IsPreconnected K ∧ outMark d ∈ K ∧ inMark d ∈ K) →
        ∀ v, ∀ y ∈ ball (D.vertex v) (r v), (∃ e, y ∈ range (D'.edge e)) →
          LocalSideCover D' outMark y) := by
  intro s F gap
  obtain ⟨outMark, inMark, keys, matchMark, corner, transport⟩ :=
    exists_perimeter_corner_marks hr trace ports
  exact ⟨outMark, inMark, matchMark, corner, transport,
    fun along => vertex_square_local_sides_of_marks hr hv norm trace inside ports arm
      outMark inMark keys matchMark corner along⟩

end FractionalPlanar.Recursion
