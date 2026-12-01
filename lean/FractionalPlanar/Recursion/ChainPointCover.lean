import FractionalPlanar.Recursion.PolygonalTrace
import FractionalPlanar.Recursion.VertexSquareSides
import FractionalPlanar.Recursion.ChainSides
import FractionalPlanar.Recursion.PortOrientation
import FractionalPlanar.Recursion.EdgeClearance
import FractionalPlanar.Recursion.PortEscapeSide

/-! # Along-dart transport and local sides at the chain points

Blueprint D2 and the chain-point case of D4 for the polygonal drawing. For each
edge, the two arms and the simple exterior chain form a simple indexed chain
whose right and left sides (`IsSimpleIndexed.exists_sides`) lie in the trace
complement. The port orientation lemmas place a point of the right side on the
perimeter gap arc before the source port and on the gap arc after the target
port, so the right side together with these two arcs is a preconnected subset
of the complement joining `outMark d` to `inMark d` (the along-dart premise);
the left side does the same for the reversed dart. At every chain point the
two sides are the local side cover. -/

namespace FractionalPlanar.Recursion
open Set Metric
open Classical

theorem List.getD_zero_of_head? {L : List (ℝ × ℝ)} {x : ℝ × ℝ} (h : L.head? = some x) :
    L.getD 0 0 = x := by
  cases L with
  | nil => simp at h
  | cons y rest => simp at h; simp [h]

theorem List.getD_last_of_getLast? {L : List (ℝ × ℝ)} {x : ℝ × ℝ} (h : L.getLast? = some x) :
    L.getD (L.length - 1) 0 = x := by
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, h]
  rfl

/-- Blueprint D2 and D4 (chain points): for the polygonal drawing with forward marks
satisfying the key bounds, the along-dart premise holds for every dart, and the local
side-cover premise holds at every point of every chain. -/
theorem polygonal_chain_sides {V : Type} [Finite V] {G : SimpleGraph V}
    {ends : G.edgeSet → V × V} {D D'' : PlanarArcDrawing ends} {r : V → ℝ}
    {a b : G.edgeSet → unitInterval} (C : SquareCuts D r a b)
    (hv : D''.vertex = D.vertex)
    (norm : ∀ e : G.edgeSet, s((ends e).1, (ends e).2) = e.val)
    (L : G.edgeSet → List (ℝ × ℝ))
    (hL : ∀ e, SimpleChain (L e) ∧ (L e).head? = some (D.edge e (a e)) ∧
      (L e).getLast? = some (D.edge e (b e)))
    (hrange : ∀ e, range (D''.edge e) =
      (segment ℝ (D.vertex (ends e).1) (D.edge e (a e)) ∪ chainSet (L e)) ∪
        segment ℝ (D.vertex (ends e).2) (D.edge e (b e)))
    (hext : ∀ e, chainSet (L e) \ {D.edge e (a e), D.edge e (b e)} ⊆
      (⋃ v, closedBall (D.vertex v) (r v))ᶜ)
    (hdisj : ∀ e f, e ≠ f → Disjoint (chainSet (L e)) (chainSet (L f)))
    (trace : ∀ v, arcTrace D'' ∩ sphere (D.vertex v) (r v) = cutPorts D a b v)
    (ports : ∀ v, Based G v ≃ ↥(cutPorts D a b v))
    (spec : ∀ v (d : Based G v), let e : G.edgeSet := ⟨d.val.edge, d.val.edge_mem⟩
      (ports v d).val = if (ends e).1 = v then D.edge e (a e) else D.edge e (b e))
    (outMark inMark : G.Dart → ℝ × ℝ)
    (keys : ∀ d, let k := squareKey (D.vertex d.snd) (r d.snd)
      let u := (ports d.snd ⟨d.symm,rfl⟩).val
      k u < k (inMark d) ∧ ∀ q ∈ cutPorts D a b d.snd, k u < k q → k (inMark d) < k q)
    (matchMark : ∀ d, outMark (dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
      ((ports v).toEmbedding.trans (Function.Embedding.subtype _))) d) = inMark d)
    (corner : ∀ d, outMark (dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
      ((ports v).toEmbedding.trans (Function.Embedding.subtype _))) d) ∈
      connectedComponentIn (sphere (D.vertex d.snd) (r d.snd) \ cutPorts D a b d.snd)
        (inMark d)) :
    (∀ d, ∃ K ⊆ (arcTrace D'')ᶜ, IsPreconnected K ∧ outMark d ∈ K ∧ inMark d ∈ K) ∧
    ∀ e, ∀ y ∈ chainSet (L e), LocalSideCover D'' outMark y := by
  set s := dartSuccessor (fun v => perimeterRotation (D.vertex v) (r v)
    ((ports v).toEmbedding.trans (Function.Embedding.subtype _))) with hs
  set F := (arcTrace D'')ᶜ with hF
  have hr := C.positive
  -- ports of darts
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
    have : q ∈ arcTrace D'' ∩ sphere (D.vertex w) (r w) := by
      rw [trace]
      exact hq
    exact this.2
  have sfst (d : G.Dart) : (s d).fst = d.snd :=
    (perimeterRotation (D.vertex d.snd) (r d.snd)
      ((ports d.snd).toEmbedding.trans (Function.Embedding.subtype _))
      (⟨d.symm, rfl⟩ : Based G d.snd)).property
  have inGap (d : G.Dart) :
      inMark d ∈ gapAfter (D.vertex d.snd) (r d.snd) (cutPorts D a b d.snd) (port d.symm) := by
    have hm : inMark d ∈ sphere (D.vertex d.snd) (r d.snd) \ cutPorts D a b d.snd :=
      connectedComponentIn_nonempty_iff.mp ⟨_, corner d⟩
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
  -- gap arcs lie in the complement
  have gapF (w : V) (p : ℝ × ℝ) : gapAfter (D.vertex w) (r w) (cutPorts D a b w) p ⊆ F := by
    intro x hx
    have hx' := gapAfter_subset _ _ _ _ hx
    intro hxT
    exact hx'.2 (by rw [← trace w]; exact ⟨hxT, hx'.1⟩)
  -- the forward dart of an edge
  have adj (e : G.edgeSet) : G.Adj (ends e).1 (ends e).2 := G.mem_edgeSet.mp (norm e ▸ e.property)
  let fwd : G.edgeSet → G.Dart := fun e => ⟨((ends e).1, (ends e).2), adj e⟩
  have fwdEdge (e : G.edgeSet) : (⟨(fwd e).edge, (fwd e).edge_mem⟩ : G.edgeSet) = e :=
    Subtype.ext (norm e)
  have endsNe (e : G.edgeSet) : (ends e).1 ≠ (ends e).2 := G.ne_of_adj (adj e)
  have fwdPort (e : G.edgeSet) : port (fwd e) = D.edge e (a e) := by
    have h := spec (ends e).1 ⟨fwd e, rfl⟩
    simp only at h
    change (ports (ends e).1 ⟨fwd e, rfl⟩).val = _
    rw [h]
    simp [fwdEdge]
  have bwdPort (e : G.edgeSet) : port (fwd e).symm = D.edge e (b e) := by
    have h := spec (ends e).2 ⟨(fwd e).symm, rfl⟩
    simp only at h
    change (ports (ends e).2 ⟨(fwd e).symm, rfl⟩).val = _
    rw [h]
    have : (⟨(fwd e).symm.edge, (fwd e).symm.edge_mem⟩ : G.edgeSet) = e :=
      Subtype.ext ((SimpleGraph.Dart.edge_symm _).trans (congrArg Subtype.val (fwdEdge e)))
    simp only [this]
    exact if_neg (endsNe e)
  -- cores and ports
  have portCore {e : G.edgeSet} {v : V} {p : ℝ × ℝ} (hp : IsPortAt D a b e v p) :
      p ∈ D.edge e '' Icc (a e) (b e) := by
    rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨_, ⟨le_rfl, (C.internal e).2.1.le⟩, rfl⟩
    · exact ⟨_, ⟨(C.internal e).2.1.le, le_rfl⟩, rfl⟩
  have paCore (e : G.edgeSet) : D.edge e (a e) ∈ D.edge e '' Icc (a e) (b e) :=
    portCore (Or.inl ⟨rfl, rfl⟩)
  have pbCore (e : G.edgeSet) : D.edge e (b e) ∈ D.edge e '' Icc (a e) (b e) :=
    portCore (Or.inr ⟨rfl, rfl⟩)
  have paSph (e : G.edgeSet) : D.edge e (a e) ∈ sphere (D.vertex (ends e).1) (r (ends e).1) :=
    C.source e
  have pbSph (e : G.edgeSet) : D.edge e (b e) ∈ sphere (D.vertex (ends e).2) (r (ends e).2) :=
    C.target e
  have paBall (e : G.edgeSet) : D.edge e (a e) ∈ closedBall (D.vertex (ends e).1) (r (ends e).1) :=
    mem_closedBall.mpr (C.source e).le
  have pbBall (e : G.edgeSet) : D.edge e (b e) ∈ closedBall (D.vertex (ends e).2) (r (ends e).2) :=
    mem_closedBall.mpr (C.target e).le
  have paNotB (e : G.edgeSet) :
      D.edge e (a e) ∉ closedBall (D.vertex (ends e).2) (r (ends e).2) := fun h =>
    disjoint_left.mp (C.separated _ _ (endsNe e)) (paBall e) h
  have pbNotA (e : G.edgeSet) :
      D.edge e (b e) ∉ closedBall (D.vertex (ends e).1) (r (ends e).1) := fun h =>
    disjoint_left.mp (C.separated _ _ (endsNe e)) h (pbBall e)
  have paNe (e : G.edgeSet) : D.edge e (a e) ≠ D.edge e (b e) := fun h =>
    paNotB e (h ▸ pbBall e)
  -- a chain point inside a closed square is a port of its edge
  have chainPt {e : G.edgeSet} {x : ℝ × ℝ} (hx : x ∈ chainSet (L e)) {w : V}
      (hw : x ∈ closedBall (D.vertex w) (r w)) : x = D.edge e (a e) ∨ x = D.edge e (b e) := by
    by_contra h
    push_neg at h
    exact hext e ⟨hx, by simp [h.1, h.2]⟩ (mem_iUnion.mpr ⟨w, hw⟩)
  -- a chain point lies only on its own edge
  have ownEdge {e f : G.edgeSet} {y : ℝ × ℝ} (hy : y ∈ chainSet (L e))
      (hf : y ∈ range (D''.edge f)) : f = e := by
    by_contra hne
    rw [hrange f] at hf
    have armCase {w : V} {p : ℝ × ℝ} (hp : IsPortAt D a b f w p)
        (hs : y ∈ segment ℝ (D.vertex w) p) : False := by
      have hpr : dist p (D.vertex w) = r w := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact C.source f
        · exact C.target f
      have hsq : y ∈ closedBall (D.vertex w) (r w) :=
        (convex_closedBall _ _).segment_subset (mem_closedBall_self (hr w).le)
          (mem_closedBall.mpr hpr.le) hs
      have hyCore : y ∈ D.edge e '' Icc (a e) (b e) := by
        rcases chainPt hy hsq with rfl | rfl
        · exact paCore e
        · exact pbCore e
      have hyp : y ∈ ({p} : Set _) := (C.radial_intersections ⟨f, hp⟩).1 ▸
        (show y ∈ segment ℝ (D.vertex w) p ∩ (⋃ g, D.edge g '' Icc (a g) (b g)) from
          ⟨hs, mem_iUnion.mpr ⟨e, hyCore⟩⟩)
      change y = p at hyp
      subst hyp
      exact disjoint_left.mp (C.disjoint f e hne) (portCore hp) hyCore
    rcases hf with (hf | hf) | hf
    · exact armCase (Or.inl ⟨rfl, rfl⟩) hf
    · exact disjoint_left.mp (hdisj f e hne) hf hy
    · exact armCase (Or.inr ⟨rfl, rfl⟩) hf
  -- the main construction, edge by edge
  have edgeData : ∀ e : G.edgeSet, ∃ R Lf : Set (ℝ × ℝ),
      IsPreconnected R ∧ IsPreconnected Lf ∧ R ⊆ F ∧ Lf ⊆ F ∧
      (∃ K ⊆ F, IsPreconnected K ∧ R ⊆ K ∧ outMark (fwd e) ∈ K ∧ inMark (fwd e) ∈ K) ∧
      (∃ K ⊆ F, IsPreconnected K ∧ Lf ⊆ K ∧ outMark (fwd e).symm ∈ K ∧
        inMark (fwd e).symm ∈ K) ∧
      R.Nonempty ∧ Lf.Nonempty ∧
      ∀ y ∈ chainSet (L e), y ∈ closure R ∧ y ∈ closure Lf ∧
        ∃ N, IsOpen N ∧ y ∈ N ∧ N ∩ F ⊆ R ∪ Lf := by
    intro e
    obtain ⟨hLs, hLh, hLl⟩ := hL e
    -- notation for this edge
    set c₀ := D.vertex (ends e).1 with hc₀
    set c₁ := D.vertex (ends e).2 with hc₁
    set r₀ := r (ends e).1 with hr₀
    set r₁ := r (ends e).2 with hr₁
    set pa := D.edge e (a e) with hpa
    set pb := D.edge e (b e) with hpb
    set n := (L e).length with hn
    set q : ℕ → ℝ × ℝ := fun i => (L e).getD i 0 with hq
    have hq0 : q 0 = pa := List.getD_zero_of_head? hLh
    have hqn : q (n - 1) = pb := List.getD_last_of_getLast? hLl
    have hqs : IsSimpleIndexed q (n - 1) := SimpleChain.isSimpleIndexed (L e) hLs
    have hn2 : 2 ≤ n := by
      by_contra hlt
      push_neg at hlt
      have : n - 1 = 0 := by omega
      rw [this] at hqn
      exact paNe e (hq0.symm.trans hqn)
    have hchain : chainSet (L e) = ⋃ i, ⋃ (_ : i < n - 1), chainSeg q i := chainSet_eq_biUnion (L e)
    have segSub (i : ℕ) (hi : i < n - 1) : chainSeg q i ⊆ chainSet (L e) := by
      rw [hchain]
      exact subset_iUnion₂ (s := fun i (_ : i < n - 1) => chainSeg q i) i hi
    -- the indexed chain with the two arms
    set Q : ℕ → ℝ × ℝ := fun i => if i = 0 then c₀ else if i ≤ n then q (i - 1) else c₁ with hQ
    set m := n + 1 with hm
    have Q0 : Q 0 = c₀ := by simp [hQ]
    have Qmid (i : ℕ) (hi : i ≤ n - 1) : Q (i + 1) = q i := by
      simp only [hQ]
      rw [if_neg (Nat.succ_ne_zero i), if_pos (by omega)]
      simp
    have Qn : Q n = pb := by rw [show n = n - 1 + 1 by omega, Qmid (n - 1) le_rfl, hqn]
    have Qm : Q (n + 1) = c₁ := by
      simp only [hQ]
      rw [if_neg (Nat.succ_ne_zero n), if_neg (by omega)]
    have Q1 : Q 1 = pa := by rw [show (1 : ℕ) = 0 + 1 from rfl, Qmid 0 (by omega), hq0]
    have segQ0 : chainSeg Q 0 = segment ℝ c₀ pa := by
      unfold chainSeg; rw [Q0, Q1]
    have segQmid (i : ℕ) (hi : i < n - 1) : chainSeg Q (i + 1) = chainSeg q i := by
      unfold chainSeg; rw [Qmid i (by omega), Qmid (i + 1) (by omega)]
    have segQn : chainSeg Q n = segment ℝ c₁ pb := by
      unfold chainSeg; rw [Qn, Qm, segment_symm]
    -- chain vertices in the squares are the ports
    have paBall' : pa ∈ closedBall c₀ r₀ := paBall e
    have pbBall' : pb ∈ closedBall c₁ r₁ := pbBall e
    have inBall₀ {x : ℝ × ℝ} (hx : x ∈ chainSet (L e)) (hb : x ∈ closedBall c₀ r₀) : x = pa := by
      rcases chainPt hx hb with h | h
      · exact h
      · exact absurd (h ▸ hb) (pbNotA e)
    have inBall₁ {x : ℝ × ℝ} (hx : x ∈ chainSet (L e)) (hb : x ∈ closedBall c₁ r₁) : x = pb := by
      rcases chainPt hx hb with h | h
      · exact absurd (h ▸ hb) (paNotB e)
      · exact h
    have arm₀ : segment ℝ c₀ pa ⊆ closedBall c₀ r₀ :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self (hr _).le) paBall'
    have arm₁ : segment ℝ c₁ pb ⊆ closedBall c₁ r₁ :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self (hr _).le) pbBall'
    have paNotSeg (i : ℕ) (hi1 : 1 ≤ i) (hi : i < n - 1) : pa ∉ chainSeg q i := by
      rw [← hq0]
      exact hqs.vertex_notMem_seg hi (by omega) (by omega) (by omega)
    have pbNotSeg (i : ℕ) (hi : i + 1 < n - 1) : pb ∉ chainSeg q i := by
      rw [← hqn]
      exact hqs.vertex_notMem_seg (by omega) le_rfl (by omega) (by omega)
    have hQs : IsSimpleIndexed Q m := by
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [Q0, Q1]
          intro h
          have := C.source e
          rw [← hpa, ← h, dist_self] at this
          exact (hr _).ne this
        · rcases Nat.lt_or_ge i n with hlt | hge
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            rw [Qmid i' (by omega), Qmid (i' + 1) (by omega)]
            exact hqs.ne i' (by omega)
          · have : i = n := by omega
            subst this
            rw [Qn, Qm]
            intro h
            have := C.target e
            rw [← hpb, h, dist_self] at this
            exact (hr _).ne this
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [segQ0, segQmid 0 (by omega)]
          intro x ⟨hx0, hx1⟩
          have := inBall₀ (segSub 0 (by omega) hx1) (arm₀ hx0)
          rw [Qmid 0 (by omega), hq0]
          exact this
        · rcases Nat.lt_or_ge (i + 1) n with hlt | hge
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            rw [segQmid i' (by omega), segQmid (i' + 1) (by omega), Qmid (i' + 1) (by omega)]
            exact hqs.adj i' (by omega)
          · have : i + 1 = n := by omega
            have hi' : i = n - 1 := by omega
            rw [this, segQn, hi', show n - 1 = (n - 2) + 1 by omega, segQmid (n - 2) (by omega)]
            intro x ⟨hx0, hx1⟩
            have := inBall₁ (segSub (n - 2) (by omega) hx0) (arm₁ hx1)
            rw [Qn]
            exact this
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [segQ0]
          rcases Nat.lt_or_ge j n with hlt | hge
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            rw [segQmid j' (by omega), disjoint_left]
            intro x hx0 hx1
            have := inBall₀ (segSub j' (by omega) hx1) (arm₀ hx0)
            subst this
            exact paNotSeg j' (by omega) (by omega) hx1
          · have : j = n := by omega
            subst this
            rw [segQn]
            exact (C.separated _ _ (endsNe e)).mono arm₀ arm₁
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          rcases Nat.lt_or_ge j n with hlt | hge
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            rw [segQmid i' (by omega), segQmid j' (by omega)]
            exact hqs.nonadj i' j' (by omega) (by omega)
          · have : j = n := by omega
            subst this
            rw [segQmid i' (by omega), segQn, disjoint_left]
            intro x hx0 hx1
            have := inBall₁ (segSub i' (by omega) hx0) (arm₁ hx1)
            subst this
            exact pbNotSeg i' (by omega) hx0
    -- the range of the edge is the union of the segments
    have memRange (x : ℝ × ℝ) : x ∈ range (D''.edge e) ↔ ∃ i, i < m ∧ x ∈ chainSeg Q i := by
      rw [hrange e, hchain]
      constructor
      · rintro ((hx | hx) | hx)
        · exact ⟨0, by omega, by rw [segQ0]; exact hx⟩
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          exact ⟨i + 1, by omega, by rw [segQmid i hi]; exact hxi⟩
        · exact ⟨n, by omega, by rw [segQn]; exact hx⟩
      · rintro ⟨i, hi, hx⟩
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · left; left; rw [segQ0] at hx; exact hx
        · rcases Nat.lt_or_ge i n with hlt | hge
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            left; right
            rw [segQmid i' (by omega)] at hx
            exact mem_iUnion₂.mpr ⟨i', by omega, hx⟩
          · have : i = n := by omega
            subst this
            right; rw [segQn] at hx; exact hx
    -- `F` avoids the edge
    have hFT : ∀ i, i < m → Disjoint F (chainSeg Q i) := by
      intro i hi
      rw [disjoint_left]
      intro x hxF hxi
      exact hxF (Or.inr (mem_iUnion.mpr ⟨e, (memRange x).2 ⟨i, hi, hxi⟩⟩))
    -- clearance around the chain
    have Kcompact : IsCompact (chainSet (L e)) := chainSet_isCompact (L e)
    have Ksub : chainSet (L e) ⊆ range (D''.edge e) := by
      intro x hx
      rw [hrange e]
      exact Or.inl (Or.inr hx)
    have Kavoid : Disjoint (chainSet (L e)) (range D''.vertex) := by
      rw [disjoint_left]
      rintro x hx ⟨w, rfl⟩
      rw [hv] at hx
      have hw : D.vertex w ∈ closedBall (D.vertex w) (r w) := mem_closedBall_self (hr w).le
      rcases chainPt hx hw with h | h
      · have hw' : D.vertex w ∈ closedBall c₀ r₀ := by rw [h]; exact paBall'
        by_cases hwe : w = (ends e).1
        · subst hwe
          have := C.source e
          rw [← h, dist_self] at this
          exact (hr _).ne this
        · exact disjoint_left.mp (C.separated _ _ hwe) hw hw'
      · have hw' : D.vertex w ∈ closedBall c₁ r₁ := by rw [h]; exact pbBall'
        by_cases hwe : w = (ends e).2
        · subst hwe
          have := C.target e
          rw [← h, dist_self] at this
          exact (hr _).ne this
        · exact disjoint_left.mp (C.separated _ _ hwe) hw hw'
    obtain ⟨δ, hδ, clear⟩ := compact_edge_clearance D'' e Kcompact Ksub Kavoid
    have hFnear : ∀ z, (∃ i, 1 ≤ i ∧ i ≤ m - 2 ∧ ∃ y ∈ chainSeg Q i, dist z y ≤ δ) →
        (∀ i, i < m → z ∉ chainSeg Q i) → z ∈ F := by
      rintro z ⟨i, hi1, hi2, y, hy, hdist⟩ hz
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [segQmid i' (by omega)] at hy
      have hyK : y ∈ chainSet (L e) := segSub i' (by omega) hy
      have hz' : z ∈ cthickening δ (chainSet (L e)) := mem_cthickening_of_dist_le z y δ _ hyK hdist
      intro hzT
      obtain ⟨i, hi, hzi⟩ := (memRange z).1 ((clear z hz').1 hzT)
      exact hz i hi hzi
    obtain ⟨ε, hε, R, Lf, Rpre, Lpre, RF, LF, incR0, incRm, incL0, incLm, cover⟩ :=
      hQs.exists_sides (by omega) hFT hδ hFnear
    -- rewrite the port sectors
    have Qm2 : Q (m - 2) = q (n - 2) := by
      rw [show m - 2 = (n - 2) + 1 by omega, Qmid (n - 2) (by omega)]
    have Qm1 : Q (m - 1) = pb := by rw [show m - 1 = n by omega, Qn]
    have Qmm : Q m = c₁ := Qm
    rw [Q0, Q1, show (2 : ℕ) = 1 + 1 from rfl, Qmid 1 (by omega)] at incR0 incL0
    rw [Qm2, Qm1, Qmm] at incRm incLm
    -- no fold-back at the two ports (for the sector reversal)
    have nofold₀ : cross (pa - c₀) (q 1 - pa) ≠ 0 ∨ 0 < dot (pa - c₀) (q 1 - pa) := by
      have := hQs.nofold (j := 1) le_rfl (by omega)
      rwa [Q0, Q1, Qmid 1 (by omega)] at this
    have nofold₁ : cross (pb - q (n - 2)) (c₁ - pb) ≠ 0 ∨ 0 < dot (pb - q (n - 2)) (c₁ - pb) := by
      have := hQs.nofold (j := n) (by omega) (by omega)
      rwa [Qn, Qm, show n - 1 = (n - 2) + 1 by omega, Qmid (n - 2) (by omega)] at this
    have incL0' : rightSector (q 1) pa c₀ ε ⊆ Lf := by
      rwa [← leftSector_eq_rightSector_reverse c₀ pa (q 1) ε nofold₀]
    have incLm' : rightSector c₁ pb (q (n - 2)) ε ⊆ Lf := by
      rwa [← leftSector_eq_rightSector_reverse (q (n - 2)) pb c₁ ε nofold₁]
    -- escape conditions at the two ports
    have exterior {x : ℝ × ℝ} (hx : x ∈ chainSet (L e)) (hxa : x ≠ pa) (hxb : x ≠ pb) :
        ∀ w, x ∉ closedBall (D.vertex w) (r w) := fun w hw =>
      hext e ⟨hx, by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hxa, hxb⟩⟩ (mem_iUnion.mpr ⟨w, hw⟩)
    have escape (c : ℝ × ℝ) (rr : ℝ) (p q' : ℝ × ℝ) (hp : p ∈ sphere c rr)
        (hopen : ∀ x ∈ openSegment ℝ p q', x ∉ closedBall c rr) : EscapesThrough c rr p q' := by
      obtain ⟨η, hη, hesc⟩ := port_escape_side c p rr hp
      set l : ℝ := min (1 / 2) (η / (2 * (‖q' - p‖ + 1))) with hl
      have hl0 : 0 < l := lt_min (by norm_num) (by positivity)
      have hl1 : l < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hmem : p + l • (q' - p) ∈ openSegment ℝ p q' := by
        rw [openSegment_eq_image_lineMap]
        exact ⟨l, ⟨hl0, hl1⟩, by rw [AffineMap.lineMap_apply_module']; abel⟩
      have hdist : dist (p + l • (q' - p)) p < η := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
        have h2 : l ≤ η / (2 * (‖q' - p‖ + 1)) := min_le_right _ _
        have hn' := norm_nonneg (q' - p)
        calc l * ‖q' - p‖ ≤ η / (2 * (‖q' - p‖ + 1)) * ‖q' - p‖ := by gcongr
          _ < η := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith
      exact EscapesThrough.of_smul hl0 (hesc _ (hopen _ hmem) hdist)
    have E₀ : EscapesThrough c₀ r₀ pa (q 1) := by
      refine escape c₀ r₀ pa (q 1) (paSph e) ?_
      intro x hx
      have hx0 : x ∈ chainSeg q 0 := by
        unfold chainSeg; rw [hq0]; exact openSegment_subset_segment ℝ _ _ hx
      have hxa : x ≠ pa := by
        rintro rfl
        exact hqs.ne 0 (by omega) (by rw [hq0]; exact (left_mem_openSegment_iff).1 hx)
      have hxb : x ≠ pb := by
        rintro rfl
        rcases Nat.lt_or_ge 2 n with h3 | h3
        · exact pbNotSeg 0 (by omega) hx0
        · have : n = 2 := by omega
          have hq1 : q 1 = pb := by rw [← hqn, this]
          rw [hq1] at hx
          exact paNe e ((right_mem_openSegment_iff).1 hx)
      exact exterior (segSub 0 (by omega) hx0) hxa hxb (ends e).1
    have E₁ : EscapesThrough c₁ r₁ pb (q (n - 2)) := by
      refine escape c₁ r₁ pb (q (n - 2)) (pbSph e) ?_
      intro x hx
      rw [openSegment_symm] at hx
      have hxs : x ∈ chainSeg q (n - 2) := by
        unfold chainSeg
        rw [show n - 2 + 1 = n - 1 by omega, hqn]
        exact openSegment_subset_segment ℝ _ _ hx
      have hxb : x ≠ pb := by
        rintro rfl
        have := hqs.ne (n - 2) (by omega)
        rw [show n - 2 + 1 = n - 1 by omega, hqn] at this
        exact this ((right_mem_openSegment_iff).1 hx)
      have hxa : x ≠ pa := by
        rintro rfl
        rcases Nat.lt_or_ge 2 n with h3 | h3
        · exact paNotSeg (n - 2) (by omega) (by omega) hxs
        · have : n = 2 := by omega
          have hq0' : q (n - 2) = pa := by rw [this, show (2 : ℕ) - 2 = 0 from rfl, hq0]
          rw [hq0'] at hx
          exact paNe e ((left_mem_openSegment_iff).1 hx)
      exact exterior (segSub (n - 2) (by omega) hxs) hxa hxb (ends e).2
    -- perimeter parametrizations and gap margins
    obtain ⟨σ₀, hσ₀⟩ := exists_perimeter_param c₀ (hr (ends e).1)
    obtain ⟨σ₁, hσ₁⟩ := exists_perimeter_param c₁ (hr (ends e).2)
    have paP : pa ∈ cutPorts D a b (ends e).1 := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
    have pbP : pb ∈ cutPorts D a b (ends e).2 := ⟨e, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨g₀, hg₀, hg₀r, hg₀sep⟩ :=
      exists_gap_margin (hr (ends e).1) σ₀ hσ₀ (Pfin (ends e).1) paP (Psph (ends e).1)
    obtain ⟨g₁, hg₁, hg₁r, hg₁sep⟩ :=
      exists_gap_margin (hr (ends e).2) σ₁ hσ₁ (Pfin (ends e).2) pbP (Psph (ends e).2)
    have E₀' : EscapesThrough c₀ r₀ (perimeterPoint c₀ r₀ (σ₀ pa)) (q 1) := by
      rw [(hσ₀ pa (paSph e)).2]; exact E₀
    have E₁' : EscapesThrough c₁ r₁ (perimeterPoint c₁ r₁ (σ₁ pb)) (q (n - 2)) := by
      rw [(hσ₁ pb (pbSph e)).2]; exact E₁
    -- the forward dart and its predecessor ports
    set d := fwd e with hd
    have dfst : d.fst = (ends e).1 := rfl
    have dsnd : d.snd = (ends e).2 := rfl
    have dport : port d = pa := fwdPort e
    have dport' : port d.symm = pb := bwdPort e
    -- predecessor of `pa` at the source: the port of `(s.symm d).symm`
    have predfst : (s.symm d).snd = (ends e).1 := by
      rw [← sfst (s.symm d), Equiv.apply_symm_apply]
    have pred₀P : port (s.symm d).symm ∈ cutPorts D a b (ends e).1 :=
      portMem' (s.symm d).symm _ predfst
    have succ₀ : IsKeySucc c₀ r₀ (cutPorts D a b (ends e).1) (port (s.symm d).symm) pa := by
      have := succ (s.symm d)
      rw [predfst, Equiv.apply_symm_apply, dport] at this
      exact this
    have predfst' : (s.symm d.symm).snd = (ends e).2 := by
      rw [← sfst (s.symm d.symm), Equiv.apply_symm_apply]
      rfl
    have pred₁P : port (s.symm d.symm).symm ∈ cutPorts D a b (ends e).2 :=
      portMem' (s.symm d.symm).symm _ predfst'
    have succ₁ : IsKeySucc c₁ r₁ (cutPorts D a b (ends e).2) (port (s.symm d.symm).symm) pb := by
      have := succ (s.symm d.symm)
      rw [predfst', Equiv.apply_symm_apply, dport'] at this
      exact this
    -- marks on the gap arcs
    have outD : outMark d ∈ gapAfter c₀ r₀ (cutPorts D a b (ends e).1) (port (s.symm d).symm) := by
      rw [outEq d]
      have := inGap (s.symm d)
      rwa [predfst] at this
    have inD : inMark d ∈ gapAfter c₁ r₁ (cutPorts D a b (ends e).2) pb := by
      have := inGap d
      rwa [dsnd, dport'] at this
    have outD' : outMark d.symm ∈
        gapAfter c₁ r₁ (cutPorts D a b (ends e).2) (port (s.symm d.symm).symm) := by
      rw [outEq d.symm]
      have := inGap (s.symm d.symm)
      rwa [predfst'] at this
    have inD' : inMark d.symm ∈ gapAfter c₀ r₀ (cutPorts D a b (ends e).1) pa := by
      have := inGap d.symm
      rwa [SimpleGraph.Dart.symm_symm, dport] at this
    -- the four perimeter points in the port sectors
    -- (1) clockwise of `pa`, in the right sector of the outgoing bend
    have zcw₀ : ∃ z ∈ rightSector c₀ pa (q 1) ε,
        z ∈ gapAfter c₀ r₀ (cutPorts D a b (ends e).1) (port (s.symm d).symm) := by
      obtain ⟨t₀, ht₀, hcw⟩ := clockwise_mem_rightSector c₀ (hr (ends e).1) (hσ₀ pa (paSph e)).1 E₀' hε
      set t := min t₀ g₀ / 2 with ht
      have ht0 : 0 < t := by positivity
      have htt₀ : t < t₀ := by have := min_le_left t₀ g₀; rw [ht]; linarith
      have htg : t < g₀ := by have := min_le_right t₀ g₀; rw [ht]; linarith
      obtain ⟨s', hs', hrel, hmem⟩ := hcw t ht0 htt₀
      rw [(hσ₀ pa (paSph e)).2] at hmem
      refine ⟨_, hmem, ?_⟩
      rcases hrel with ⟨h1, h2⟩ | h1
      · exact param_mem_gapAfter_left (hr (ends e).1) (Psph (ends e).1) σ₀ hσ₀ (Pfin (ends e).1) paP
          pred₀P succ₀ (fun q' hq' hne => (hg₀sep q' hq' hne).1) hs' (by linarith) h2
      · exact param_mem_gapAfter_left_wrap (hr (ends e).1) (Psph (ends e).1) σ₀ hσ₀
          (Pfin (ends e).1) paP pred₀P succ₀ hg₀r
          (fun q' hq' hne => ⟨(hg₀sep q' hq' hne).1, (hg₀sep q' hq' hne).2.1⟩) hs' (by linarith)
    -- (2) counterclockwise of `pb`, in the right sector of the arriving bend
    have zccw₁ : ∃ z ∈ rightSector (q (n - 2)) pb c₁ ε,
        z ∈ gapAfter c₁ r₁ (cutPorts D a b (ends e).2) pb := by
      obtain ⟨t₀, ht₀, hccw⟩ :=
        counterclockwise_mem_rightSector c₁ (hr (ends e).2) (hσ₁ pb (pbSph e)).1 E₁' hε
      set t := min t₀ g₁ / 2 with ht
      have ht0 : 0 < t := by positivity
      have htt₀ : t < t₀ := by have := min_le_left t₀ g₁; rw [ht]; linarith
      have htg : t < g₁ := by have := min_le_right t₀ g₁; rw [ht]; linarith
      obtain ⟨s', hs', h1, h2, hmem⟩ := hccw t ht0 htt₀
      rw [(hσ₁ pb (pbSph e)).2] at hmem
      exact ⟨_, hmem, param_mem_gapAfter_right (hr (ends e).2) (Psph (ends e).2) σ₁ hσ₁
        (Pfin (ends e).2) pbP (fun q' hq' hne => (hg₁sep q' hq' hne).1) hs' h1 (by linarith)⟩
    -- (3) counterclockwise of `pa`, in the right sector of the reversed bend at `pa`
    have zccw₀ : ∃ z ∈ rightSector (q 1) pa c₀ ε,
        z ∈ gapAfter c₀ r₀ (cutPorts D a b (ends e).1) pa := by
      obtain ⟨t₀, ht₀, hccw⟩ :=
        counterclockwise_mem_rightSector c₀ (hr (ends e).1) (hσ₀ pa (paSph e)).1 E₀' hε
      set t := min t₀ g₀ / 2 with ht
      have ht0 : 0 < t := by positivity
      have htt₀ : t < t₀ := by have := min_le_left t₀ g₀; rw [ht]; linarith
      have htg : t < g₀ := by have := min_le_right t₀ g₀; rw [ht]; linarith
      obtain ⟨s', hs', h1, h2, hmem⟩ := hccw t ht0 htt₀
      rw [(hσ₀ pa (paSph e)).2] at hmem
      exact ⟨_, hmem, param_mem_gapAfter_right (hr (ends e).1) (Psph (ends e).1) σ₀ hσ₀
        (Pfin (ends e).1) paP (fun q' hq' hne => (hg₀sep q' hq' hne).1) hs' h1 (by linarith)⟩
    -- (4) clockwise of `pb`, in the right sector of the reversed bend at `pb`
    have zcw₁ : ∃ z ∈ rightSector c₁ pb (q (n - 2)) ε,
        z ∈ gapAfter c₁ r₁ (cutPorts D a b (ends e).2) (port (s.symm d.symm).symm) := by
      obtain ⟨t₀, ht₀, hcw⟩ := clockwise_mem_rightSector c₁ (hr (ends e).2) (hσ₁ pb (pbSph e)).1 E₁' hε
      set t := min t₀ g₁ / 2 with ht
      have ht0 : 0 < t := by positivity
      have htt₀ : t < t₀ := by have := min_le_left t₀ g₁; rw [ht]; linarith
      have htg : t < g₁ := by have := min_le_right t₀ g₁; rw [ht]; linarith
      obtain ⟨s', hs', hrel, hmem⟩ := hcw t ht0 htt₀
      rw [(hσ₁ pb (pbSph e)).2] at hmem
      refine ⟨_, hmem, ?_⟩
      rcases hrel with ⟨h1, h2⟩ | h1
      · exact param_mem_gapAfter_left (hr (ends e).2) (Psph (ends e).2) σ₁ hσ₁ (Pfin (ends e).2) pbP
          pred₁P succ₁ (fun q' hq' hne => (hg₁sep q' hq' hne).1) hs' (by linarith) h2
      · exact param_mem_gapAfter_left_wrap (hr (ends e).2) (Psph (ends e).2) σ₁ hσ₁
          (Pfin (ends e).2) pbP pred₁P succ₁ hg₁r
          (fun q' hq' hne => ⟨(hg₁sep q' hq' hne).1, (hg₁sep q' hq' hne).2.1⟩) hs' (by linarith)
    obtain ⟨z₁, hz₁R, hz₁G⟩ := zcw₀
    obtain ⟨z₂, hz₂R, hz₂G⟩ := zccw₁
    obtain ⟨z₃, hz₃L, hz₃G⟩ := zccw₀
    obtain ⟨z₄, hz₄L, hz₄G⟩ := zcw₁
    -- the transport sets
    have G₀pre := gapAfter_isPreconnected (hr (ends e).1) (Psph (ends e).1) (Pfin (ends e).1) pred₀P
    have G₁pre := gapAfter_isPreconnected (hr (ends e).2) (Psph (ends e).2) (Pfin (ends e).2) pbP
    have G₂pre := gapAfter_isPreconnected (hr (ends e).2) (Psph (ends e).2) (Pfin (ends e).2) pred₁P
    have G₃pre := gapAfter_isPreconnected (hr (ends e).1) (Psph (ends e).1) (Pfin (ends e).1) paP
    refine ⟨R, Lf, Rpre, Lpre, RF, LF, ?_, ?_, ⟨z₁, incR0 hz₁R⟩, ⟨z₃, incL0' hz₃L⟩, ?_⟩
    · refine ⟨R ∪ gapAfter c₀ r₀ (cutPorts D a b (ends e).1) (port (s.symm d).symm) ∪
          gapAfter c₁ r₁ (cutPorts D a b (ends e).2) pb, ?_, ?_, ?_, ?_, ?_⟩
      · exact union_subset (union_subset RF (gapF _ _)) (gapF _ _)
      · refine IsPreconnected.union z₂ (Or.inl (incRm hz₂R)) hz₂G ?_ G₁pre
        exact IsPreconnected.union z₁ (incR0 hz₁R) hz₁G Rpre G₀pre
      · exact subset_union_left.trans subset_union_left
      · exact Or.inl (Or.inr outD)
      · exact Or.inr inD
    · refine ⟨Lf ∪ gapAfter c₁ r₁ (cutPorts D a b (ends e).2) (port (s.symm d.symm).symm) ∪
          gapAfter c₀ r₀ (cutPorts D a b (ends e).1) pa, ?_, ?_, ?_, ?_, ?_⟩
      · exact union_subset (union_subset LF (gapF _ _)) (gapF _ _)
      · refine IsPreconnected.union z₃ (Or.inl (incL0' hz₃L)) hz₃G ?_ G₃pre
        exact IsPreconnected.union z₄ (incLm' hz₄L) hz₄G Lpre G₂pre
      · exact subset_union_left.trans subset_union_left
      · exact Or.inl (Or.inr outD')
      · exact Or.inr inD'
    · intro y hy
      rw [hchain] at hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      have := cover (i + 1) (by omega) (by omega) y (by rw [segQmid i hi]; exact hyi)
      exact this
  -- assemble
  choose R Lf Rpre Lpre RF LF transR transL Rne Lne cov using edgeData
  have dartCases (i : G.Dart) : i = fwd ⟨i.edge, i.edge_mem⟩ ∨ i = (fwd ⟨i.edge, i.edge_mem⟩).symm := by
    have h : (fwd ⟨i.edge, i.edge_mem⟩).edge = i.edge := congrArg Subtype.val (fwdEdge ⟨i.edge, i.edge_mem⟩)
    rcases (SimpleGraph.dart_edge_eq_iff _ _).1 h with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr (by rw [h', SimpleGraph.Dart.symm_symm])
  refine ⟨fun i => ?_, fun e y hy => ?_⟩
  · rcases dartCases i with hi | hi
    · obtain ⟨K, hK, Kpre, -, hout, hin⟩ := transR ⟨i.edge, i.edge_mem⟩
      rw [hi]
      exact ⟨K, hK, Kpre, hout, hin⟩
    · obtain ⟨K, hK, Kpre, -, hout, hin⟩ := transL ⟨i.edge, i.edge_mem⟩
      rw [hi]
      exact ⟨K, hK, Kpre, hout, hin⟩
  · obtain ⟨clR, clL, N, hN, hyN, hcov⟩ := cov e y hy
    obtain ⟨K, hK, Kpre, RK, houtK, -⟩ := transR e
    obtain ⟨K', hK', Kpre', LK', houtK', -⟩ := transL e
    have yRange : y ∈ range (D''.edge e) := by
      rw [hrange e]; exact Or.inl (Or.inr hy)
    have memFwd : y ∈ range (D''.edge ⟨(fwd e).edge, (fwd e).edge_mem⟩) := by
      rw [fwdEdge e]; exact yRange
    have memBwd : y ∈ range (D''.edge ⟨(fwd e).symm.edge, (fwd e).symm.edge_mem⟩) := by
      have : (⟨(fwd e).symm.edge, (fwd e).symm.edge_mem⟩ : G.edgeSet) = e :=
        Subtype.ext ((SimpleGraph.Dart.edge_symm _).trans (congrArg Subtype.val (fwdEdge e)))
      rw [this]; exact yRange
    let sideAt : G.Dart → Set (ℝ × ℝ) := fun i => if i = fwd e then R e else Lf e
    refine ⟨N, hN, hyN, fun i => sideAt i.val, ?_, ?_⟩
    · intro x hx
      rcases hcov hx with hxR | hxL
      · refine mem_iUnion.mpr ⟨⟨fwd e, memFwd⟩, ?_⟩
        change x ∈ sideAt (fwd e)
        simp only [sideAt, if_pos rfl]
        exact hxR
      · refine mem_iUnion.mpr ⟨⟨(fwd e).symm, memBwd⟩, ?_⟩
        change x ∈ sideAt (fwd e).symm
        simp only [sideAt, if_neg (SimpleGraph.Dart.symm_ne (fwd e))]
        exact hxL
    · rintro ⟨i, hi⟩
      have hie : (⟨i.edge, i.edge_mem⟩ : G.edgeSet) = e := ownEdge hy hi
      have hcase := dartCases i
      rw [hie] at hcase
      change IsPreconnected (sideAt i) ∧ sideAt i ⊆ F ∧ y ∈ closure (sideAt i) ∧
        ∃ p ∈ sideAt i, p ∈ connectedComponentIn F (outMark i)
      rcases hcase with rfl | rfl
      · simp only [sideAt, if_pos rfl]
        obtain ⟨z, hz⟩ := Rne e
        exact ⟨Rpre e, RF e, clR, z, hz, Kpre.subset_connectedComponentIn houtK hK (RK hz)⟩
      · simp only [sideAt, if_neg (SimpleGraph.Dart.symm_ne (fwd e))]
        obtain ⟨z, hz⟩ := Lne e
        exact ⟨Lpre e, LF e, clL, z, hz, Kpre'.subset_connectedComponentIn houtK' hK' (LK' hz)⟩

end FractionalPlanar.Recursion
