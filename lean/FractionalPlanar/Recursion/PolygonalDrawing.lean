import FractionalPlanar.Recursion.CorePolygonalApprox
import FractionalPlanar.Recursion.SimpleChainPath
import FractionalPlanar.Recursion.RadialIntersections
import Mathlib.Data.Fintype.Lattice

/-! # The polygonal straightened drawing

Blueprint A5 (`exists_polygonalStraightenedDrawing`): after simultaneous square
cuts, every retained core is replaced by a simple polygonal chain between the
same two ports, exterior to all closed vertex squares away from the ports, and
the chains of distinct edges are disjoint. Together with the two radial arms
this gives a planar arc drawing of the same `ends` with the same vertices. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- A positive lower bound for finitely many positive reals. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ρ > 0, ∀ i, ρ ≤ f i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- `p` is the port of the edge `e` at its endpoint `v`, with the orientation of
the supplied arc; `cutPorts D a b v` is the set of such `p` over all `e`. -/
def IsPortAt {V E : Type*} {ends : E → V × V} (D : PlanarArcDrawing ends)
    (a b : E → unitInterval) (e : E) (v : V) (p : ℝ × ℝ) : Prop :=
  ((ends e).1 = v ∧ D.edge e (a e) = p) ∨ ((ends e).2 = v ∧ D.edge e (b e) = p)

variable {V E : Type*} {ends : E → V × V} {D : PlanarArcDrawing ends} {r : V → ℝ}
  {a b : E → unitInterval}

theorem mem_cutPorts_iff {v : V} {p : ℝ × ℝ} :
    p ∈ cutPorts D a b v ↔ ∃ e, IsPortAt D a b e v p := Iff.rfl

/-- Simple polygonal chains for all edges at once: between the two ports of each
edge, exterior to every closed square away from the ports, pairwise disjoint. -/
theorem SquareCuts.exists_simple_exterior_chains [Finite V] [Finite E] (C : SquareCuts D r a b) :
    ∃ L : E → List (ℝ × ℝ), (∀ e, SimpleChain (L e)) ∧
      (∀ e, (L e).head? = some (D.edge e (a e))) ∧
      (∀ e, (L e).getLast? = some (D.edge e (b e))) ∧
      (∀ e, chainSet (L e) \ {D.edge e (a e), D.edge e (b e)} ⊆
        (⋃ v, closedBall (D.vertex v) (r v))ᶜ) ∧
      ∀ e f, e ≠ f → Disjoint (chainSet (L e)) (chainSet (L f)) := by
  classical
  have coreCompact (e : E) : IsCompact (D.edge e '' Icc (a e) (b e)) :=
    isClosed_Icc.isCompact.image (D.edge_embedding e).continuous
  have sep : ∀ p : {p : E × E // p.1 ≠ p.2}, ∃ δ, 0 < δ ∧
      Disjoint (thickening δ (D.edge p.1.1 '' Icc (a p.1.1) (b p.1.1)))
        (thickening δ (D.edge p.1.2 '' Icc (a p.1.2) (b p.1.2))) := fun p =>
    (C.disjoint p.1.1 p.1.2 p.2).exists_thickenings (coreCompact _) (coreCompact _).isClosed
  choose δ hδ hdisj using sep
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_of_finite δ hδ
  choose M hMne hMthick hMext using fun e => C.exists_core_polygonal_approx e hρ
  choose L hLne hLs hLh hLl hLsub using fun e =>
    simplify_chain (D.edge e (a e) :: (M e ++ [D.edge e (b e)])) (List.cons_ne_nil _ _)
  refine ⟨L, hLs, fun e => by rw [hLh]; rfl, fun e => ?_, fun e x hx => hMext e ⟨hLsub e hx.1, hx.2⟩,
    fun e f hef => ?_⟩
  · rw [hLl, List.getLast?_cons, List.getLast?_concat, Option.getD_some]
  · have he : chainSet (L e) ⊆ thickening (δ ⟨(e, f), hef⟩) (D.edge e '' Icc (a e) (b e)) :=
      (hLsub e).trans ((hMthick e).trans (thickening_mono (hρle _) _))
    have hf : chainSet (L f) ⊆ thickening (δ ⟨(e, f), hef⟩) (D.edge f '' Icc (a f) (b f)) :=
      (hLsub f).trans ((hMthick f).trans (thickening_mono (hρle _) _))
    exact (hdisj ⟨(e, f), hef⟩).mono he hf

/-- Blueprint A5: “Output a structure bundling `D'' : PlanarArcDrawing ends`,
`D''.vertex = D.vertex`, lists `L e` with `SimpleChain (L e)`, and
`range (D''.edge e) = arm (ends e).1 (p_a e) ∪ chainSet (L e) ∪ arm (ends e).2 (p_b e)`.”
The chains are exterior to all closed squares away from their ports and
pairwise disjoint. -/
theorem SquareCuts.exists_polygonalDrawing [Finite V] [Finite E] (C : SquareCuts D r a b) :
    ∃ (D'' : PlanarArcDrawing ends) (L : E → List (ℝ × ℝ)),
      D''.vertex = D.vertex ∧
      (∀ e, SimpleChain (L e) ∧ (L e).head? = some (D.edge e (a e)) ∧
        (L e).getLast? = some (D.edge e (b e))) ∧
      (∀ e, chainSet (L e) \ {D.edge e (a e), D.edge e (b e)} ⊆
        (⋃ v, closedBall (D.vertex v) (r v))ᶜ) ∧
      (∀ e f, e ≠ f → Disjoint (chainSet (L e)) (chainSet (L f))) ∧
      ∀ e, range (D''.edge e) =
        (segment ℝ (D.vertex (ends e).1) (D.edge e (a e)) ∪ chainSet (L e)) ∪
          segment ℝ (D.vertex (ends e).2) (D.edge e (b e)) := by
  classical
  obtain ⟨L, hLs, hLh, hLl, hLext, hLdisj⟩ := C.exists_simple_exterior_chains
  -- basic facts
  have ne (e : E) : (ends e).1 ≠ (ends e).2 := by
    intro he
    have eq := (D.at_zero e).trans ((congrArg D.vertex he).trans (D.at_one e).symm)
    exact (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Subtype.val ((D.edge_embedding e).injective eq))
  have pos {v : V} {p : ℝ × ℝ} (h : dist p (D.vertex v) = r v) : p ≠ D.vertex v := by
    rintro rfl
    simpa using (C.positive v).trans_le h.ge
  have armSub {v : V} {p : ℝ × ℝ} (h : dist p (D.vertex v) = r v) :
      segment ℝ (D.vertex v) p ⊆ closedBall (D.vertex v) (r v) :=
    (convex_closedBall _ _).segment_subset (mem_closedBall_self (C.positive v).le)
      (mem_closedBall.mpr h.le)
  have portRadius {e v p} (h : IsPortAt D a b e v p) : dist p (D.vertex v) = r v := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact C.source e
    · exact C.target e
  have portCore {e v p} (h : IsPortAt D a b e v p) : p ∈ D.edge e '' Icc (a e) (b e) := by
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨_, ⟨le_rfl, (C.internal e).2.1.le⟩, rfl⟩
    · exact ⟨_, ⟨(C.internal e).2.1.le, le_rfl⟩, rfl⟩
  have portCut {e v p} (h : IsPortAt D a b e v p) : p ∈ cutPorts D a b v := ⟨e, h⟩
  have src (e : E) : IsPortAt D a b e (ends e).1 (D.edge e (a e)) := Or.inl ⟨rfl, rfl⟩
  have tgt (e : E) : IsPortAt D a b e (ends e).2 (D.edge e (b e)) := Or.inr ⟨rfl, rfl⟩
  have paNe (e : E) : D.edge e (a e) ≠ D.edge e (b e) := by
    intro h
    have ha := mem_closedBall.mpr (C.source e).le
    have hb := mem_closedBall.mpr (C.target e).le
    rw [h] at ha
    exact disjoint_left.mp (C.separated _ _ (ne e)) ha hb
  have len2 (e : E) : 2 ≤ (L e).length := by
    rcases hL : L e with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · have := hLh e
      rw [hL] at this
      simp at this
    · exfalso
      have h1 := hLh e
      have h2 := hLl e
      rw [hL] at h1 h2
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
      exact paNe e (h1.symm.trans h2)
    · simp
  -- a chain point inside a closed square is a port of its edge
  have chainPt {e : E} {x : ℝ × ℝ} (hx : x ∈ chainSet (L e)) {v : V}
      (hv : x ∈ closedBall (D.vertex v) (r v)) : x = D.edge e (a e) ∨ x = D.edge e (b e) := by
    by_contra h
    push Not at h
    exact hLext e ⟨hx, by simp [h.1, h.2]⟩ (mem_iUnion.mpr ⟨v, hv⟩)
  -- an arm meets a chain only at its own port, and only for its own edge
  have armChain {e f : E} {v : V} {p x : ℝ × ℝ} (h : IsPortAt D a b e v p)
      (hx : x ∈ segment ℝ (D.vertex v) p) (hy : x ∈ chainSet (L f)) : x = p ∧ e = f := by
    have hsq : x ∈ closedBall (D.vertex v) (r v) := armSub (portRadius h) hx
    have hport : x ∈ D.edge f '' Icc (a f) (b f) := by
      rcases chainPt hy hsq with rfl | rfl
      · exact portCore (src f)
      · exact portCore (tgt f)
    have eq : x ∈ ({p} : Set _) := (C.radial_intersections (portCut h)).1 ▸
      (show x ∈ segment ℝ (D.vertex v) p ∩ (⋃ g, D.edge g '' Icc (a g) (b g)) from
        ⟨hx, mem_iUnion.mpr ⟨f, hport⟩⟩)
    change x = p at eq
    subst eq
    exact ⟨rfl, by_contra fun hne => disjoint_left.mp (C.disjoint e f hne) (portCore h) hport⟩
  -- two arms meet only at a common centre
  have armArm {e f : E} {v w : V} {p q x : ℝ × ℝ} (hef : e ≠ f) (h : IsPortAt D a b e v p)
      (k : IsPortAt D a b f w q) (hx : x ∈ segment ℝ (D.vertex v) p)
      (hy : x ∈ segment ℝ (D.vertex w) q) : x = D.vertex v ∧ v = w := by
    have R := C.radial_intersections (portCut h)
    by_cases vw : v = w
    · subst vw
      have pq : p ≠ q := fun he => disjoint_left.mp (C.disjoint e f hef)
        (portCore h) (he ▸ portCore k)
      exact ⟨show x ∈ ({D.vertex v} : Set _) from (R.2.1 q (portCut k) pq) ▸
        (show x ∈ segment ℝ (D.vertex v) p ∩ segment ℝ (D.vertex v) q from ⟨hx, hy⟩), rfl⟩
    · exact (disjoint_left.mp (R.2.2 w vw q (portCut k)) hx hy).elim
  -- the embedded path of each edge
  have path (e : E) : ∃ P : Path (D.vertex (ends e).1) (D.vertex (ends e).2),
      Function.Injective P ∧ range P =
        (segment ℝ (D.vertex (ends e).1) (D.edge e (a e)) ∪ chainSet (L e)) ∪
          segment ℝ (D.vertex (ends e).2) (D.edge e (b e)) := by
    obtain ⟨Q, hQ, hQr⟩ := simpleChain_path (L e) (hLs e) (hLh e) (hLl e) (len2 e)
    let A := Path.segment (D.vertex (ends e).1) (D.edge e (a e))
    let B := Path.segment (D.edge e (b e)) (D.vertex (ends e).2)
    have rA : range A = segment ℝ (D.vertex (ends e).1) (D.edge e (a e)) := Path.range_segment _ _
    have rB : range B = segment ℝ (D.vertex (ends e).2) (D.edge e (b e)) := by
      rw [segment_symm]
      exact Path.range_segment _ _
    have injQB : Function.Injective (Q.trans B) := by
      apply path_trans_injective _ _ hQ (path_segment_injective (pos (C.target e)))
      rw [hQr, rB]
      rintro x ⟨hx, hy⟩
      exact (armChain (tgt e) hy hx).1
    refine ⟨A.trans (Q.trans B), ?_, ?_⟩
    · apply path_trans_injective _ _ (path_segment_injective (pos (C.source e)).symm) injQB
      rw [Path.trans_range, hQr, rA, rB]
      rintro x ⟨hx, hy | hy⟩
      · exact (armChain (src e) hx hy).1
      · exact (disjoint_left.mp ((C.radial_intersections (portCut (src e))).2.2 _ (ne e) _
          (portCut (tgt e))) hx hy).elim
    · rw [Path.trans_range, Path.trans_range, hQr, rA, rB, union_assoc]
  choose P inj image using path
  -- classification of range points
  have cases' {e x} (h : x ∈ range (P e)) :
      x ∈ chainSet (L e) ∨ ∃ v p, IsPortAt D a b e v p ∧ x ∈ segment ℝ (D.vertex v) p := by
    rw [image] at h
    rcases h with (hl | hm) | hr
    · exact Or.inr ⟨_, _, src e, hl⟩
    · exact Or.inl hm
    · exact Or.inr ⟨_, _, tgt e, hr⟩
  have endpt {e v p} (h : IsPortAt D a b e v p) : v = (ends e).1 ∨ v = (ends e).2 := by
    rcases h with h | h
    · exact Or.inl h.1.symm
    · exact Or.inr h.1.symm
  have center {e v} (h : D.vertex v ∈ range (P e)) : v = (ends e).1 ∨ v = (ends e).2 := by
    have self := mem_closedBall_self (x := D.vertex v) (C.positive v).le
    rcases cases' h with hm | ⟨w, p, hp, hs⟩
    · exfalso
      rcases chainPt hm self with h | h
      · by_cases vu : v = (ends e).1
        · subst vu
          have := C.source e
          rw [← h, dist_self] at this
          exact (C.positive _).ne this
        · have hu := mem_closedBall.mpr (C.source e).le
          rw [← h] at hu
          exact disjoint_left.mp (C.separated _ _ vu) self hu
      · by_cases vw : v = (ends e).2
        · subst vw
          have := C.target e
          rw [← h, dist_self] at this
          exact (C.positive _).ne this
        · have hw := mem_closedBall.mpr (C.target e).le
          rw [← h] at hw
          exact disjoint_left.mp (C.separated _ _ vw) self hw
    · by_cases vw : v = w
      · exact vw ▸ endpt hp
      · exact (disjoint_left.mp (C.separated v w vw) self (armSub (portRadius hp) hs)).elim
  have contains (e : E) :
      ({D.vertex (ends e).1, D.vertex (ends e).2} : Set _) ⊆ range (P e) := by
    rintro x (he | he)
    · exact ⟨0, (P e).source.trans he.symm⟩
    · exact ⟨1, (P e).target.trans (mem_singleton_iff.mp he).symm⟩
  refine ⟨{ vertex := D.vertex, edge := fun e => P e, vertex_injective := D.vertex_injective,
            edge_embedding := fun e => ((P e).continuous.isClosedEmbedding (inj e)).isEmbedding,
            at_zero := fun e => (P e).source, at_one := fun e => (P e).target,
            vertex_incidence := ?_, edge_intersection := ?_ }, L, rfl,
    fun e => ⟨hLs e, hLh e, hLl e⟩, hLext, hLdisj, image⟩
  · intro e v
    refine ⟨center, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, (P e).source⟩
    · exact ⟨1, (P e).target⟩
  · intro e f hef
    refine Subset.antisymm ?_ (fun _ h => ⟨contains e h.1, contains f h.2⟩)
    rintro x ⟨hx, hy⟩
    rcases cases' hx with he | ⟨v, p, hp, he⟩ <;> rcases cases' hy with hf | ⟨w, q, hq, hf⟩
    · exact (disjoint_left.mp (hLdisj e f hef) he hf).elim
    · exact (hef (armChain hq hf he).2.symm).elim
    · exact (hef (armChain hp he hf).2).elim
    · obtain ⟨rfl, rfl⟩ := armArm hef hp hq he hf
      have mem {g} (h : v = (ends g).1 ∨ v = (ends g).2) : D.vertex v ∈
          ({D.vertex (ends g).1, D.vertex (ends g).2} : Set _) := by
        rcases h with rfl | rfl <;> simp
      exact ⟨mem (endpt hp), mem (endpt hq)⟩

end FractionalPlanar.Recursion
