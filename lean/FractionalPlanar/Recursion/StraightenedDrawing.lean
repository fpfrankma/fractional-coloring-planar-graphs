import FractionalPlanar.Recursion.RadialIntersections
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Subpath

namespace FractionalPlanar.Recursion
open Set Metric

private theorem join_inj {X : Type*} [TopologicalSpace X] {x y z : X}
    (P : Path x y) (Q : Path y z) (hp : Function.Injective P) (hq : Function.Injective Q)
    (meet : range P ∩ range Q ⊆ {y}) : Function.Injective (P.trans Q) := by
  have cross {i j : unitInterval} (h : P i = Q j) : j = 0 := by
    apply hq
    rw [Q.source, ← h]
    exact meet ⟨⟨i,rfl⟩,⟨j,h.symm⟩⟩
  intro s t h
  apply Subtype.ext
  simp only [Path.trans_apply] at h
  split at h <;> split at h
  · have := congrArg Subtype.val (hp h)
    dsimp at this
    linarith
  · have := congrArg Subtype.val (cross h)
    dsimp at this
    linarith
  · have := congrArg Subtype.val (cross h.symm)
    dsimp at this
    linarith
  · have := congrArg Subtype.val (hq h)
    dsimp at this
    linarith

private theorem segment_inj {x y : ℝ × ℝ} (ne : x ≠ y) :
    Function.Injective (Path.segment x y) :=
  fun _ _ h => Subtype.ext (AffineMap.lineMap_injective (k := ℝ) ne h)

variable {V E : Type*} {ends : E → V × V} {D : PlanarArcDrawing ends}
    {r a b} (C : SquareCuts D r a b)

private abbrev core (e : E) := D.edge e '' Icc (a e) (b e)
private abbrev arm (v : V) (p : ℝ × ℝ) := segment ℝ (D.vertex v) p

private def incidentPort (e : E) (v : V) (p : ℝ × ℝ) : Prop :=
  ((ends e).1 = v ∧ D.edge e (a e) = p) ∨ ((ends e).2 = v ∧ D.edge e (b e) = p)

include C
private theorem port_core {e v p} (h : incidentPort (D := D) (a := a) (b := b) e v p) :
    p ∈ core (D := D) (a := a) (b := b) e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact ⟨_,⟨le_rfl,(C.internal e).2.1.le⟩,rfl⟩
  · exact ⟨_,⟨(C.internal e).2.1.le,le_rfl⟩,rfl⟩

private theorem arm_core {e f v p x}
    (h : incidentPort (D := D) (a := a) (b := b) e v p)
    (hx : x ∈ arm (D := D) v p) (hy : x ∈ core (D := D) (a := a) (b := b) f) :
    x = p ∧ e = f := by
  have eq : x ∈ ({p} : Set _) := (C.radial_intersections ⟨e,h⟩).1 ▸
    (show x ∈ arm (D := D) v p ∩ (⋃ g, core (D := D) (a := a) (b := b) g) from
      ⟨hx,mem_iUnion.mpr ⟨f,hy⟩⟩)
  change x = p at eq
  subst x
  exact ⟨rfl, by_contra fun ne => disjoint_left.mp (C.disjoint e f ne) (port_core C h) hy⟩

private theorem arm_arm {e f v w p q x} (ne : e ≠ f)
    (h : incidentPort (D := D) (a := a) (b := b) e v p)
    (k : incidentPort (D := D) (a := a) (b := b) f w q)
    (hx : x ∈ arm (D := D) v p) (hy : x ∈ arm (D := D) w q) :
    x = D.vertex v ∧ v = w := by
  have R := C.radial_intersections ⟨e,h⟩
  by_cases vw : v = w
  · subst w
    have pq : p ≠ q := fun he => disjoint_left.mp (C.disjoint e f ne)
      (port_core C h) (he ▸ port_core C k)
    exact ⟨show x ∈ ({D.vertex v} : Set _) from (R.2.1 q ⟨f,k⟩ pq) ▸ (show x ∈ arm (D := D) v p ∩ arm (D := D) v q from ⟨hx,hy⟩),rfl⟩
  · exact (disjoint_left.mp (R.2.2 w vw q ⟨f,k⟩) hx hy).elim

private theorem replacement_path (e : E) :
    ∃ P : Path (D.vertex (ends e).1) (D.vertex (ends e).2), Function.Injective P ∧
      range P = (arm (D := D) (ends e).1 (D.edge e (a e)) ∪ core (D := D) (a := a) (b := b) e)
        ∪ arm (D := D) (ends e).2 (D.edge e (b e)) := by
  let γ : Path (D.vertex (ends e).1) (D.vertex (ends e).2) :=
    ⟨⟨D.edge e,(D.edge_embedding e).continuous⟩,D.at_zero e,D.at_one e⟩
  let L := Path.segment (D.vertex (ends e).1) (D.edge e (a e))
  let M := γ.subpath (a e) (b e)
  let R := Path.segment (D.edge e (b e)) (D.vertex (ends e).2)
  have lm : range L = arm (D := D) (ends e).1 (D.edge e (a e)) := Path.range_segment ..
  have mm : range M = core (D := D) (a := a) (b := b) e :=
    γ.range_subpath_of_le _ _ (C.internal e).2.1.le
  have rm : range R = arm (D := D) (ends e).2 (D.edge e (b e)) := by
    rw [arm,segment_symm]
    exact Path.range_segment ..
  have injM : Function.Injective M := by
    intro s t eq
    have h := congrArg Subtype.val ((D.edge_embedding e).injective eq)
    change (1 - (s:ℝ)) * (a e:ℝ) + _ = (1 - (t:ℝ)) * (a e:ℝ) + _ at h
    apply Subtype.ext
    have ab : (a e:ℝ) < (b e:ℝ) := (C.internal e).2.1
    apply mul_right_cancel₀ (sub_ne_zero.mpr ab.ne')

    linarith only [h]
  have pos {v : V} {p : ℝ × ℝ} (h : dist p (D.vertex v) = r v) : p ≠ D.vertex v := by
    rintro rfl
    simpa using (C.positive v).trans_le h.ge
  have src : incidentPort (D := D) (a := a) (b := b) e _ _ := Or.inl ⟨rfl,rfl⟩
  have tgt : incidentPort (D := D) (a := a) (b := b) e _ _ := Or.inr ⟨rfl,rfl⟩
  have ne : (ends e).1 ≠ (ends e).2 := by
    intro he
    have eq := (D.at_zero e).trans ((congrArg D.vertex he).trans (D.at_one e).symm)
    exact (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Subtype.val ((D.edge_embedding e).injective eq))
  have injLM := join_inj L M (segment_inj (pos (C.source e)).symm) injM (by
    rw [lm,mm]
    exact fun _ h => (arm_core C src h.1 h.2).1)
  refine ⟨(L.trans M).trans R,join_inj _ _ injLM (segment_inj (pos (C.target e))) ?_,?_⟩
  · rw [Path.trans_range,lm,mm,rm]
    rintro x ⟨hl | hm,hr⟩
    · exact (disjoint_left.mp ((C.radial_intersections ⟨e,src⟩).2.2 _ ne _ ⟨e,tgt⟩) hl hr).elim
    · exact (arm_core C tgt hr hm).1
  · rw [Path.trans_range,Path.trans_range,lm,mm,rm]

/-- “Replace the discarded tails with straight segments from each vertex to
its chosen ports ... [preserving] the planar arc drawing.” For the supplied
simultaneous cuts, the vertices stay fixed and every edge image consists
exactly of the closed retained subarc and its two prescribed straight segments. -/
theorem SquareCuts.exists_straightenedDrawing :
    ∃ D' : PlanarArcDrawing ends, D'.vertex = D.vertex ∧ ∀ e,
      range (D'.edge e) =
        (segment ℝ (D.vertex (ends e).1) (D.edge e (a e)) ∪ D.edge e '' Icc (a e) (b e))
        ∪ segment ℝ (D.vertex (ends e).2) (D.edge e (b e)) := by
  classical
  choose P inj image using replacement_path C
  let endpoint (e : E) (v : V) := v = (ends e).1 ∨ v = (ends e).2
  let port := incidentPort (D := D) (a := a) (b := b)
  have endpt {e v p} (h : port e v p) : endpoint e v := by
    rcases h with h | h
    · exact Or.inl h.1.symm
    · exact Or.inr h.1.symm
  have cases' {e x} (h : x ∈ range (P e)) :
      x ∈ core (D := D) (a := a) (b := b) e ∨ ∃ v p, port e v p ∧ x ∈ arm (D := D) v p := by
    rw [image] at h
    rcases h with (hl | hm) | hr
    · exact Or.inr ⟨_,_,Or.inl ⟨rfl,rfl⟩,hl⟩
    · exact Or.inl hm
    · exact Or.inr ⟨_,_,Or.inr ⟨rfl,rfl⟩,hr⟩
  have center {e v} (h : D.vertex v ∈ range (P e)) : endpoint e v := by
    have self := mem_closedBall_self (x := D.vertex v) (C.positive v).le
    rcases cases' h with hm | ⟨w,p,hp,hs⟩
    · have hh : D.vertex v ∈ cutPorts D a b v :=
        C.retained_inter_square v ▸ ⟨mem_iUnion.mpr ⟨e,hm⟩,self⟩
      obtain ⟨f, ⟨rfl,eq⟩ | ⟨rfl,eq⟩⟩ := hh
      · have := C.source f
        rw [eq,dist_self] at this
        exact ((C.positive _).ne this).elim
      · have := C.target f
        rw [eq,dist_self] at this
        exact ((C.positive _).ne this).elim
    · by_cases vw : v = w
      · exact vw ▸ endpt hp
      have radius : dist p (D.vertex w) = r w := by
        rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact C.source _
        · exact C.target _
      exact (disjoint_left.mp (C.separated v w vw) self
        ((convex_closedBall _ _).segment_subset (mem_closedBall_self (C.positive w).le)
          (mem_closedBall.mpr radius.le) hs)).elim
  have contains (e : E) : ({D.vertex (ends e).1,D.vertex (ends e).2} : Set _) ⊆ range (P e) := by
    rintro x (he | he)
    · exact ⟨0,(P e).source.trans he.symm⟩
    · exact ⟨1,(P e).target.trans (mem_singleton_iff.mp he).symm⟩
  refine ⟨{ vertex := D.vertex, edge := fun e => P e, vertex_injective := D.vertex_injective,
            edge_embedding := fun e => ((P e).continuous.isClosedEmbedding (inj e)).isEmbedding,
            at_zero := fun e => (P e).source, at_one := fun e => (P e).target,
            vertex_incidence := ?_, edge_intersection := ?_ },rfl,image⟩
  · intro e v
    refine ⟨center,?_⟩
    rintro (rfl | rfl)
    · exact ⟨0,(P e).source⟩
    · exact ⟨1,(P e).target⟩
  · intro e f ne
    refine Subset.antisymm ?_ (fun _ h => ⟨contains e h.1,contains f h.2⟩)
    rintro x ⟨hx,hy⟩
    rcases cases' hx with he | ⟨v,p,hp,he⟩ <;> rcases cases' hy with hf | ⟨w,q,hq,hf⟩
    · exact (disjoint_left.mp (C.disjoint e f ne) he hf).elim
    · exact (ne (arm_core C hq hf he).2.symm).elim
    · exact (ne (arm_core C hp he hf).2).elim
    · obtain ⟨rfl,rfl⟩ := arm_arm C ne hp hq he hf
      have mem {g} (h : endpoint g v) : D.vertex v ∈
          ({D.vertex (ends g).1,D.vertex (ends g).2} : Set _) := by
        rcases h with rfl | rfl <;> simp
      exact ⟨mem (endpt hp),mem (endpt hq)⟩

end FractionalPlanar.Recursion