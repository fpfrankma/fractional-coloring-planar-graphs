import FractionalPlanar.Recursion.PolygonalChain
import FractionalPlanar.Recursion.PortEscape
import FractionalPlanar.Recursion.SimultaneousCuts
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.ProjIcc

/-! # Polygonal approximation of a retained core

Blueprint A4 (`core_polygonal_approximation`), using the port-dependent escape
radius: for every edge and every `ρ > 0`, there is a polygonal chain from the
source port to the target port, inside the `ρ`-thickening of the retained core,
whose points other than the two ports lie outside every closed vertex square.
The chain need not be simple; chain simplification (A1) is separate. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- Blueprint A4: “For each `e` and each `ρ > 0` there is a list `L` with
`L.head = p_a e`, `L.getLast = p_b e`, `chainSet L ⊆ thickening ρ (Core e)` and
`chainSet L \ {p_a e, p_b e} ⊆ (⋃ v, Sq v)ᶜ`.” The end segments escape through
the port-dependent radius of `exists_port_escape_radius`; the middle is an
inscribed chain of a compact exterior piece of the arc. -/
theorem SquareCuts.exists_core_polygonal_approx {V E : Type*} [Finite V] {ends : E → V × V}
    {D : PlanarArcDrawing ends} {r : V → ℝ} {a b : E → unitInterval}
    (C : SquareCuts D r a b) (e : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L : List (ℝ × ℝ), L ≠ [] ∧
      chainSet (D.edge e (a e) :: (L ++ [D.edge e (b e)])) ⊆
        thickening ρ (D.edge e '' Icc (a e) (b e)) ∧
      chainSet (D.edge e (a e) :: (L ++ [D.edge e (b e)])) \ {D.edge e (a e), D.edge e (b e)} ⊆
        (⋃ v, closedBall (D.vertex v) (r v))ᶜ := by
  classical
  -- the arc as a continuous map on `ℝ`
  let γ : ℝ → ℝ × ℝ := fun t => D.edge e (projIcc 0 1 zero_le_one t)
  have γcont : Continuous γ := (D.edge_embedding e).continuous.comp continuous_projIcc
  have γval (t : unitInterval) : γ t = D.edge e t := by
    simp only [γ, projIcc_val]
  set u := (ends e).1 with hu
  set w := (ends e).2 with hw
  set pa := D.edge e (a e) with hpa
  set pb := D.edge e (b e) with hpb
  have ab := (C.internal e)
  have alt : (a e : ℝ) < b e := ab.2.1
  have a0 : (0 : ℝ) ≤ a e := (a e).property.1
  have b1 : (b e : ℝ) ≤ 1 := (b e).property.2
  -- the exterior of all closed squares is open
  have Uopen : IsOpen (⋃ v, closedBall (D.vertex v) (r v))ᶜ :=
    (isClosed_iUnion_of_finite fun v => isClosed_closedBall).isOpen_compl
  -- interior arc points are exterior
  have exterior {t : ℝ} (ht : t ∈ Ioo (a e : ℝ) (b e)) :
      γ t ∈ (⋃ v, closedBall (D.vertex v) (r v))ᶜ := by
    intro hin
    obtain ⟨v, hv⟩ := mem_iUnion.mp hin
    have t01 : t ∈ Icc (0 : ℝ) 1 := ⟨a0.trans ht.1.le, ht.2.le.trans b1⟩
    have : γ t = D.edge e ⟨t, t01⟩ := by simp only [γ, projIcc_of_mem _ t01]
    rw [this] at hv
    exact C.outside e v ⟨t, t01⟩ ⟨Subtype.mk_lt_mk.mpr ht.1, Subtype.mk_lt_mk.mpr ht.2⟩ hv
  -- escape radii at the two ports and clearance from the other squares
  obtain ⟨εa, hεa, escA⟩ := exists_port_escape_radius (D.vertex u) pa (r u)
    (show pa ∈ sphere (D.vertex u) (r u) from C.source e)
  obtain ⟨εb, hεb, escB⟩ := exists_port_escape_radius (D.vertex w) pb (r w)
    (show pb ∈ sphere (D.vertex w) (r w) from C.target e)
  have clear (v₀ : V) (p : ℝ × ℝ) (hp : p ∈ closedBall (D.vertex v₀) (r v₀)) :
      ∃ η > 0, ∀ x ∈ ball p η, ∀ v, v ≠ v₀ → x ∉ closedBall (D.vertex v) (r v) := by
    have op : IsOpen (⋃ v ∈ ({v | v ≠ v₀} : Set V), closedBall (D.vertex v) (r v))ᶜ :=
      (Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ => isClosed_closedBall).isOpen_compl
    have mem : p ∈ (⋃ v ∈ ({v | v ≠ v₀} : Set V), closedBall (D.vertex v) (r v))ᶜ := by
      intro h
      obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (C.separated v v₀ hv) hpv hp
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp op p mem
    exact ⟨η, hη, fun x hx v hv hxv => hball hx (mem_iUnion₂.mpr ⟨v, hv, hxv⟩)⟩
  obtain ⟨ηa, hηa, clearA⟩ := clear u pa (mem_closedBall.mpr (C.source e).le)
  obtain ⟨ηb, hηb, clearB⟩ := clear w pb (mem_closedBall.mpr (C.target e).le)
  set η := min ρ (min (min εa εb) (min ηa ηb)) with hη
  have ηpos : 0 < η := by positivity
  have ηρ : η ≤ ρ := min_le_left _ _
  have ηεa : η ≤ εa := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ηεb : η ≤ εb := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ηηa : η ≤ ηa := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ηηb : η ≤ ηb := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- parameters near the two ends
  have γa : γ (a e) = pa := γval (a e)
  have γb : γ (b e) = pb := γval (b e)
  obtain ⟨δa, hδa, nearA⟩ := Metric.continuousAt_iff.mp (γcont.continuousAt (x := (a e : ℝ))) η ηpos
  obtain ⟨δb, hδb, nearB⟩ := Metric.continuousAt_iff.mp (γcont.continuousAt (x := (b e : ℝ))) η ηpos
  set m := ((b e : ℝ) - a e) / 3 with hm
  have mpos : 0 < m := by rw [hm]; linarith
  set t₁ := (a e : ℝ) + min (δa / 2) m with ht₁
  set t₂ := (b e : ℝ) - min (δb / 2) m with ht₂
  have t₁a : (a e : ℝ) < t₁ := by
    rw [ht₁]
    have : 0 < min (δa / 2) m := lt_min (by positivity) mpos
    linarith
  have t₂b : t₂ < b e := by
    rw [ht₂]
    have : 0 < min (δb / 2) m := lt_min (by positivity) mpos
    linarith
  have t₁₂ : t₁ < t₂ := by
    rw [ht₁, ht₂]
    have h1 := min_le_right (δa / 2) m
    have h2 := min_le_right (δb / 2) m
    rw [hm] at h1 h2 ⊢
    linarith
  have nearA' {t : ℝ} (ht : t ∈ Icc (a e : ℝ) t₁) : γ t ∈ ball pa η := by
    rw [mem_ball, ← γa]
    apply nearA
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    have := min_le_left (δa / 2) m
    rw [ht₁] at ht
    linarith [ht.2]
  have nearB' {t : ℝ} (ht : t ∈ Icc t₂ (b e : ℝ)) : γ t ∈ ball pb η := by
    rw [mem_ball, ← γb]
    apply nearB
    rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
    have := min_le_left (δb / 2) m
    rw [ht₂] at ht
    linarith [ht.1]
  -- the compact middle piece and its clearance
  set M := γ '' Icc t₁ t₂ with hM
  have Mcompact : IsCompact M := isCompact_Icc.image γcont
  have Mext : M ⊆ (⋃ v, closedBall (D.vertex v) (r v))ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact exterior ⟨t₁a.trans_le ht.1, ht.2.trans_lt t₂b⟩
  have Mcore : M ⊆ D.edge e '' Icc (a e) (b e) := by
    rintro _ ⟨t, ht, rfl⟩
    have t01 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨a0.trans (t₁a.le.trans ht.1), (ht.2.trans t₂b.le).trans b1⟩
    refine ⟨⟨t, t01⟩, ⟨Subtype.mk_le_mk.mpr (t₁a.le.trans ht.1),
      Subtype.mk_le_mk.mpr (ht.2.trans t₂b.le)⟩, ?_⟩
    simp only [γ, projIcc_of_mem _ t01]
  obtain ⟨ρ₁, hρ₁, thick⟩ := Mcompact.exists_thickening_subset_open Uopen Mext
  set ρ' := min ρ ρ₁ with hρ'
  have ρ'pos : 0 < ρ' := lt_min hρ hρ₁
  have half_pos : 0 < ρ' / 2 := by positivity
  have halfρ : ρ' / 2 ≤ ρ := by
    have := min_le_left ρ ρ₁
    rw [← hρ'] at this
    linarith
  have halfρ₁ : ρ' / 2 ≤ ρ₁ := by
    have := min_le_right ρ ρ₁
    rw [← hρ'] at this
    linarith
  -- uniform continuity on the middle parameter interval
  obtain ⟨δ', hδ', uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc t₁ t₂) γcont.continuousOn)
    (ρ' / 2) half_pos
  set st := δ' / 2 with hst
  have stpos : 0 < st := by positivity
  have stlt : st < δ' := by rw [hst]; linarith
  -- inscribed chain of the middle piece
  have chain : ∀ n : ℕ, ∀ x y : ℝ, t₁ ≤ x → y ≤ t₂ → x ≤ y → y - x ≤ n * st →
      ∃ L' : List (ℝ × ℝ), chainSet (γ x :: L') ⊆ thickening (ρ' / 2) M ∧
        (γ x :: L').getLast (List.cons_ne_nil _ _) = γ y := by
    intro n
    induction n with
    | zero =>
      intro x y hx hy hxy hn
      have : y = x := by
        simp only [Nat.cast_zero, zero_mul] at hn
        linarith
      subst this
      exact ⟨[], by simp, by simp⟩
    | succ n ih =>
      intro x y hx hy hxy hn
      have memM (z : ℝ) (hz : t₁ ≤ z) (hz' : z ≤ t₂) : γ z ∈ M := ⟨z, ⟨hz, hz'⟩, rfl⟩
      have step (z z' : ℝ) (hz : t₁ ≤ z) (hz' : z' ≤ t₂) (hzz : z ≤ z') (hlt : z' - z < δ') :
          segment ℝ (γ z) (γ z') ⊆ thickening (ρ' / 2) M := by
        have hd : dist (γ z') (γ z) < ρ' / 2 := by
          apply uc z' ⟨hz.trans hzz, hz'⟩ z ⟨hz, hzz.trans hz'⟩
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          exact hlt
        exact ((convex_ball _ _).segment_subset (mem_ball_self half_pos) (mem_ball.mpr hd)).trans
          (ball_subset_thickening (memM z hz (hzz.trans hz')) _)
      by_cases h : y - x ≤ st
      · refine ⟨[γ y], ?_, by simp⟩
        rw [chainSet_pair]
        exact step x y hx hy hxy (by linarith)
      · push Not at h
        obtain ⟨L'', hL'', last⟩ := ih (x + st) y (by linarith) hy (by linarith)
          (by push_cast at hn ⊢; linarith)
        refine ⟨γ (x + st) :: L'', ?_, ?_⟩
        · rw [chainSet_cons_cons]
          exact union_subset (step x (x + st) hx (by linarith) (by linarith) (by linarith)) hL''
        · rw [List.getLast_cons_cons]
          exact last
  obtain ⟨L', hL', last⟩ := chain ⌈(t₂ - t₁) / st⌉₊ t₁ t₂ le_rfl le_rfl t₁₂.le (by
    have h := Nat.le_ceil ((t₂ - t₁) / st)
    rw [div_le_iff₀ stpos] at h
    exact h)
  -- assemble the chain and verify the two inclusions
  refine ⟨γ t₁ :: L', List.cons_ne_nil _ _, ?_, ?_⟩
  · -- inside the thickening of the core
    have pamem : pa ∈ D.edge e '' Icc (a e) (b e) := ⟨a e, ⟨le_rfl, ab.2.1.le⟩, rfl⟩
    have pbmem : pb ∈ D.edge e '' Icc (a e) (b e) := ⟨b e, ⟨ab.2.1.le, le_rfl⟩, rfl⟩
    rw [List.cons_append, chainSet_cons_cons, ← List.cons_append,
      chainSet_append_singleton _ (List.cons_ne_nil _ _), last]
    refine union_subset ?_ (union_subset ?_ ?_)
    · refine ((convex_ball _ _).segment_subset (mem_ball_self ηpos)
        (nearA' (t := t₁) ⟨t₁a.le, le_rfl⟩)).trans ?_
      exact (ball_subset_ball ηρ).trans (ball_subset_thickening pamem ρ)
    · exact hL'.trans ((thickening_mono halfρ M).trans (thickening_subset_of_subset ρ Mcore))
    · rw [segment_symm]
      refine ((convex_ball _ _).segment_subset (mem_ball_self ηpos)
        (nearB' (t := t₂) ⟨le_rfl, t₂b.le⟩)).trans ?_
      exact (ball_subset_ball ηρ).trans (ball_subset_thickening pbmem ρ)
  · -- exterior to the closed squares away from the ports
    rintro x ⟨hx, hxp⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxp
    rw [List.cons_append, chainSet_cons_cons, ← List.cons_append,
      chainSet_append_singleton _ (List.cons_ne_nil _ _), last] at hx
    rcases hx with hx | hx | hx
    · -- the first end segment
      have inball : x ∈ ball pa η :=
        (convex_ball _ _).segment_subset (mem_ball_self ηpos) (nearA' (t := t₁) ⟨t₁a.le, le_rfl⟩) hx
      intro hin
      obtain ⟨v, hv⟩ := mem_iUnion.mp hin
      by_cases hvu : v = u
      · rw [hvu] at hv
        have ext : γ t₁ ∉ closedBall (D.vertex u) (r u) := fun h =>
          exterior ⟨t₁a, t₁₂.trans t₂b⟩ (mem_iUnion.mpr ⟨u, h⟩)
        have hd : dist (γ t₁) pa < εa :=
          lt_of_lt_of_le (mem_ball.mp (nearA' (t := t₁) ⟨t₁a.le, le_rfl⟩)) ηεa
        have := escA (γ t₁) ext hd
        have hx' : x ∈ segment ℝ pa (γ t₁) ∩ closedBall (D.vertex u) (r u) := ⟨hx, hv⟩
        rw [this] at hx'
        exact hxp.1 hx'
      · exact clearA x (ball_subset_ball ηηa inball) v hvu hv
    · exact thick (thickening_mono halfρ₁ M (hL' hx))
    · -- the last end segment
      rw [segment_symm] at hx
      have inball : x ∈ ball pb η :=
        (convex_ball _ _).segment_subset (mem_ball_self ηpos) (nearB' (t := t₂) ⟨le_rfl, t₂b.le⟩) hx
      intro hin
      obtain ⟨v, hv⟩ := mem_iUnion.mp hin
      by_cases hvw : v = w
      · rw [hvw] at hv
        have ext : γ t₂ ∉ closedBall (D.vertex w) (r w) := fun h =>
          exterior ⟨t₁a.trans t₁₂, t₂b⟩ (mem_iUnion.mpr ⟨w, h⟩)
        have hd : dist (γ t₂) pb < εb :=
          lt_of_lt_of_le (mem_ball.mp (nearB' (t := t₂) ⟨le_rfl, t₂b.le⟩)) ηεb
        have := escB (γ t₂) ext hd
        have hx' : x ∈ segment ℝ pb (γ t₂) ∩ closedBall (D.vertex w) (r w) := ⟨hx, hv⟩
        rw [this] at hx'
        exact hxp.2 hx'
      · exact clearB x (ball_subset_ball ηηb inball) v hvw hv

end FractionalPlanar.Recursion
