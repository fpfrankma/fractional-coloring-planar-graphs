import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import FractionalPlanar.Recursion.WindingAngle
import FractionalPlanar.Recursion.SeparatedPoints

/-! # The Euler lower bound on the number of faces of a system of polygonal chains

A *chain system* (`IsChainSystem`) is a finite family of polygonal chains
`M i` between the positions of the two ends of `i`, such that the midpoint of
the first segment of each chain is a clean point: it lies on no other segment
of that chain, on no other chain and on no vertex. Nothing else is assumed; in
particular chains may cross away from these midpoints.

`IsChainSystem.exists_separated` proves by induction on the set `S` of chains
that the complement of the trace of `S` has at least
`|S| - |V| + 1 + c(S)` components, where `c(S)` is the number of connected
components of the graph on `V` whose edges are the end pairs of `S`. The
components are counted by representatives.

The induction adds one chain `e`. If its ends are not yet connected, `c` drops
by one and no face is needed. If they are connected, the winding angle of the
closed walk formed by `M e` and a connecting walk differs by `2π` between the
two sides of the clean midpoint, while it is locally constant off the trace,
so the two sides are in different components (polygonal separation by a
winding number; no Jordan curve theorem for general curves is used). -/

namespace FractionalPlanar.Recursion
open Set Filter Topology

variable {V ι : Type}

/-- The trace of the chains in `S`, with all vertex positions. -/
def chainTrace (pos : V → ℝ × ℝ) (M : ι → List (ℝ × ℝ)) (S : Finset ι) : Set (ℝ × ℝ) :=
  range pos ∪ ⋃ i ∈ S, chainSet (M i)

/-- The simple graph on `V` in which two distinct vertices are adjacent when
they are the two ends of some `i ∈ S`. -/
def endsGraph (ends : ι → V × V) (S : Finset ι) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => ∃ i ∈ S, ends i = (a, b)

/-- A system of polygonal chains with a clean point on each chain. For every
`i`, the vertex list `M i` starts at the position of the first end of `i`, has
a second vertex `b` different from it, ends at the position of the second end,
and the midpoint of its first segment lies neither on the rest of the chain,
nor on a vertex position, nor on any other chain. -/
structure IsChainSystem (pos : V → ℝ × ℝ) (ends : ι → V × V) (M : ι → List (ℝ × ℝ)) : Prop where
  shape : ∀ i, ∃ (b : ℝ × ℝ) (B : List (ℝ × ℝ)), M i = pos (ends i).1 :: b :: B ∧
    pos (ends i).1 ≠ b ∧
    (M i).getLast? = some (pos (ends i).2) ∧
    midpoint ℝ (pos (ends i).1) b ∉ chainSet (b :: B) ∧
    midpoint ℝ (pos (ends i).1) b ∉ range pos ∧
    ∀ j, j ≠ i → midpoint ℝ (pos (ends i).1) b ∉ chainSet (M j)

theorem chainTrace_insert [DecidableEq ι] (pos : V → ℝ × ℝ) (M : ι → List (ℝ × ℝ))
    (S : Finset ι) (e : ι) :
    chainTrace pos M (insert e S) = chainTrace pos M S ∪ chainSet (M e) := by
  unfold chainTrace
  rw [Finset.set_biUnion_insert, union_comm (chainSet (M e)), union_assoc]

theorem isClosed_chainTrace [Finite V] (pos : V → ℝ × ℝ) (M : ι → List (ℝ × ℝ))
    (S : Finset ι) : IsClosed (chainTrace pos M S) :=
  (finite_range pos).isClosed.union
    (isClosed_biUnion_finset fun i _ => (chainSet_isCompact (M i)).isClosed)

/-- `x` and `y` are joined off `T` by an angle function: a real function,
continuous off `T`, whose rotation sends the direction from any point `p` off
`T` to `pos x` to the direction from `p` to `pos y`. -/
def ChainConn (pos : V → ℝ × ℝ) (T : Set (ℝ × ℝ)) (x y : V) : Prop :=
  ∃ g : ℝ × ℝ → ℝ, ContinuousOn g Tᶜ ∧ ∀ p, p ∉ T → ∃ ρ : ℝ, 0 < ρ ∧
    Complex.exp (g p * Complex.I) * (toC (pos x) - toC p) = ρ * (toC (pos y) - toC p)

theorem ChainConn.refl (pos : V → ℝ × ℝ) (T : Set (ℝ × ℝ)) (x : V) : ChainConn pos T x x :=
  ⟨fun _ => 0, continuousOn_const, fun _ _ => ⟨1, one_pos, by simp⟩⟩

theorem ChainConn.symm {pos : V → ℝ × ℝ} {T : Set (ℝ × ℝ)} {x y : V}
    (h : ChainConn pos T x y) : ChainConn pos T y x := by
  obtain ⟨g, gc, ge⟩ := h
  refine ⟨fun p => -g p, gc.neg, fun p hp => ?_⟩
  obtain ⟨ρ, hρ, e⟩ := ge p hp
  refine ⟨ρ⁻¹, inv_pos.mpr hρ, ?_⟩
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hE : Complex.exp ((-g p : ℝ) * Complex.I) = (Complex.exp (g p * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [hE, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)]
  calc toC (pos y) - toC p = (ρ : ℂ)⁻¹ * (ρ * (toC (pos y) - toC p)) := by field_simp
    _ = (ρ : ℂ)⁻¹ * (Complex.exp (g p * Complex.I) * (toC (pos x) - toC p)) := by rw [e]
    _ = Complex.exp (g p * Complex.I) * (((ρ⁻¹ : ℝ) : ℂ) * (toC (pos x) - toC p)) := by
      push_cast
      ring

theorem ChainConn.trans {pos : V → ℝ × ℝ} {T : Set (ℝ × ℝ)} {x y z : V}
    (h₁ : ChainConn pos T x y) (h₂ : ChainConn pos T y z) : ChainConn pos T x z := by
  obtain ⟨g₁, c₁, k₁⟩ := h₁
  obtain ⟨g₂, c₂, k₂⟩ := h₂
  refine ⟨fun p => g₁ p + g₂ p, c₁.add c₂, fun p hp => ?_⟩
  obtain ⟨ρ₁, r₁, e₁⟩ := k₁ p hp
  obtain ⟨ρ₂, r₂, e₂⟩ := k₂ p hp
  refine ⟨ρ₁ * ρ₂, mul_pos r₁ r₂, ?_⟩
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  calc Complex.exp (g₁ p * Complex.I) * Complex.exp (g₂ p * Complex.I) * (toC (pos x) - toC p)
      = Complex.exp (g₂ p * Complex.I) *
          (Complex.exp (g₁ p * Complex.I) * (toC (pos x) - toC p)) := by ring
    _ = Complex.exp (g₂ p * Complex.I) * (ρ₁ * (toC (pos y) - toC p)) := by rw [e₁]
    _ = ρ₁ * (Complex.exp (g₂ p * Complex.I) * (toC (pos y) - toC p)) := by ring
    _ = ρ₁ * (ρ₂ * (toC (pos z) - toC p)) := by rw [e₂]
    _ = ((ρ₁ * ρ₂ : ℝ) : ℂ) * (toC (pos z) - toC p) := by
      push_cast
      ring

variable {pos : V → ℝ × ℝ} {ends : ι → V × V} {M : ι → List (ℝ × ℝ)}

/-- The two ends of a chain of `S` are joined by the winding angle of the chain. -/
theorem IsChainSystem.chainConn_edge (h : IsChainSystem pos ends M) {S : Finset ι} {i : ι}
    (hi : i ∈ S) : ChainConn pos (chainTrace pos M S) (ends i).1 (ends i).2 := by
  obtain ⟨b, B, hM, -, hl, -⟩ := h.shape i
  have off : ∀ p, p ∉ chainTrace pos M S → p ∉ chainSet (M i) := fun p hp hm =>
    hp (Or.inr (mem_biUnion hi hm))
  refine ⟨fun p => windAngle p (M i), fun p hp =>
    (continuousAt_windAngle (M i) (off p hp)).continuousWithinAt, fun p hp => ?_⟩
  exact exp_windAngle (M i) _ _ (by rw [hM]; rfl) hl (off p hp)
    (fun e => hp (Or.inl ⟨(ends i).1, e.symm⟩))

/-- Vertices reachable from one another in the graph of end pairs of `S` are
joined by an angle function off the trace of `S`. -/
theorem IsChainSystem.chainConn_of_reachable (h : IsChainSystem pos ends M) {S : Finset ι}
    {x y : V} (r : (endsGraph ends S).Reachable x y) :
    ChainConn pos (chainTrace pos M S) x y := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact ChainConn.refl _ _ _
  | cons hadj _ ih =>
    refine ChainConn.trans ?_ ih
    rw [endsGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, ⟨i, hi, he⟩ | ⟨i, hi, he⟩⟩ := hadj
    · simpa [he] using h.chainConn_edge hi
    · simpa [he] using (h.chainConn_edge hi).symm

/-- Polygonal separation, for a finite vertex type. If the ends of a new chain
`e` are already joined off the trace of `S`, there are two points off the new
trace that lie in one component of the complement of the old trace and in
different components of the complement of the new one. `[Finite V]` is needed:
with infinitely many vertex positions the trace need not be closed and the
complement of the new trace can be empty. -/
theorem IsChainSystem.exists_sides [Finite V] [DecidableEq ι] (h : IsChainSystem pos ends M)
    {S : Finset ι} {e : ι} (he : e ∉ S)
    (hc : ChainConn pos (chainTrace pos M S) (ends e).2 (ends e).1) :
    ∃ p q, p ∉ chainTrace pos M (insert e S) ∧ q ∉ chainTrace pos M (insert e S) ∧
      q ∈ connectedComponentIn (chainTrace pos M S)ᶜ p ∧
      q ∉ connectedComponentIn (chainTrace pos M (insert e S))ᶜ p := by
  obtain ⟨b, B, hM, hab, hl, hmB, hmV, hmO⟩ := h.shape e
  obtain ⟨g, gc, ge⟩ := hc
  obtain ⟨a, ha⟩ : ∃ a, a = pos (ends e).1 := ⟨_, rfl⟩
  rw [← ha] at hM hab hmB hmV hmO ge
  obtain ⟨T, hT⟩ : ∃ T, T = chainTrace pos M S := ⟨_, rfl⟩
  have hTc : IsClosed T := hT ▸ isClosed_chainTrace pos M S
  have hins : chainTrace pos M (insert e S) = T ∪ (segment ℝ a b ∪ chainSet (b :: B)) := by
    rw [chainTrace_insert, hM, chainSet_cons_cons, hT]
  rw [hins, ← hT]
  rw [← hT] at gc ge
  obtain ⟨m, hm⟩ : ∃ m, m = midpoint ℝ a b := ⟨_, rfl⟩
  rw [← hm] at hmB hmV hmO
  have mT : m ∉ T := by
    rw [hT]
    rintro (hv | hv)
    · exact hmV hv
    · obtain ⟨j, hj, hmj⟩ := mem_iUnion₂.mp hv
      exact hmO j (fun e' => he (e' ▸ hj)) hmj
  have aT : a ∈ T := by
    rw [hT, ha]
    exact Or.inl ⟨_, rfl⟩
  -- the angle of the closed walk, and its part that is continuous at `m`
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun p => windAngle p (b :: B) + g p := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ × ℝ → ℝ, W = fun p => segAngle p a b + G p := ⟨_, rfl⟩
  have Gm : ContinuousAt G m := by
    rw [hG]
    exact (continuousAt_windAngle (b :: B) hmB).add
      (gc.continuousAt (hTc.isOpen_compl.mem_nhds mT))
  have Wc : ContinuousOn W (T ∪ (segment ℝ a b ∪ chainSet (b :: B)))ᶜ := by
    intro p hp
    have h1 : p ∉ T := fun h => hp (Or.inl h)
    have h2 : p ∉ segment ℝ a b := fun h => hp (Or.inr (Or.inl h))
    have h3 : p ∉ chainSet (b :: B) := fun h => hp (Or.inr (Or.inr h))
    rw [hW, hG]
    exact ((continuousAt_segAngle h2).add ((continuousAt_windAngle (b :: B) h3).add
      (gc.continuousAt (hTc.isOpen_compl.mem_nhds h1)))).continuousWithinAt
  have one : ∀ p, p ∉ T ∪ (segment ℝ a b ∪ chainSet (b :: B)) →
      Complex.exp (W p * Complex.I) = 1 := by
    intro p hp
    have h1 : p ∉ T := fun h => hp (Or.inl h)
    have h23 : p ∉ chainSet (M e) := by
      rw [hM, chainSet_cons_cons]
      exact fun h => hp (Or.inr h)
    have hpa : p ≠ a := fun e' => h1 (e' ▸ aT)
    have hX : toC a - toC p ≠ 0 := toC_sub_ne_zero hpa
    obtain ⟨ρ₁, r₁, e₁⟩ := exp_windAngle (M e) a (pos (ends e).2) (by rw [hM]; rfl) hl h23 hpa
    obtain ⟨ρ₂, r₂, e₂⟩ := ge p h1
    have hWp : W p = windAngle p (M e) + g p := by
      rw [hW, hG, hM, windAngle_cons_cons, add_assoc]
    have key : Complex.exp (W p * Complex.I) * (toC a - toC p) =
        ((ρ₁ * ρ₂ : ℝ) : ℂ) * (toC a - toC p) := by
      rw [hWp, Complex.ofReal_add, add_mul, Complex.exp_add]
      calc Complex.exp (windAngle p (M e) * Complex.I) * Complex.exp (g p * Complex.I) *
            (toC a - toC p)
          = Complex.exp (g p * Complex.I) *
              (Complex.exp (windAngle p (M e) * Complex.I) * (toC a - toC p)) := by ring
        _ = Complex.exp (g p * Complex.I) * (ρ₁ * (toC (pos (ends e).2) - toC p)) := by rw [e₁]
        _ = ρ₁ * (Complex.exp (g p * Complex.I) * (toC (pos (ends e).2) - toC p)) := by ring
        _ = ρ₁ * (ρ₂ * (toC a - toC p)) := by rw [e₂]
        _ = ((ρ₁ * ρ₂ : ℝ) : ℂ) * (toC a - toC p) := by
          push_cast
          ring
    have eq := mul_right_cancel₀ hX key
    have norm := congrArg (‖·‖) eq
    simp only [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos r₁ r₂)] at norm
    rw [eq, ← norm, Complex.ofReal_one]
  -- side points
  have γ0 : sidePoint a b 0 = m := by rw [hm, sidePoint_zero]
  have γpos : Tendsto (sidePoint a b) (𝓝[>] 0) (𝓝 m) := by
    have := (continuous_sidePoint a b).tendsto 0
    rw [γ0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have γneg : Tendsto (fun t => sidePoint a b (-t)) (𝓝[>] 0) (𝓝 m) := by
    have := ((continuous_sidePoint a b).comp continuous_neg).tendsto 0
    simp only [Function.comp_apply, neg_zero] at this
    rw [γ0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have Rc : IsClosed (T ∪ chainSet (b :: B)) := hTc.union (chainSet_isCompact _).isClosed
  have mR : m ∉ T ∪ chainSet (b :: B) := fun h => h.elim mT hmB
  have Ropen : (T ∪ chainSet (b :: B))ᶜ ∈ 𝓝 m := Rc.isOpen_compl.mem_nhds mR
  obtain ⟨δ, δpos, hball⟩ := Metric.mem_nhds_iff.mp (hTc.isOpen_compl.mem_nhds mT)
  have ballm : Metric.ball m δ ∈ 𝓝 m := Metric.ball_mem_nhds m δpos
  have lim : Tendsto (fun t => W (sidePoint a b t) - W (sidePoint a b (-t))) (𝓝[>] 0)
      (𝓝 (Real.pi + G m - (-Real.pi + G m))) := by
    have e1 : ∀ t, W (sidePoint a b t) = Complex.arg (sideQuot t) + G (sidePoint a b t) := by
      intro t
      rw [hW]
      simp only []
      rw [segAngle_sidePoint hab]
    have e2 : (fun t => W (sidePoint a b t) - W (sidePoint a b (-t))) = fun t =>
        (Complex.arg (sideQuot t) + G (sidePoint a b t)) -
          (Complex.arg (sideQuot (-t)) + G (sidePoint a b (-t))) := by
      funext t
      rw [e1, e1]
    rw [e2]
    exact (tendsto_arg_sideQuot_pos.add (Gm.tendsto.comp γpos)).sub
      (tendsto_arg_sideQuot_neg.add (Gm.tendsto.comp γneg))
  have big : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.pi < W (sidePoint a b t) - W (sidePoint a b (-t)) :=
    lim.eventually (lt_mem_nhds (by linarith [Real.pi_pos]))
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      W (sidePoint a b t) - W (sidePoint a b (-t)) < 3 * Real.pi :=
    lim.eventually (gt_mem_nhds (by linarith [Real.pi_pos]))
  have ev := ((((((γpos.eventually Ropen).and (γneg.eventually Ropen)).and
    (γpos.eventually ballm)).and (γneg.eventually ballm)).and big).and small).and
    self_mem_nhdsWithin
  obtain ⟨t, ⟨⟨⟨⟨⟨hR1, hR2⟩, hb1⟩, hb2⟩, hbig⟩, hsmall⟩, ht⟩ := ev.exists
  have ht0 : (0 : ℝ) < t := ht
  have off1 : sidePoint a b t ∉ T ∪ (segment ℝ a b ∪ chainSet (b :: B)) := by
    rintro (h1 | h1 | h1)
    · exact hR1 (Or.inl h1)
    · exact sidePoint_notMem_segment hab ht0.ne' h1
    · exact hR1 (Or.inr h1)
  have off2 : sidePoint a b (-t) ∉ T ∪ (segment ℝ a b ∪ chainSet (b :: B)) := by
    rintro (h1 | h1 | h1)
    · exact hR2 (Or.inl h1)
    · exact sidePoint_notMem_segment hab (neg_ne_zero.mpr ht0.ne') h1
    · exact hR2 (Or.inr h1)
  refine ⟨sidePoint a b t, sidePoint a b (-t), off1, off2, ?_, ?_⟩
  · exact ((convex_ball m δ).isPreconnected.subset_connectedComponentIn hb1 hball) hb2
  · intro hcomp
    -- the half-angle rotation takes the values `1` and `-1` only
    have hsub := connectedComponentIn_subset (T ∪ (segment ℝ a b ∪ chainSet (b :: B)))ᶜ
      (sidePoint a b t)
    have hcont : ContinuousOn (fun p => Complex.exp (((W p / 2 : ℝ) : ℂ) * Complex.I))
        (T ∪ (segment ℝ a b ∪ chainSet (b :: B)))ᶜ :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (Wc.div_const 2)).mul continuousOn_const)
    have hmaps : MapsTo (fun p => Complex.exp (((W p / 2 : ℝ) : ℂ) * Complex.I))
        (T ∪ (segment ℝ a b ∪ chainSet (b :: B)))ᶜ ({1, -1} : Set ℂ) := by
      intro p hp
      have sq : Complex.exp (((W p / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((W p / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add, ← one p hp]
        congr 1
        push_cast
        ring
      exact mul_self_eq_one_iff.mp sq
    have hconst := isPreconnected_connectedComponentIn.constant_of_mapsTo
      (toFinite ({1, -1} : Set ℂ)).isDiscrete (hcont.mono hsub) (hmaps.mono_left hsub)
      (mem_connectedComponentIn off1) hcomp
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hconst
    have hn' : ((W (sidePoint a b t) / 2 : ℝ) : ℂ) * Complex.I =
        ((W (sidePoint a b (-t)) / 2 + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hn]
      push_cast
      ring
    have hre : W (sidePoint a b t) / 2 = W (sidePoint a b (-t)) / 2 + n * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hn')
    have hD : W (sidePoint a b t) - W (sidePoint a b (-t)) = 4 * n * Real.pi := by linarith
    rw [hD] at hbig hsmall
    have l1 : (1 : ℝ) < 4 * n := by
      by_contra hle
      push Not at hle
      nlinarith [Real.pi_pos]
    have l2 : (4 : ℝ) * n < 3 := by
      by_contra hle
      push Not at hle
      nlinarith [Real.pi_pos]
    have l1' : (1 : ℤ) < 4 * n := by exact_mod_cast l1
    have l2' : (4 : ℤ) * n < 3 := by exact_mod_cast l2
    omega

/-! ### Counting the components of the graph of end pairs -/

theorem endsGraph_mono [DecidableEq ι] (ends : ι → V × V) (S : Finset ι) (e : ι) :
    endsGraph ends S ≤ endsGraph ends (insert e S) := by
  intro a b hab
  rw [endsGraph, SimpleGraph.fromRel_adj] at hab ⊢
  obtain ⟨hne, ⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩⟩ := hab
  · exact ⟨hne, Or.inl ⟨i, Finset.mem_insert_of_mem hi, hi'⟩⟩
  · exact ⟨hne, Or.inr ⟨i, Finset.mem_insert_of_mem hi, hi'⟩⟩

theorem finite_connectedComponent [Finite V] (H : SimpleGraph V) : Finite H.ConnectedComponent :=
  Finite.of_surjective H.connectedComponentMk fun c => Quot.exists_rep c

theorem componentMap_surjective [DecidableEq ι] (ends : ι → V × V) (S : Finset ι) (e : ι) :
    Function.Surjective (SimpleGraph.ConnectedComponent.map
      (SimpleGraph.Hom.ofLE (endsGraph_mono ends S e))) := by
  intro c
  obtain ⟨v, rfl⟩ := Quot.exists_rep c
  exact ⟨(endsGraph ends S).connectedComponentMk v, rfl⟩

/-- Adding an end pair does not increase the number of components. -/
theorem card_components_insert_le [Finite V] [DecidableEq ι] (ends : ι → V × V) (S : Finset ι)
    (e : ι) : Nat.card (endsGraph ends (insert e S)).ConnectedComponent ≤
      Nat.card (endsGraph ends S).ConnectedComponent := by
  have := finite_connectedComponent (endsGraph ends S)
  exact Nat.card_le_card_of_surjective _ (componentMap_surjective ends S e)

/-- Adding an end pair between two vertices that are not yet connected lowers
the number of components. -/
theorem card_components_insert_lt [Finite V] [DecidableEq ι] (ends : ι → V × V) (S : Finset ι)
    (e : ι) (hr : ¬ (endsGraph ends S).Reachable (ends e).2 (ends e).1) :
    Nat.card (endsGraph ends (insert e S)).ConnectedComponent + 1 ≤
      Nat.card (endsGraph ends S).ConnectedComponent := by
  have f1 := finite_connectedComponent (endsGraph ends S)
  have f2 := finite_connectedComponent (endsGraph ends (insert e S))
  have := Fintype.ofFinite (endsGraph ends S).ConnectedComponent
  have := Fintype.ofFinite (endsGraph ends (insert e S)).ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Nat.succ_le_of_lt
  apply Fintype.card_lt_of_surjective_not_injective _ (componentMap_surjective ends S e)
  intro inj
  apply hr
  have hne : (ends e).2 ≠ (ends e).1 := by
    intro h
    apply hr
    rw [h]
  have adj : (endsGraph ends (insert e S)).Adj (ends e).2 (ends e).1 := by
    rw [endsGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inr ⟨e, Finset.mem_insert_self e S, rfl⟩⟩
  exact SimpleGraph.ConnectedComponent.eq.mp (inj (SimpleGraph.ConnectedComponent.sound
    adj.reachable : (endsGraph ends (insert e S)).connectedComponentMk (ends e).2 =
      (endsGraph ends (insert e S)).connectedComponentMk (ends e).1))

/-! ### The face bound -/

/-- The Euler lower bound for a chain system, with the number of connected
components of the graph of end pairs: for every finite set `S` of chains there
is a finite set `P` of points off the trace of `S`, no two of them in one
component of its complement, with `|S| + c(S) + 1 ≤ |V| + |P|`. -/
theorem IsChainSystem.exists_separated [Finite V] (h : IsChainSystem pos ends M)
    (S : Finset ι) :
    ∃ P : Finset (ℝ × ℝ),
      S.card + Nat.card (endsGraph ends S).ConnectedComponent + 1 ≤ Nat.card V + P.card ∧
      (∀ x ∈ P, x ∉ chainTrace pos M S) ∧
      ∀ x ∈ P, ∀ y ∈ P, y ∈ connectedComponentIn (chainTrace pos M S)ᶜ x → x = y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∉ range pos := (finite_range pos).infinite_compl.nonempty
    refine ⟨{x0}, ?_, ?_, ?_⟩
    · have := Nat.card_le_card_of_surjective (endsGraph ends ∅).connectedComponentMk
        fun c => Quot.exists_rep c
      rw [Finset.card_empty, Finset.card_singleton]
      omega
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simpa [chainTrace] using hx0
    · intro x hx y hy _
      rw [Finset.mem_singleton] at hx hy
      rw [hx, hy]
  | insert e S he ih =>
    obtain ⟨P, hcard, hoff, hsep⟩ := ih
    have hTc := isClosed_chainTrace pos M S
    have hsub : chainTrace pos M S ⊆ chainTrace pos M (insert e S) := by
      rw [chainTrace_insert]
      exact subset_union_left
    obtain ⟨P', hc', hoff', hsep'⟩ :=
      exists_separated_move hTc (dense_compl_chainSet (M e)) hoff hsep
    rw [← chainTrace_insert] at hoff'
    rw [Finset.card_insert_of_notMem he]
    by_cases hr : (endsGraph ends S).Reachable (ends e).2 (ends e).1
    · obtain ⟨p, q, hp, hq, hpq, hne⟩ := h.exists_sides he (h.chainConn_of_reachable hr)
      obtain ⟨P'', hc'', hoff'', hsep''⟩ :=
        exists_separated_insert hsub hoff' hsep' hp hq hpq hne
      refine ⟨P'', ?_, hoff'', hsep''⟩
      have := card_components_insert_le ends S e
      omega
    · refine ⟨P', ?_, hoff', fun x hx y hy hxy => hsep' x hx y hy
        (connectedComponentIn_mono x (compl_subset_compl.mpr hsub) hxy)⟩
      have := card_components_insert_lt ends S e hr
      omega

end FractionalPlanar.Recursion
