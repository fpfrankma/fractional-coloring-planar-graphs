import FractionalPlanar.Recursion.IndexedChain
import FractionalPlanar.Recursion.SectorApproach
import FractionalPlanar.Recursion.SideUnion

/-! # The two sides of a polygonal edge

Blueprint C3–C4 for an abstract simple indexed chain `Q` with `m ≥ 3` segments:
segments `1, …, m - 2` form the polygonal chain and segments `0` and `m - 1` are
the two radial arms. With sector radius, strip window and strip width chosen
small enough, the right side (sectors at the bends `1, …, m - 1` and right
strips along the chain segments) and the left side are preconnected, lie in
the given complement `F`, contain the sectors at the two ports, accumulate at
every chain point, and together cover a neighbourhood of every chain point
inside `F`. -/

namespace FractionalPlanar.Recursion
open Set Metric

/-- A point whose small displacements in direction `v` lie in `S` is in the closure
of `S`. -/
theorem mem_closure_of_small_offsets (y v : ℝ × ℝ) {S : Set (ℝ × ℝ)} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (h : ∀ s, 0 < s → s < s₀ → y + s • v ∈ S) : y ∈ closure S := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  set c := min s₀ (δ / (‖v‖ + 1)) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcs : c < s₀ := by
    have := min_le_left s₀ (δ / (‖v‖ + 1))
    rw [hc]; linarith
  refine ⟨y + c • v, h c hc0 hcs, ?_⟩
  rw [dist_eq_norm, show y - (y + c • v) = -(c • v) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc0]
  have hmin : c ≤ δ / (‖v‖ + 1) / 2 := by
    rw [hc]
    have := min_le_right s₀ (δ / (‖v‖ + 1))
    linarith
  have hv := norm_nonneg v
  calc c * ‖v‖ ≤ δ / (‖v‖ + 1) / 2 * ‖v‖ := by gcongr
    _ < δ := by
        rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- Blueprint C3–C4: the two sides of a polygonal edge. For a simple indexed chain
with `m ≥ 3` segments (arms `0` and `m - 1`, chain segments `1, …, m - 2`) and a set
`F` disjoint from all segments and containing every point near the chain that is
off all segments, there are a sector radius `ε > 0` and two preconnected subsets
`R`, `Lf` of `F` containing the right, respectively left, sectors at both ports,
such that every chain point lies in both closures and has a neighbourhood whose
part in `F` is covered by `R ∪ Lf`. -/
theorem IsSimpleIndexed.exists_sides {Q : ℕ → ℝ × ℝ} {m : ℕ} (h : IsSimpleIndexed Q m)
    (hm : 3 ≤ m) {F : Set (ℝ × ℝ)} (hFT : ∀ i, i < m → Disjoint F (chainSeg Q i))
    {δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ z, (∃ i, 1 ≤ i ∧ i ≤ m - 2 ∧ ∃ y ∈ chainSeg Q i, dist z y ≤ δ) →
      (∀ i, i < m → z ∉ chainSeg Q i) → z ∈ F) :
    ∃ ε > 0, ∃ R Lf : Set (ℝ × ℝ),
      IsPreconnected R ∧ IsPreconnected Lf ∧ R ⊆ F ∧ Lf ⊆ F ∧
      rightSector (Q 0) (Q 1) (Q 2) ε ⊆ R ∧
      rightSector (Q (m - 2)) (Q (m - 1)) (Q m) ε ⊆ R ∧
      leftSector (Q 0) (Q 1) (Q 2) ε ⊆ Lf ∧
      leftSector (Q (m - 2)) (Q (m - 1)) (Q m) ε ⊆ Lf ∧
      ∀ i, 1 ≤ i → i ≤ m - 2 → ∀ y ∈ chainSeg Q i,
        y ∈ closure R ∧ y ∈ closure Lf ∧ ∃ N, IsOpen N ∧ y ∈ N ∧ N ∩ F ⊆ R ∪ Lf := by
  classical
  have wpos : ∀ i, i < m → 0 < ‖Q (i + 1) - Q i‖ := fun i hi =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (h.ne i hi).symm)
  have bend_ne_left : ∀ j, 1 ≤ j → j ≤ m → Q (j - 1) ≠ Q j := by
    intro j hj1 hjm
    have := h.ne (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  have nofold : ∀ j, 1 ≤ j → j < m →
      cross (Q j - Q (j - 1)) (Q (j + 1) - Q j) ≠ 0 ∨
        0 < dot (Q j - Q (j - 1)) (Q (j + 1) - Q j) :=
    fun j hj1 hj => h.nofold hj1 hj
  -- Step 1: the sector radius
  obtain ⟨ε₁, hε₁, hlen⟩ := exists_pos_forall_lt_of_antitone
    (P := fun i d => d ≤ ‖Q (i + 1) - Q i‖) (fun i d d' _ hdd' hP => hdd'.trans hP) m
    (fun i hi => ⟨_, wpos i hi, le_rfl⟩)
  have avoid : ∀ j, j ≤ m → ∃ d > 0, ∀ i, i < m → i + 1 ≠ j → i ≠ j →
      Disjoint (ball (Q j) d) (chainSeg Q i) := by
    intro j hj
    refine exists_pos_forall_lt_of_antitone
      (P := fun i d => i + 1 ≠ j → i ≠ j → Disjoint (ball (Q j) d) (chainSeg Q i))
      (fun i d d' _ hdd' hP h1 h2 => (hP h1 h2).mono_left (ball_subset_ball hdd')) m
      (fun i hi => ?_)
    by_cases h1 : i + 1 ≠ j
    · by_cases h2 : i ≠ j
      · have hnot := h.vertex_notMem_seg hi hj h1 h2
        obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp
          (isCompact_segment' (Q i) (Q (i + 1))).isClosed.isOpen_compl (Q j) hnot
        exact ⟨d, hd, fun _ _ => disjoint_left.mpr fun z hz hz' => hball hz hz'⟩
      · exact ⟨1, one_pos, fun _ h2' => absurd h2' h2⟩
    · exact ⟨1, one_pos, fun h1' => absurd h1' h1⟩
  obtain ⟨ε₂, hε₂, hav⟩ := exists_pos_forall_lt_of_antitone
    (P := fun j d => j ≤ m → ∀ i, i < m → i + 1 ≠ j → i ≠ j →
      Disjoint (ball (Q j) d) (chainSeg Q i))
    (fun j d d' _ hdd' hP hj i hi h1 h2 => (hP hj i hi h1 h2).mono_left (ball_subset_ball hdd'))
    (m + 1) (fun j hj => by
      obtain ⟨d, hd, hd'⟩ := avoid j (by omega)
      exact ⟨d, hd, fun _ => hd'⟩)
  set ε := min (min ε₁ ε₂) δ with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hδ
  have εle₁ : ∀ i, i < m → ε ≤ ‖Q (i + 1) - Q i‖ := fun i hi =>
    ((min_le_left _ _).trans (min_le_left _ _)).trans (hlen i hi)
  have εle₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have εleδ : ε ≤ δ := min_le_right _ _
  have ball_avoid : ∀ j, j ≤ m → ∀ i, i < m → i + 1 ≠ j → i ≠ j →
      Disjoint (ball (Q j) ε) (chainSeg Q i) := fun j hj i hi h1 h2 =>
    (hav j (by omega) hj i hi h1 h2).mono_left (ball_subset_ball εle₂)
  -- Step 2: the strip window
  obtain ⟨μ₀, hμ₀, hμsmall⟩ := exists_pos_forall_lt_of_antitone
    (P := fun i d => 2 * d * ‖Q (i + 1) - Q i‖ < ε)
    (fun i d d' hd hdd' hP => by
      have hL := norm_nonneg (Q (i + 1) - Q i)
      nlinarith) m
    (fun i hi => ⟨ε / (4 * (‖Q (i + 1) - Q i‖ + 1)), by positivity, by
      have hL := norm_nonneg (Q (i + 1) - Q i)
      have h1 : 2 * (ε / (4 * (‖Q (i + 1) - Q i‖ + 1))) * ‖Q (i + 1) - Q i‖ =
          ε * ‖Q (i + 1) - Q i‖ / (2 * (‖Q (i + 1) - Q i‖ + 1)) := by
        field_simp
        ring
      rw [h1, div_lt_iff₀ (by positivity)]
      nlinarith⟩)
  set μ := min (1 / 4 : ℝ) μ₀ with hμdef
  have hμ : 0 < μ := lt_min (by norm_num) hμ₀
  have μle : μ ≤ 1 / 4 := min_le_left _ _
  have μsmall : ∀ i, i < m → 2 * μ * ‖Q (i + 1) - Q i‖ < ε := fun i hi => by
    have := hμsmall i hi
    have hL := norm_nonneg (Q (i + 1) - Q i)
    have hle : μ ≤ μ₀ := min_le_right _ _
    nlinarith
  have hμ3 : 2 * μ ∈ Ioo μ (1 - μ) := ⟨by linarith, by linarith⟩
  have hμ3' : 1 - 2 * μ ∈ Ioo μ (1 - μ) := ⟨by linarith, by linarith⟩
  -- Step 3: the strip width
  set W : ℕ → Set (ℝ × ℝ) := fun i =>
    (fun t : ℝ => Q i + t • (Q (i + 1) - Q i)) '' Icc μ (1 - μ) with hW
  set U : ℕ → Set (ℝ × ℝ) := fun i => (⋃ j, ⋃ (_ : j < m ∧ j ≠ i), chainSeg Q j)ᶜ with hU
  have Wcompact : ∀ i, IsCompact (W i) := fun i => isCompact_Icc.image (by fun_prop)
  have Uopen : ∀ i, IsOpen (U i) := by
    intro i
    apply isOpen_compl_iff.mpr
    exact Set.Finite.isClosed_biUnion (s := {j | j < m ∧ j ≠ i})
      ((Set.finite_lt_nat m).subset fun j hj => hj.1)
      (fun j _ => (isCompact_segment' _ _).isClosed)
  have WsubU : ∀ i, 1 ≤ i → i ≤ m - 2 → W i ⊆ U i := by
    rintro i hi1 hi2 _ ⟨t, ht, rfl⟩ hmem
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨j, ⟨hj, hji⟩, hz⟩ := hmem
    have hopen : Q i + t • (Q (i + 1) - Q i) ∈ openSegment ℝ (Q i) (Q (i + 1)) := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module', add_comm]
    exact h.interior_notMem_seg (by omega) hj hji hopen hz
  have thick : ∀ i, ∃ ρ > 0, 1 ≤ i → i ≤ m - 2 → thickening ρ (W i) ⊆ U i := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ m - 2
    · obtain ⟨ρ, hρ, hsub⟩ :=
        (Wcompact i).exists_thickening_subset_open (Uopen i) (WsubU i hi.1 hi.2)
      exact ⟨ρ, hρ, fun _ _ => hsub⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose ρ hρ hthick using thick
  obtain ⟨ε', hε', hε'small⟩ := exists_pos_forall_lt_of_antitone
    (P := fun i d => d * ‖Q (i + 1) - Q i‖ ≤ ρ i ∧ d * ‖Q (i + 1) - Q i‖ ≤ δ)
    (fun i d d' hd hdd' hP => by
      have hL := norm_nonneg (Q (i + 1) - Q i)
      have : d * ‖Q (i + 1) - Q i‖ ≤ d' * ‖Q (i + 1) - Q i‖ := by gcongr
      exact ⟨this.trans hP.1, this.trans hP.2⟩) m
    (fun i hi => ⟨min (ρ i) δ / (‖Q (i + 1) - Q i‖ + 1),
      div_pos (lt_min (hρ i) hδ) (by positivity), by
      have hL := norm_nonneg (Q (i + 1) - Q i)
      have hmin : 0 < min (ρ i) δ := lt_min (hρ i) hδ
      have key : min (ρ i) δ / (‖Q (i + 1) - Q i‖ + 1) * ‖Q (i + 1) - Q i‖ ≤ min (ρ i) δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact ⟨key.trans (min_le_left _ _), key.trans (min_le_right _ _)⟩⟩)
  -- the pieces
  set secR : ℕ → Set (ℝ × ℝ) := fun j => rightSector (Q (j - 1)) (Q j) (Q (j + 1)) ε with hsecR
  set secL : ℕ → Set (ℝ × ℝ) := fun j => leftSector (Q (j - 1)) (Q j) (Q (j + 1)) ε with hsecL
  set strR : ℕ → Set (ℝ × ℝ) := fun i => rightStrip (Q i) (Q (i + 1)) μ ε' with hstrR
  set strL : ℕ → Set (ℝ × ℝ) := fun i => leftStrip (Q i) (Q (i + 1)) μ ε' with hstrL
  have spec : ∀ j, 1 ≤ j → j ≤ m - 1 →
      IsPreconnected (secL j) ∧ IsPreconnected (secR j) ∧
      Disjoint (secL j) (segment ℝ (Q (j - 1)) (Q j) ∪ segment ℝ (Q j) (Q (j + 1))) ∧
      Disjoint (secR j) (segment ℝ (Q (j - 1)) (Q j) ∪ segment ℝ (Q j) (Q (j + 1))) ∧
      Q j ∈ closure (secL j) ∧ Q j ∈ closure (secR j) ∧
      ball (Q j) ε \ (segment ℝ (Q (j - 1)) (Q j) ∪ segment ℝ (Q j) (Q (j + 1))) ⊆
        secL j ∪ secR j := by
    intro j hj1 hj2
    have e1 : ε ≤ ‖Q j - Q (j - 1)‖ := by
      have := εle₁ (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
    exact bendSector_spec (Q (j - 1)) (Q j) (Q (j + 1)) (bend_ne_left j hj1 (by omega))
      (h.ne j (by omega)) (nofold j hj1 (by omega)) hε e1 (εle₁ j (by omega))
  -- sectors lie in `F`
  have secF : ∀ j, 1 ≤ j → j ≤ m - 1 → secR j ⊆ F ∧ secL j ⊆ F := by
    intro j hj1 hj2
    obtain ⟨-, -, dL, dR, -, -, -⟩ := spec j hj1 hj2
    have QjK : ∃ i, 1 ≤ i ∧ i ≤ m - 2 ∧ Q j ∈ chainSeg Q i := by
      rcases Nat.lt_or_ge j (m - 1) with hlt | hge
      · exact ⟨j, hj1, by omega, left_mem_segment ℝ _ _⟩
      · refine ⟨m - 2, by omega, le_rfl, ?_⟩
        have e : m - 2 + 1 = j := by omega
        unfold chainSeg
        rw [e]
        exact right_mem_segment ℝ _ _
    have gen : ∀ S, S ⊆ ball (Q j) ε →
        Disjoint S (segment ℝ (Q (j - 1)) (Q j) ∪ segment ℝ (Q j) (Q (j + 1))) → S ⊆ F := by
      intro S hSball hSdisj z hz
      apply hF z
      · obtain ⟨i, hi1, hi2, hQ⟩ := QjK
        exact ⟨i, hi1, hi2, Q j, hQ, (mem_ball.mp (hSball hz)).le.trans εleδ⟩
      · intro i hi hzi
        by_cases hadj : i + 1 = j ∨ i = j
        · rcases hadj with hadj | hadj
          · subst hadj
            refine disjoint_left.mp hSdisj hz (Or.inl ?_)
            simpa [chainSeg] using hzi
          · subst hadj
            exact disjoint_left.mp hSdisj hz (Or.inr hzi)
        · push_neg at hadj
          exact disjoint_left.mp (ball_avoid j (by omega) i hi hadj.1 hadj.2) (hSball hz) hzi
    exact ⟨gen _ (fun z hz => hz.1) dR, gen _ (fun z hz => hz.1) dL⟩
  -- strips lie in `F`
  have strF : ∀ i, 1 ≤ i → i ≤ m - 2 → strR i ⊆ F ∧ strL i ⊆ F := by
    intro i hi1 hi2
    have hne : Q i ≠ Q (i + 1) := h.ne i (by omega)
    have core : ∀ z, (∃ t ∈ Ioo μ (1 - μ),
        dist z (Q i + t • (Q (i + 1) - Q i)) < ε' * ‖Q (i + 1) - Q i‖) →
        z ∉ chainSeg Q i → z ∈ F := by
      rintro z ⟨t, ht, hdist⟩ hzi
      obtain ⟨hρi, hδi⟩ := hε'small i (by omega)
      have hyK : Q i + t • (Q (i + 1) - Q i) ∈ chainSeg Q i :=
        (mem_segment_right_iff _ _ _).2 ⟨t, by linarith [ht.1], by linarith [ht.2], rfl⟩
      apply hF z ⟨i, hi1, hi2, _, hyK, hdist.le.trans hδi⟩
      intro j hj hzj
      by_cases hji : j = i
      · subst hji; exact hzi hzj
      · have hzW : z ∈ thickening (ρ i) (W i) :=
          mem_thickening_iff.mpr ⟨_, ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, hdist.trans_le hρi⟩
        exact hthick i hi1 hi2 hzW (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨hj, hji⟩, hzj⟩⟩)
    exact ⟨fun z hz => core z (rightStrip_near_segment hne hz)
        (disjoint_left.mp (rightStrip_disjoint_segment _ _ _ _) hz),
      fun z hz => core z (leftStrip_near_segment hne hz)
        (disjoint_left.mp (leftStrip_disjoint_segment _ _ _ _) hz)⟩
  -- overlaps
  have o₁ : ∀ i, 1 ≤ i → i ≤ m - 2 → (secR i ∩ strR i).Nonempty ∧ (secL i ∩ strL i).Nonempty := by
    intro i hi1 hi2
    have hne : Q i ≠ Q (i + 1) := h.ne i (by omega)
    have hin : dist (Q i + (2 * μ) • (Q (i + 1) - Q i)) (Q i) < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact μsmall i (by omega)
    set a := approachRadius (Q i - Q (i - 1)) (Q (i + 1) - Q i) (2 * μ)
      (ε - dist (Q i + (2 * μ) • (Q (i + 1) - Q i)) (Q i)) with ha
    have hr : 0 < a := approachRadius_pos (by positivity) (by linarith)
    set s := min ε' a / 2 with hs
    have hs0 : 0 < s := by positivity
    have hsε' : s < ε' := by have := min_le_left ε' a; rw [hs]; linarith
    have hsr : s < a := by have := min_le_right ε' a; rw [hs]; linarith
    exact ⟨⟨_, outgoing_offset_mem_rightSector hne (nofold i hi1 (by omega)) hs0 hsr,
        offset_mem_rightStrip hne hμ3 hs0 hsε'⟩,
      ⟨_, outgoing_offset_mem_leftSector hne (nofold i hi1 (by omega)) hs0 hsr,
        offset_mem_leftStrip hne hμ3 hs0 hsε'⟩⟩
  have o₂ : ∀ i, 1 ≤ i → i ≤ m - 2 →
      (strR i ∩ secR (i + 1)).Nonempty ∧ (strL i ∩ secL (i + 1)).Nonempty := by
    intro i hi1 hi2
    have hne : Q i ≠ Q (i + 1) := h.ne i (by omega)
    have hin : dist (Q (i + 1) - (2 * μ) • (Q (i + 1) - Q i)) (Q (i + 1)) < ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact μsmall i (by omega)
    set a := approachRadius (Q (i + 1) - Q i) (Q (i + 1 + 1) - Q (i + 1)) (2 * μ)
      (ε - dist (Q (i + 1) - (2 * μ) • (Q (i + 1) - Q i)) (Q (i + 1))) with ha
    have hr : 0 < a := approachRadius_pos (by positivity) (by linarith)
    set s := min ε' a / 2 with hs
    have hs0 : 0 < s := by positivity
    have hsε' : s < ε' := by have := min_le_left ε' a; rw [hs]; linarith
    have hsr : s < a := by have := min_le_right ε' a; rw [hs]; linarith
    have eR : Q (i + 1) - (2 * μ) • (Q (i + 1) - Q i) - s • normal (Q (i + 1) - Q i) =
        Q i + (1 - 2 * μ) • (Q (i + 1) - Q i) - s • normal (Q (i + 1) - Q i) := by
      rw [sub_smul, one_smul]; abel
    have eL : Q (i + 1) - (2 * μ) • (Q (i + 1) - Q i) + s • normal (Q (i + 1) - Q i) =
        Q i + (1 - 2 * μ) • (Q (i + 1) - Q i) + s • normal (Q (i + 1) - Q i) := by
      rw [sub_smul, one_smul]; abel
    have secR_eq : secR (i + 1) = rightSector (Q i) (Q (i + 1)) (Q (i + 1 + 1)) ε := by
      simp only [hsecR, Nat.add_sub_cancel]
    have secL_eq : secL (i + 1) = leftSector (Q i) (Q (i + 1)) (Q (i + 1 + 1)) ε := by
      simp only [hsecL, Nat.add_sub_cancel]
    refine ⟨⟨Q (i + 1) - (2 * μ) • (Q (i + 1) - Q i) - s • normal (Q (i + 1) - Q i), ?_, ?_⟩,
      ⟨Q (i + 1) - (2 * μ) • (Q (i + 1) - Q i) + s • normal (Q (i + 1) - Q i), ?_, ?_⟩⟩
    · rw [eR]; exact offset_mem_rightStrip hne hμ3' hs0 hsε'
    · rw [secR_eq]; exact incoming_offset_mem_rightSector hne hs0 hsr
    · rw [eL]; exact offset_mem_leftStrip hne hμ3' hs0 hsε'
    · rw [secL_eq]; exact incoming_offset_mem_leftSector hne hs0 hsr
  -- the sides
  have Rpre : IsPreconnected (sideUpTo secR strR (m - 2)) :=
    sideUpTo_isPreconnected (fun j hj1 hj2 => (spec j hj1 (by omega)).2.1)
      (fun i _ _ => (convex_rightStrip _ _ _ _).isPreconnected)
      (fun i hi1 hi2 => (o₁ i hi1 (by omega)).1) (fun i hi1 hi2 => (o₂ i hi1 (by omega)).1)
  have Lpre : IsPreconnected (sideUpTo secL strL (m - 2)) :=
    sideUpTo_isPreconnected (fun j hj1 hj2 => (spec j hj1 (by omega)).1)
      (fun i _ _ => (convex_leftStrip _ _ _ _).isPreconnected)
      (fun i hi1 hi2 => (o₁ i hi1 (by omega)).2) (fun i hi1 hi2 => (o₂ i hi1 (by omega)).2)
  have RF : sideUpTo secR strR (m - 2) ⊆ F :=
    sideUpTo_subset (fun j hj1 hj2 => (secF j hj1 (by omega)).1)
      (fun i hi1 hi2 => (strF i hi1 (by omega)).1)
  have LF : sideUpTo secL strL (m - 2) ⊆ F :=
    sideUpTo_subset (fun j hj1 hj2 => (secF j hj1 (by omega)).2)
      (fun i hi1 hi2 => (strF i hi1 (by omega)).2)
  have secR1 : secR 1 = rightSector (Q 0) (Q 1) (Q 2) ε := rfl
  have secL1 : secL 1 = leftSector (Q 0) (Q 1) (Q 2) ε := rfl
  have secRm : secR (m - 1) = rightSector (Q (m - 2)) (Q (m - 1)) (Q m) ε := by
    simp only [hsecR]
    rw [show m - 1 - 1 = m - 2 by omega, show m - 1 + 1 = m by omega]
  have secLm : secL (m - 1) = leftSector (Q (m - 2)) (Q (m - 1)) (Q m) ε := by
    simp only [hsecL]
    rw [show m - 1 - 1 = m - 2 by omega, show m - 1 + 1 = m by omega]
  -- the cover at a bend
  have bendCover : ∀ j, 1 ≤ j → j ≤ m - 1 →
      ball (Q j) ε ∩ F ⊆ sideUpTo secR strR (m - 2) ∪ sideUpTo secL strL (m - 2) := by
    rintro j hj1 hj2 z ⟨hz, hzF⟩
    obtain ⟨-, -, -, -, -, -, cover⟩ := spec j hj1 hj2
    have hz' : z ∈ ball (Q j) ε \ (segment ℝ (Q (j - 1)) (Q j) ∪ segment ℝ (Q j) (Q (j + 1))) := by
      refine ⟨hz, ?_⟩
      rintro (hs | hs)
      · refine disjoint_left.mp (hFT (j - 1) (by omega)) hzF ?_
        unfold chainSeg
        rw [show j - 1 + 1 = j by omega]
        exact hs
      · exact disjoint_left.mp (hFT j (by omega)) hzF hs
    rcases cover hz' with hL | hR
    · exact Or.inr (sec_subset_sideUpTo hj1 (by omega) hL)
    · exact Or.inl (sec_subset_sideUpTo hj1 (by omega) hR)
  refine ⟨ε, hε, sideUpTo secR strR (m - 2), sideUpTo secL strL (m - 2), Rpre, Lpre, RF, LF,
    secR1 ▸ sec_subset_sideUpTo le_rfl (by omega), secRm ▸ sec_subset_sideUpTo (by omega) (by omega),
    secL1 ▸ sec_subset_sideUpTo le_rfl (by omega), secLm ▸ sec_subset_sideUpTo (by omega) (by omega),
    ?_⟩
  intro i hi1 hi2 y hy
  obtain ⟨t, ht0, ht1, rfl⟩ := (mem_segment_right_iff _ _ _).1 hy
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · -- the bend `Q i`
    simp only [zero_smul, add_zero]
    obtain ⟨-, -, -, -, clL, clR, -⟩ := spec i hi1 (by omega)
    exact ⟨closure_mono (sec_subset_sideUpTo hi1 (by omega)) clR,
      closure_mono (sec_subset_sideUpTo hi1 (by omega)) clL,
      ball (Q i) ε, isOpen_ball, mem_ball_self hε, bendCover i hi1 (by omega)⟩
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · -- the bend `Q (i + 1)`
    simp only [one_smul, add_sub_cancel]
    obtain ⟨-, -, -, -, clL, clR, -⟩ := spec (i + 1) (by omega) (by omega)
    exact ⟨closure_mono (sec_subset_sideUpTo (by omega) (by omega)) clR,
      closure_mono (sec_subset_sideUpTo (by omega) (by omega)) clL,
      ball (Q (i + 1)) ε, isOpen_ball, mem_ball_self hε, bendCover (i + 1) (by omega) (by omega)⟩
  by_cases hwin : μ < t ∧ t < 1 - μ
  · -- an interior window point: the strips
    obtain ⟨clL, clR, ρ', hρ', hball⟩ :=
      segment_point_strips (h.ne i (by omega)) hμ.le hε' ⟨hwin.1, hwin.2⟩
    refine ⟨closure_mono (str_subset_sideUpTo hi1 hi2) clR,
      closure_mono (str_subset_sideUpTo hi1 hi2) clL, ball _ ρ', isOpen_ball, mem_ball_self hρ', ?_⟩
    rintro z ⟨hz, hzF⟩
    rcases hball hz with (hzL | hzR) | hzS
    · exact Or.inr (str_subset_sideUpTo hi1 hi2 hzL)
    · exact Or.inl (str_subset_sideUpTo hi1 hi2 hzR)
    · exact absurd hzS (disjoint_left.mp (hFT i (by omega)) hzF)
  · rcases not_and_or.mp hwin with hle | hge
    · -- near the bend `Q i`
      push_neg at hle
      have hin : dist (Q i + t • (Q (i + 1) - Q i)) (Q i) < ε := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0']
        have := μsmall i (by omega)
        have hL := norm_nonneg (Q (i + 1) - Q i)
        nlinarith
      have hr := approachRadius_pos (u := Q i - Q (i - 1)) (w := Q (i + 1) - Q i) (t := t)
        (η := ε - dist (Q i + t • (Q (i + 1) - Q i)) (Q i)) ht0' (by linarith)
      refine ⟨?_, ?_, ball (Q i) ε, isOpen_ball, hin, bendCover i hi1 (by omega)⟩
      · apply closure_mono (sec_subset_sideUpTo hi1 (by omega))
        apply mem_closure_of_small_offsets _ (-(normal (Q (i + 1) - Q i))) hr
        intro s hs hsr
        rw [smul_neg, ← sub_eq_add_neg]
        exact outgoing_offset_mem_rightSector (h.ne i (by omega)) (nofold i hi1 (by omega)) hs hsr
      · apply closure_mono (sec_subset_sideUpTo hi1 (by omega))
        apply mem_closure_of_small_offsets _ (normal (Q (i + 1) - Q i)) hr
        intro s hs hsr
        exact outgoing_offset_mem_leftSector (h.ne i (by omega)) (nofold i hi1 (by omega)) hs hsr
    · -- near the bend `Q (i + 1)`
      push_neg at hge
      have e : Q i + t • (Q (i + 1) - Q i) = Q (i + 1) - (1 - t) • (Q (i + 1) - Q i) := by
        rw [sub_smul, one_smul]; abel
      rw [e]
      have ht' : 0 < 1 - t := by linarith
      have hin : dist (Q (i + 1) - (1 - t) • (Q (i + 1) - Q i)) (Q (i + 1)) < ε := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht']
        have := μsmall i (by omega)
        have hL := norm_nonneg (Q (i + 1) - Q i)
        nlinarith
      have hr := approachRadius_pos (u := Q (i + 1) - Q i) (w := Q (i + 1 + 1) - Q (i + 1))
        (t := 1 - t) (η := ε - dist (Q (i + 1) - (1 - t) • (Q (i + 1) - Q i)) (Q (i + 1))) ht'
        (by linarith)
      have secR_eq : secR (i + 1) = rightSector (Q i) (Q (i + 1)) (Q (i + 1 + 1)) ε := by
        simp only [hsecR, Nat.add_sub_cancel]
      have secL_eq : secL (i + 1) = leftSector (Q i) (Q (i + 1)) (Q (i + 1 + 1)) ε := by
        simp only [hsecL, Nat.add_sub_cancel]
      refine ⟨?_, ?_, ball (Q (i + 1)) ε, isOpen_ball, hin, bendCover (i + 1) (by omega) (by omega)⟩
      · apply closure_mono (sec_subset_sideUpTo (j := i + 1) (by omega) (by omega))
        rw [secR_eq]
        apply mem_closure_of_small_offsets _ (-(normal (Q (i + 1) - Q i))) hr
        intro s hs hsr
        rw [smul_neg, ← sub_eq_add_neg]
        exact incoming_offset_mem_rightSector (h.ne i (by omega)) hs hsr
      · apply closure_mono (sec_subset_sideUpTo (j := i + 1) (by omega) (by omega))
        rw [secL_eq]
        apply mem_closure_of_small_offsets _ (normal (Q (i + 1) - Q i)) hr
        intro s hs hsr
        exact incoming_offset_mem_leftSector (h.ne i (by omega)) hs hsr

end FractionalPlanar.Recursion
