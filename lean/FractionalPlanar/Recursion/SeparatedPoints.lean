import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Basic
import FractionalPlanar.Recursion.SimpleChain

/-! # Points in pairwise distinct complementary components

Bookkeeping for counting faces by representatives: a finite set `P` of points
off a closed set `T`, no two of them in one component of `Tᶜ`.

* `dense_compl_chainSet`: the complement of a polygonal chain is dense.
* `exists_separated_move`: when a nowhere dense set `N` is added to `T`, the
  representatives can be moved off `N` inside their components of `Tᶜ`.
* `exists_separated_insert`: if two points off the larger set `T'` lie in one
  component of `Tᶜ` but in different components of `T'ᶜ`, one more
  representative can be added for `T'`. -/

namespace FractionalPlanar.Recursion
open Set Filter Topology

theorem mem_connectedComponentIn_symm {α : Type*} [TopologicalSpace α] {F : Set α} {x y : α}
    (h : y ∈ connectedComponentIn F x) : x ∈ connectedComponentIn F y := by
  have hx : x ∈ F := connectedComponentIn_nonempty_iff.mp ⟨y, h⟩
  rw [← connectedComponentIn_eq h]
  exact mem_connectedComponentIn hx

/-- The complement of a segment of the plane is dense. -/
theorem dense_compl_segment (x y : ℝ × ℝ) : Dense (segment ℝ x y)ᶜ := by
  wlog hxy : x ≠ y generalizing y
  · push Not at hxy
    subst hxy
    have hne : x ≠ x + (1, 0) := by
      intro h
      have := congrArg Prod.fst h
      simp at this
    refine (this (x + (1, 0)) hne).mono (compl_subset_compl.mpr ?_)
    rw [segment_same]
    exact singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
  have hc : 0 < (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 := by
    by_contra hneg
    push Not at hneg
    have h1 : (y.1 - x.1) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (y.2 - x.2)]) (sq_nonneg _)
    have h2 : (y.2 - x.2) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (y.1 - x.1)]) (sq_nonneg _)
    have h1' := pow_eq_zero_iff (two_ne_zero) |>.mp h1
    have h2' := pow_eq_zero_iff (two_ne_zero) |>.mp h2
    exact hxy (Prod.ext (by linarith) (by linarith))
  have line : ∀ q ∈ segment ℝ x y,
      (y.1 - x.1) * (q.2 - x.2) - (y.2 - x.2) * (q.1 - x.1) = 0 := by
    rintro q ⟨a, b, -, -, hab, rfl⟩
    have ha : a = 1 - b := by linarith
    subst ha
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  intro p
  by_cases hp : p ∈ segment ℝ x y
  · have cont : Continuous fun t : ℝ => p + t • ((-(y.2 - x.2), y.1 - x.1) : ℝ × ℝ) := by
      fun_prop
    have tend : Tendsto (fun t : ℝ => p + t • ((-(y.2 - x.2), y.1 - x.1) : ℝ × ℝ))
        (𝓝[≠] 0) (𝓝 p) :=
      (cont.tendsto' 0 p (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto tend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht hq
    have h0 := line p hp
    have h1 := line _ hq
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1
    have : t * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) = 0 := by linear_combination h1 - h0
    rcases mul_eq_zero.mp this with h | h
    · exact ht h
    · exact hc.ne' h
  · exact subset_closure hp

/-- The complement of a polygonal chain is dense. -/
theorem dense_compl_chainSet : ∀ L : List (ℝ × ℝ), Dense (chainSet L)ᶜ
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
    rw [chainSet_cons_cons, compl_union]
    exact (dense_compl_segment x y).inter_of_isOpen_left (dense_compl_chainSet (y :: rest))
      (isCompact_segment' x y).isClosed.isOpen_compl

/-- Representatives of distinct components of `Tᶜ` can be moved off a set `N`
with dense complement, each inside its component. -/
theorem exists_separated_move {α : Type*} [TopologicalSpace α] [LocallyConnectedSpace α]
    {T N : Set α} (hT : IsClosed T) (hN : Dense Nᶜ) {P : Finset α}
    (hoff : ∀ x ∈ P, x ∉ T)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, y ∈ connectedComponentIn Tᶜ x → x = y) :
    ∃ P' : Finset α, P'.card = P.card ∧ (∀ x ∈ P', x ∉ T ∪ N) ∧
      ∀ x ∈ P', ∀ y ∈ P', y ∈ connectedComponentIn Tᶜ x → x = y := by
  classical
  have key : ∀ x : α, ∃ x', x ∈ P → x' ∈ connectedComponentIn Tᶜ x ∧ x' ∉ N := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨x', h1, h2⟩ := hN.inter_open_nonempty _
        (hT.isOpen_compl.connectedComponentIn (x := x))
        ⟨x, mem_connectedComponentIn (hoff x hx)⟩
      exact ⟨x', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose g hg using key
  have same : ∀ x ∈ P, connectedComponentIn Tᶜ (g x) = connectedComponentIn Tᶜ x :=
    fun x hx => (connectedComponentIn_eq (hg x hx).1).symm
  have inj : Set.InjOn g (P : Set α) := by
    intro x hx y hy e
    apply hsep x hx y hy
    rw [← same x hx, e, same y hy]
    exact mem_connectedComponentIn (hoff y hy)
  refine ⟨P.image g, Finset.card_image_of_injOn inj, ?_, ?_⟩
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    rintro (h | h)
    · exact connectedComponentIn_subset _ _ (hg x hx).1 h
    · exact (hg x hx).2 h
  · intro x' hx' y' hy' h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    rw [same x hx] at h
    have hyx : y ∈ connectedComponentIn Tᶜ x := by
      rw [connectedComponentIn_eq h, same y hy]
      exact mem_connectedComponentIn (hoff y hy)
    rw [hsep x hx y hy hyx]

/-- If `p` and `q` lie off `T' ⊇ T`, in one component of `Tᶜ` but in different
components of `T'ᶜ`, then representatives of distinct components of `Tᶜ` that
lie off `T'` extend to one more representative for `T'`. -/
theorem exists_separated_insert {α : Type*} [TopologicalSpace α] {T T' : Set α} (hTT : T ⊆ T')
    {P : Finset α} (hoff : ∀ x ∈ P, x ∉ T')
    (hsep : ∀ x ∈ P, ∀ y ∈ P, y ∈ connectedComponentIn Tᶜ x → x = y)
    {p q : α} (hp : p ∉ T') (hq : q ∉ T') (hpq : q ∈ connectedComponentIn Tᶜ p)
    (hne : q ∉ connectedComponentIn T'ᶜ p) :
    ∃ P' : Finset α, P'.card = P.card + 1 ∧ (∀ x ∈ P', x ∉ T') ∧
      ∀ x ∈ P', ∀ y ∈ P', y ∈ connectedComponentIn T'ᶜ x → x = y := by
  classical
  have mono : ∀ x, connectedComponentIn T'ᶜ x ⊆ connectedComponentIn Tᶜ x := fun x =>
    connectedComponentIn_mono x (compl_subset_compl.mpr hTT)
  have old : ∀ x ∈ P, ∀ y ∈ P, y ∈ connectedComponentIn T'ᶜ x → x = y :=
    fun x hx y hy h => hsep x hx y hy (mono x h)
  have ins : ∀ z, z ∉ T' → (∀ x ∈ P, x ∉ connectedComponentIn T'ᶜ z) →
      ∃ P' : Finset α, P'.card = P.card + 1 ∧ (∀ x ∈ P', x ∉ T') ∧
        ∀ x ∈ P', ∀ y ∈ P', y ∈ connectedComponentIn T'ᶜ x → x = y := by
    intro z hz hnone
    have hzP : z ∉ P := fun h => hnone z h (mem_connectedComponentIn hz)
    refine ⟨insert z P, Finset.card_insert_of_notMem hzP, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact hx ▸ hz
      · exact hoff x hx
    · intro x hx y hy h
      rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
      · rw [hx, hy]
      · rw [hx] at h
        exact (hnone y hy h).elim
      · rw [hy] at h
        exact (hnone x hx (mem_connectedComponentIn_symm h)).elim
      · exact old x hx y hy h
  by_cases hex : ∃ x ∈ P, x ∈ connectedComponentIn T'ᶜ p
  · obtain ⟨x0, hx0, hx0p⟩ := hex
    apply ins q hq
    intro y hy hyq
    have h1 : y ∈ connectedComponentIn Tᶜ p := by
      rw [connectedComponentIn_eq hpq]
      exact mono q hyq
    have h2 : x0 ∈ connectedComponentIn Tᶜ p := mono p hx0p
    have e : x0 = y := hsep x0 hx0 y hy (by rw [← connectedComponentIn_eq h2]; exact h1)
    subst e
    apply hne
    rw [connectedComponentIn_eq hx0p]
    exact mem_connectedComponentIn_symm hyq
  · push Not at hex
    exact ins p hp hex

end FractionalPlanar.Recursion
