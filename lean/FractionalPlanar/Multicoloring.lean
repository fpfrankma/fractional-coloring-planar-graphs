import FractionalPlanar.FractionalColoring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Ordinary multicolorings and the finite independent-set LP. -/

namespace FractionalPlanar.FractionalColoring

open scoped BigOperators

variable {V : Type*} (vertices : List V) (adj : V → V → Bool)

/-- An ordinary a:b multicoloring assigns each vertex exactly b labels from a
common set of a labels. Adjacent vertices have disjoint label sets. -/
def IsMulticoloring (a b : ℕ) : Prop :=
  ∃ labels : {v // v ∈ vertices} → Finset (Fin a),
    (∀ v, (labels v).card = b) ∧
    ∀ u v, adj u.val v.val = true → Disjoint (labels u) (labels v)

/-- Ratios of ordinary multicolorings with positive demand. A palette of size
zero is allowed, so the empty graph has value zero. -/
def multicoloringCosts : Set ℝ :=
  {r | ∃ a b : ℕ, 0 < b ∧ IsMulticoloring vertices adj a b ∧ (a : ℝ) / b = r}

/-- The ordinary multicoloring definition of the fractional chromatic number. -/
noncomputable def multicoloringNumber : ℝ :=
  sInf (multicoloringCosts vertices adj)

private theorem discrete_to_palette :
    multicoloringCosts vertices adj ⊆ costs vertices adj := by
  classical
  rintro r ⟨a, b, hb, ⟨labels, hsize, hdisj⟩, rfl⟩
  let used (i : Fin a) (v : V) : Bool :=
    if h : v ∈ vertices then decide (i ∈ labels ⟨v, h⟩) else false
  let cs : List (Color V) := List.ofFn fun i : Fin a => (1 / (b : ℝ), used i)
  refine ⟨cs, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    refine ⟨by positivity, ?_⟩
    intro u v huv hu
    by_cases hu' : u ∈ vertices
    · by_cases hv' : v ∈ vertices
      · simp only [used, dite_eq_left hu', decide_eq_true_eq] at hu
        have h := Finset.disjoint_left.mp (hdisj ⟨u, hu'⟩ ⟨v, hv'⟩ huv) hu
        simpa [used, hv'] using h
      · simp [used, hv']
    · simp [used, hu'] at hu
  · intro v hv
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hcount : (∑ i : Fin a, if i ∈ labels ⟨v, hv⟩ then (1 : ℝ) else 0) = b := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hsize]
    simp only [vertexCover, cs, List.map_ofFn, List.sum_ofFn, Function.comp_apply, used,
      dite_eq_left hv,
      decide_eq_true_eq]
    simp_rw [show ∀ i : Fin a, (if i ∈ labels ⟨v, hv⟩ then 1 / (b : ℝ) else 0) =
      (if i ∈ labels ⟨v, hv⟩ then 1 else 0) / b from fun i => by split <;> simp]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hcount, ← div_eq_mul_inv, div_self hb']
  · simp [paletteCost, cs, List.map_ofFn, List.sum_ofFn, Function.comp_def, div_eq_mul_inv]

private theorem discrete_nonempty (loopless : ∀ v ∈ vertices, adj v v = false) :
    (multicoloringCosts vertices adj).Nonempty := by
  classical
  let : Fintype {v // v ∈ vertices} :=
    Fintype.ofFinset (p := {v | v ∈ vertices}) vertices.toFinset (by simp)
  let a := Fintype.card {v // v ∈ vertices}
  let e := Fintype.equivFin {v // v ∈ vertices}
  refine ⟨(a : ℝ) / 1, a, 1, Nat.one_pos, ⟨fun v => {e v}, by simp, ?_⟩, rfl⟩
  intro u v huv
  have hne : u ≠ v := by
    rintro rfl
    simp [loopless u.val u.property] at huv
  simpa using hne

private theorem palette_approximation {r : ℝ} (hr : r ∈ costs vertices adj)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ multicoloringCosts vertices adj, s < r + ε := by
  classical
  obtain ⟨cs, hvalid, hcover, rfl⟩ := hr
  obtain ⟨n, hn⟩ := exists_nat_gt ((cs.length : ℝ) / ε)
  let b := n + 1
  have hb : 0 < b := Nat.succ_pos _
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hsmall : (cs.length : ℝ) < ε * b := by
    have hn' := (div_lt_iff₀ hε).mp hn
    push_cast [b]
    nlinarith
  let copies (i : Fin cs.length) := ⌈(b : ℝ) * cs[i.val].1⌉₊
  have hw (i : Fin cs.length) : 0 ≤ (b : ℝ) * cs[i.val].1 :=
    mul_nonneg hb'.le (hvalid _ (List.getElem_mem i.isLt)).1
  have hlo (i : Fin cs.length) : (b : ℝ) * cs[i.val].1 ≤ copies i := Nat.le_ceil _
  have hhi (i : Fin cs.length) : (copies i : ℝ) ≤ (b : ℝ) * cs[i.val].1 + 1 :=
    (Nat.ceil_lt_add_one (hw i)).le
  let a := ∑ i, copies i
  let e : (Σ i, Fin (copies i)) ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simp [a])
  let pool (v : V) : Finset (Σ i, Fin (copies i)) :=
    Finset.univ.sigma fun i => if cs[i.val].2 v then Finset.univ else ∅
  have hpool (v : V) (hv : v ∈ vertices) : b ≤ (pool v).card := by
    have hc : (∑ i : Fin cs.length, if cs[i.val].2 v then cs[i.val].1 else 0) =
        vertexCover cs v := by
      simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, vertexCover] using
        congrArg (fun l : List (Color V) => vertexCover l v) (List.ofFn_getElem (xs := cs))
    have hle : (b : ℝ) * vertexCover cs v ≤ (pool v).card := by
      rw [← hc, Finset.mul_sum]
      dsimp only [pool]
      rw [Finset.card_sigma, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro i _
      cases hi : cs[i.val].2 v
      · simp [hi]
      · simpa [hi] using hlo i
    have hbcover : (b : ℝ) ≤ (b : ℝ) * vertexCover cs v := by
      simpa using mul_le_mul_of_nonneg_left (hcover v hv) hb'.le
    exact_mod_cast hbcover.trans hle
  have htrim (v : {v // v ∈ vertices}) : ∃ t ⊆ pool v.val, t.card = b :=
    Finset.exists_subset_card_eq (hpool v.val v.property)
  choose t hsub hcard using htrim
  refine ⟨(a : ℝ) / b, ⟨a, b, hb, ⟨fun v => (t v).map e.toEmbedding, by simp [hcard], ?_⟩,
    rfl⟩, ?_⟩
  · intro u v huv
    apply Finset.disjoint_left.mpr
    intro k hku hkv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hku
    have hy : x ∈ t v := by simpa using hkv
    have in_class (w : {v // v ∈ vertices}) (h : x ∈ t w) : cs[x.1.val].2 w.val = true := by
      have hp := (Finset.mem_sigma.mp (hsub w h)).2
      cases hi : cs[x.1.val].2 w.val <;> simp_all
    have hf := (hvalid _ (List.getElem_mem x.1.isLt)).2 u.val v.val huv (in_class u hx)
    exact Bool.noConfusion ((in_class v hy).symm.trans hf)
  · have hcost : (∑ i : Fin cs.length, cs[i.val].1) = paletteCost cs := by
      simpa only [paletteCost, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using
        congrArg (paletteCost (V := V)) (List.ofFn_getElem (xs := cs))
    have htotal : (a : ℝ) ≤ (b : ℝ) * paletteCost cs + cs.length := by
      unfold a
      rw [Nat.cast_sum, ← hcost, Finset.mul_sum]
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] using
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hhi i)
    apply (div_lt_iff₀ hb').2
    nlinarith

-- The ordinary a:b multicoloring infimum equals the real independent-set LP.
theorem multicoloringNumber_eq (loopless : ∀ v ∈ vertices, adj v v = false) :
    multicoloringNumber vertices adj = number vertices adj := by
  have hd := discrete_nonempty vertices adj loopless
  have hp := hd.mono (discrete_to_palette vertices adj)
  have hbp : BddBelow (costs vertices adj) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨cs, hcs, _, rfl⟩
    exact List.sum_nonneg (by
      intro w hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      exact (hcs c hc).1)
  have hbd := hbp.mono (discrete_to_palette vertices adj)
  apply le_antisymm
  · apply le_csInf hp
    intro r hr
    by_contra! h
    obtain ⟨s, hs, hlt⟩ :=
      palette_approximation vertices adj hr (half_pos (sub_pos.mpr h))
    have hs' : multicoloringNumber vertices adj ≤ s := csInf_le hbd hs
    linarith
  · exact le_csInf hd fun _ hr => csInf_le hbp (discrete_to_palette vertices adj hr)

end FractionalPlanar.FractionalColoring
