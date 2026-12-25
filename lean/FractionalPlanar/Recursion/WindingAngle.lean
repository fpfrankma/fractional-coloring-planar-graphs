import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Convex.Segment
import FractionalPlanar.Recursion.SimpleChain

/-! # The angle swept by a polygonal chain around a point

The polygonal separation used for the Euler lower bound. For a point `p` and a
vertex list `L`, `windAngle p L` is the sum over consecutive vertices `x, y` of
the principal argument of `(y - p) / (x - p)` (the plane is identified with `ℂ`).

* `continuousAt_windAngle`: the sum is continuous in `p` off the chain.
* `exp_windAngle`: `exp (i * windAngle p L)` turns the direction from `p` to the
  first vertex into the direction from `p` to the last one. For a closed chain
  the sum is therefore an integer multiple of `2π`.
* `tendsto_segAngle_sidePoint_pos`, `tendsto_segAngle_sidePoint_neg`: at the
  midpoint of a nondegenerate segment the angle of that segment tends to `π`
  from one side and to `-π` from the other.

No Jordan curve theorem is stated here; these are the three facts from which
`FractionalPlanar/Recursion/PolygonalEuler` derives that the two sides of an edge on a closed
polygonal walk lie in different complementary components. -/

namespace FractionalPlanar.Recursion
open Set Filter Topology

/-- The plane `ℝ × ℝ` as `ℂ`, by `(x, y) ↦ x + y i`. -/
noncomputable def toC : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

/-- The angle at `p` of the directed segment from `x` to `y`: the principal
argument of `(y - p) / (x - p)`. -/
noncomputable def segAngle (p x y : ℝ × ℝ) : ℝ :=
  Complex.arg ((toC y - toC p) / (toC x - toC p))

/-- The sum of `segAngle p` over the consecutive vertices of a list. -/
noncomputable def windAngle (p : ℝ × ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => segAngle p x y + windAngle p (y :: rest)

@[simp] theorem windAngle_cons_cons (p x y : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    windAngle p (x :: y :: rest) = segAngle p x y + windAngle p (y :: rest) := rfl

theorem toC_sub_ne_zero {p x : ℝ × ℝ} (h : p ≠ x) : toC x - toC p ≠ 0 := fun h0 =>
  h (toC.injective (sub_eq_zero.mp h0)).symm

/-- Off the segment from `x` to `y`, the quotient `(y - p) / (x - p)` is not a
nonpositive real. -/
theorem div_mem_slitPlane {p x y : ℝ × ℝ} (h : p ∉ segment ℝ x y) :
    (toC y - toC p) / (toC x - toC p) ∈ Complex.slitPlane := by
  have hx : toC x - toC p ≠ 0 :=
    toC_sub_ne_zero fun e => h (e ▸ left_mem_segment ℝ _ _)
  by_contra hs
  rw [Complex.mem_slitPlane_iff] at hs
  push Not at hs
  obtain ⟨hre, him⟩ := hs
  set z := (toC y - toC p) / (toC x - toC p) with hz
  have hB : toC y - toC p = (z.re : ℂ) * (toC x - toC p) := by
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [← e, hz, div_mul_cancel₀ _ hx]
  have key : y - p = z.re • (x - p) := by
    apply toC.injective
    rw [map_sub, map_smul, map_sub, hB, Complex.real_smul]
  have k1 : y.1 - p.1 = z.re * (x.1 - p.1) := by simpa using congrArg Prod.fst key
  have k2 : y.2 - p.2 = z.re * (x.2 - p.2) := by simpa using congrArg Prod.snd key
  have pos : 0 < 1 - z.re := by linarith
  apply h
  refine ⟨-z.re / (1 - z.re), 1 / (1 - z.re), div_nonneg (by linarith) pos.le,
    div_nonneg zero_le_one pos.le, by field_simp; ring, ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

/-- The angle of a segment is continuous at every point off the segment. -/
theorem continuousAt_segAngle {p x y : ℝ × ℝ} (h : p ∉ segment ℝ x y) :
    ContinuousAt (fun q => segAngle q x y) p := by
  have hx : toC x - toC p ≠ 0 :=
    toC_sub_ne_zero fun e => h (e ▸ left_mem_segment ℝ _ _)
  have c : Continuous toC := toC.continuous
  have c1 : Continuous fun q : ℝ × ℝ => toC y - toC q := continuous_const.sub c
  have c2 : Continuous fun q : ℝ × ℝ => toC x - toC q := continuous_const.sub c
  have hc : ContinuousAt (fun q : ℝ × ℝ => (toC y - toC q) / (toC x - toC q)) p :=
    c1.continuousAt.div c2.continuousAt hx
  have ha : ContinuousAt Complex.arg ((toC y - toC p) / (toC x - toC p)) :=
    Complex.continuousAt_arg (div_mem_slitPlane h)
  change ContinuousAt (Complex.arg ∘ fun q : ℝ × ℝ => (toC y - toC q) / (toC x - toC q)) p
  exact ContinuousAt.comp ha hc

/-- The angle sum of a chain is continuous at every point off the chain. -/
theorem continuousAt_windAngle {p : ℝ × ℝ} : ∀ L : List (ℝ × ℝ), p ∉ chainSet L →
    ContinuousAt (fun q => windAngle q L) p
  | [], _ => continuousAt_const
  | [_], _ => continuousAt_const
  | x :: y :: rest, h => by
    rw [chainSet_cons_cons, mem_union, not_or] at h
    exact (continuousAt_segAngle h.1).add (continuousAt_windAngle (y :: rest) h.2)

/-- Rotation by the angle of a segment sends the direction of `x - p` to that
of `y - p`. -/
theorem exp_segAngle {p x y : ℝ × ℝ} (hx : p ≠ x) (hy : p ≠ y) :
    ∃ ρ : ℝ, 0 < ρ ∧ Complex.exp (segAngle p x y * Complex.I) * (toC x - toC p) =
      ρ * (toC y - toC p) := by
  have hX := toC_sub_ne_zero hx
  have hY := toC_sub_ne_zero hy
  set z := (toC y - toC p) / (toC x - toC p) with hz
  have z0 : z ≠ 0 := div_ne_zero hY hX
  have n0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr z0
  refine ⟨‖z‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr z0), ?_⟩
  have e := Complex.norm_mul_exp_arg_mul_I z
  have zx : z * (toC x - toC p) = toC y - toC p := div_mul_cancel₀ _ hX
  have e2 : Complex.exp (segAngle p x y * Complex.I) = (‖z‖ : ℂ)⁻¹ * z := by
    unfold segAngle
    rw [← hz]
    field_simp
    rw [mul_comm]
    exact e
  rw [e2, Complex.ofReal_inv, mul_assoc, zx]

/-- Rotation by the angle sum of a chain sends the direction from `p` to the
first vertex to the direction from `p` to the last vertex. -/
theorem exp_windAngle {p : ℝ × ℝ} : ∀ (L : List (ℝ × ℝ)) (x z : ℝ × ℝ),
    L.head? = some x → L.getLast? = some z → p ∉ chainSet L → p ≠ x →
    ∃ ρ : ℝ, 0 < ρ ∧ Complex.exp (windAngle p L * Complex.I) * (toC x - toC p) =
      ρ * (toC z - toC p)
  | [], _, _, h, _, _, _ => by simp at h
  | [a], x, z, hh, hl, _, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh hl
    exact ⟨1, one_pos, by simp [windAngle]⟩
  | a :: y :: rest, x, z, hh, hl, hp, hx => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.getLast?_cons_cons] at hl
    rw [chainSet_cons_cons, mem_union, not_or] at hp
    have hy : p ≠ y := fun e => hp.1 (e ▸ right_mem_segment ℝ _ _)
    obtain ⟨ρ₁, h₁, e₁⟩ := exp_segAngle hx hy
    obtain ⟨ρ₂, h₂, e₂⟩ := exp_windAngle (y :: rest) y z rfl hl hp.2 hy
    refine ⟨ρ₁ * ρ₂, mul_pos h₁ h₂, ?_⟩
    rw [windAngle_cons_cons, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm (Complex.exp _),
      mul_assoc, e₁, mul_left_comm, e₂]
    push_cast
    ring

/-! ### The jump across the midpoint of a segment -/

/-- The point over the midpoint of the segment from `x` to `y`, offset by `t`
times the vector `y - x` turned by a quarter turn. So `t` is the signed height in
units of the segment length: the signed Euclidean height is `t * ‖toC y - toC x‖`
(the norm of `ℝ × ℝ` itself is the maximum norm). -/
noncomputable def sidePoint (x y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  toC.symm ((toC x + toC y) / 2 + t * Complex.I * (toC y - toC x))

theorem toC_sidePoint (x y : ℝ × ℝ) (t : ℝ) :
    toC (sidePoint x y t) = (toC x + toC y) / 2 + t * Complex.I * (toC y - toC x) :=
  toC.apply_symm_apply _

theorem sidePoint_zero (x y : ℝ × ℝ) : sidePoint x y 0 = midpoint ℝ x y := by
  apply toC.injective
  rw [toC_sidePoint, midpoint_eq_smul_add, map_smul, map_add, Complex.real_smul]
  simp
  ring

theorem continuous_sidePoint (x y : ℝ × ℝ) : Continuous (sidePoint x y) := by
  unfold sidePoint
  exact toC.symm.continuous.comp (by fun_prop)

/-- A side point at nonzero height is off the segment. -/
theorem sidePoint_notMem_segment {x y : ℝ × ℝ} (hxy : x ≠ y) {t : ℝ} (ht : t ≠ 0) :
    sidePoint x y t ∉ segment ℝ x y := by
  rintro ⟨a, b, -, -, hab, e⟩
  have hd : toC y - toC x ≠ 0 := toC_sub_ne_zero hxy
  have e' := congrArg toC e
  rw [toC_sidePoint, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul] at e'
  have ha : (a : ℂ) = 1 - b := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hab
  have : (toC y - toC x) * ((b : ℂ) - 1 / 2 - t * Complex.I) = 0 := by
    rw [ha] at e'
    linear_combination e'
  rcases mul_eq_zero.mp this with h | h
  · exact hd h
  · have := congrArg Complex.im h
    simp at this
    exact ht this

/-- The quotient `(y - p) / (x - p)` at the side point of height `t`; it does
not depend on the segment. -/
noncomputable def sideQuot (t : ℝ) : ℂ := (1 / 2 - t * Complex.I) / (-1 / 2 - t * Complex.I)

theorem sideQuot_den_ne (t : ℝ) : (-1 / 2 - t * Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem segAngle_sidePoint {x y : ℝ × ℝ} (hxy : x ≠ y) (t : ℝ) :
    segAngle (sidePoint x y t) x y = Complex.arg (sideQuot t) := by
  have hd : toC y - toC x ≠ 0 := toC_sub_ne_zero hxy
  unfold segAngle sideQuot
  rw [toC_sidePoint]
  congr 1
  rw [div_eq_div_iff _ (sideQuot_den_ne t)]
  · ring
  · intro h
    have e : (toC y - toC x) * (-1 / 2 - t * Complex.I) = 0 := by linear_combination h
    rcases mul_eq_zero.mp e with h | h
    · exact hd h
    · exact sideQuot_den_ne t h

theorem sideQuot_eq (t : ℝ) :
    sideQuot t = (((t ^ 2 - 1 / 4 : ℝ) : ℂ) + t * Complex.I) / ((1 / 4 + t ^ 2 : ℝ) : ℂ) := by
  have h2 : ((1 / 4 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
    exact_mod_cast this.ne'
  unfold sideQuot
  rw [div_eq_div_iff (sideQuot_den_ne t) h2]
  push_cast
  linear_combination (t : ℂ) ^ 2 * Complex.I_sq

theorem sideQuot_im (t : ℝ) : (sideQuot t).im = t / (1 / 4 + t ^ 2) := by
  rw [sideQuot_eq, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
    Complex.im_ofReal_mul, Complex.I_im]
  ring

theorem sideQuot_zero : sideQuot 0 = -1 := by
  unfold sideQuot
  norm_num

theorem continuous_sideQuot : Continuous sideQuot := by
  have h1 : Continuous fun t : ℝ => (1 / 2 - t * Complex.I : ℂ) := by fun_prop
  have h2 : Continuous fun t : ℝ => (-1 / 2 - t * Complex.I : ℂ) := by fun_prop
  exact h1.div h2 sideQuot_den_ne

/-- From the side of positive height the angle of the segment tends to `π`. Here
`t` is the height in units of the segment length (see `sidePoint`). -/
theorem tendsto_arg_sideQuot_pos :
    Tendsto (fun t : ℝ => Complex.arg (sideQuot t)) (𝓝[>] 0) (𝓝 Real.pi) := by
  have h1 : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} (-1) :=
    Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simp) (by simp)
  have h2 : Tendsto sideQuot (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := continuous_sideQuot.tendsto 0
      rw [sideQuot_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      change 0 ≤ (sideQuot t).im
      rw [sideQuot_im]
      positivity
  have := h1.tendsto.comp h2
  rwa [Complex.arg_neg_one] at this

/-- From the side of negative height the angle of the segment tends to `-π`. Here
`t` is the height in units of the segment length (see `sidePoint`). -/
theorem tendsto_arg_sideQuot_neg :
    Tendsto (fun t : ℝ => Complex.arg (sideQuot (-t))) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
  have h1 : Tendsto Complex.arg (𝓝[{z : ℂ | z.im < 0}] (-1)) (𝓝 (-Real.pi)) :=
    Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (by simp) (by simp)
  have h2 : Tendsto (fun t : ℝ => sideQuot (-t)) (𝓝[>] 0) (𝓝[{z : ℂ | z.im < 0}] (-1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (continuous_sideQuot.comp continuous_neg).tendsto 0
      simp only [Function.comp_apply, neg_zero, sideQuot_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      change (sideQuot (-t)).im < 0
      rw [sideQuot_im]
      have : (0 : ℝ) < 1 / 4 + (-t) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by linarith) this
  exact h1.comp h2

end FractionalPlanar.Recursion
