import FractionalPlanar.Recursion.PortSuccessor

namespace FractionalPlanar.Recursion

private theorem rotate_cases {n : ℕ} (i : Fin n) :
    (i < finRotate n i ∧ ∀ j, i < j → finRotate n i ≤ j) ∨
    (∀ j, j ≤ i) ∧ ∀ j, finRotate n i ≤ j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rcases i with ⟨k,h⟩
    by_cases lt : k < n
    · rw [finRotate_of_lt lt]
      exact Or.inl ⟨lt_add_one k, fun j hj => (show k + 1 ≤ j.val by exact hj)⟩
    · have eq : k = n := by omega
      subst k
      rw [finRotate_last']
      exact Or.inr ⟨fun j => Fin.le_last j, fun j => Fin.zero_le j⟩

/-- “Handle wraparound and singleton port sets explicitly.” Rotation advances
to the least strictly greater port, or goes from the greatest to the least.
If it fixes a port, that port is the entire set. -/
theorem perimeterRotation_cases {A : Type} [Finite A] (c : ℝ × ℝ) (r : ℝ)
    (p : A ↪ ℝ × ℝ) (i : A) :
    let k := fun j => squareKey c r (p j)
    let t := perimeterRotation c r p i
    ((k i < k t ∧ ∀ j, k i < k j → k t ≤ k j) ∨
      (∀ j, k j ≤ k i) ∧ ∀ j, k t ≤ k j) ∧
    (t = i ↔ ∀ j, j = i) := by
  classical
  letI := Fintype.ofFinite A
  letI := LinearOrder.lift' (fun x => squareKey c r (p x))
    ((squareKey_injective c r).comp p.injective)
  let rank := (Fintype.orderIsoFinOfCardEq A rfl).symm
  let t := rank.symm (finRotate _ (rank i))
  change ((i < t ∧ ∀ j, i < j → t ≤ j) ∨
    (∀ j, j ≤ i) ∧ ∀ j, t ≤ j) ∧ (t = i ↔ ∀ j, j = i)
  have eq : rank t = finRotate _ (rank i) := rank.apply_symm_apply _
  have h : (i < t ∧ ∀ j, i < j → t ≤ j) ∨ (∀ j, j ≤ i) ∧ ∀ j, t ≤ j := by
    rcases rotate_cases (rank i) with ⟨lt, next⟩ | ⟨last,first⟩
    · exact Or.inl ⟨rank.lt_iff_lt.mp (eq ▸ lt), fun j hj =>
        rank.le_iff_le.mp (eq ▸ next _ (rank.strictMono hj))⟩
    · exact Or.inr ⟨fun j => rank.le_iff_le.mp (last _), fun j =>
        rank.le_iff_le.mp (eq ▸ first _)⟩
  refine ⟨h, ?_, fun all => all t⟩
  intro fixed j
  rw [fixed] at h
  rcases h with ⟨bad,_⟩ | ⟨last,first⟩
  · exact (lt_irrefl _ bad).elim
  · exact le_antisymm (last _) (first _)

end FractionalPlanar.Recursion