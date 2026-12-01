import FractionalPlanar.Recursion.OuterInsertion

/-! # The normalized drawing of the nested join -/

namespace FractionalPlanar.Recursion
open Set

/-- The four permanent edges of the nested join, followed by the child table. -/
abbrev JoinEdge (E : Type*) := {e : Fin 5 // e ≠ 3} ⊕ E

def joinEnds {V E : Type*} [DecidableEq V] (x a : V) (ends : E → V × V) :
    JoinEdge E → JoinVertex x a × JoinVertex x a
  | .inl e => (.inl (Join.left e), .inl (Join.right e))
  | .inr e => (joinChild x a (ends e).1, joinChild x a (ends e).2)

/-- Every edge has at least one endpoint away from the two terminals. -/
def HasFreshEnd {V E : Type*} (x a : V) (ends : E → V × V) : Prop :=
  ∀ e, ((ends e).1 ≠ x ∧ (ends e).1 ≠ a) ∨ ((ends e).2 ≠ x ∧ (ends e).2 ≠ a)

-- “For the drawing start with the quadrilateral xwtz with diagonal wz and
-- replace edge xz by the cofacial copy in a thin disk along that edge.”
theorem nested_join_drawing {V E : Type*} [Fintype V] [DecidableEq V]
    (P : V → Point) (x a : V) (ends : E → V × V)
    (h : SegmentDrawing P ends) (hx : P x = (0,0)) (ha : P a = (1,0))
    (hs : ∀ v, v ≠ x → v ≠ a → 0 < (P v).2) (hfresh : HasFreshEnd x a ends) :
    ∃ Q : JoinVertex x a → Point, SegmentDrawing Q (joinEnds x a ends) ∧
      Q (.inl 0) = (0,0) ∧ Q (.inl 1) = (1,0) ∧
      (∀ v, v ≠ .inl 0 → v ≠ .inl 1 → 0 < (Q v).2) := by
  obtain ⟨f,T,hfx,hfa,hinj,hside,_,hf,himage,hm,hclear,hclosed,hkeep⟩ :=
    nested_join_reservations P x a h.injective hx ha hs
  obtain ⟨hdist,hpair,hforeign,_⟩ := Join.placement_hypotheses
  let F := f ∘ P
  let Q : JoinVertex x a → Point := Sum.elim Join.pos (fun v => F v.val)
  have hchild (v : V) : Q (joinChild x a v) = F v := by
    by_cases hv : v = x
    · subst v
      simpa [joinChild,Q,F] using hfx.symm
    by_cases hw : v = a
    · subst v
      simpa [joinChild,Q,F,hv] using hfa.symm
    simp [joinChild,Q,hv,hw]
  have hlocal : SegmentDrawing F ends := transport_drawing h hf (upper_points hx ha hs) himage
  have hregion (e : E) : segment ℝ (F (ends e).1) (F (ends e).2) ⊆ T := by
    rcases hfresh e with he | he
    · exact hclosed _ _ he.1 he.2
    · rw [segment_symm]
      exact hclosed _ _ he.1 he.2
  have hterminal {z : Point} (hz : z ∈ ({Join.pos 0, Join.pos 3} : Set Point))
      (e : E) (he : z ∈ segment ℝ (F (ends e).1) (F (ends e).2)) :
      z ∈ ({F (ends e).1, F (ends e).2} : Set Point) := by
    change F x = Join.pos 0 at hfx
    change F a = Join.pos 3 at hfa
    simp only [mem_insert_iff, mem_singleton_iff, ← hfx, ← hfa] at hz
    rcases hz with rfl | rfl
    · exact point_mem_ends hlocal (e := e) (v := x) he
    · exact point_mem_ends hlocal (e := e) (v := a) he
  have mixed (e : E) (d : {e : Fin 5 // e ≠ 3}) :
      EndpointOnly (F (ends e).1) (F (ends e).2)
        (Join.pos (Join.left d)) (Join.pos (Join.right d))
        (segment ℝ (F (ends e).1) (F (ends e).2))
        (segment ℝ (Join.pos (Join.left d)) (Join.pos (Join.right d))) := by
    intro z hz
    obtain ⟨ht, hd⟩ := hkeep d d.2 ⟨hregion e hz.1, hz.2⟩
    exact ⟨hterminal ht e hz.1, hd⟩
  refine ⟨Q, ⟨hinj, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro (e | e) he
    · exact hdist e (congrArg Q he)
    · have hh := congrArg Q he
      simp only [joinEnds,hchild] at hh
      exact h.distinct e (hlocal.injective hh)
  · rintro (e | e) (d | d) hed
    · exact segment_endpoints_of_proper
        (hpair e d (fun he => hed (congrArg Sum.inl (Subtype.ext he))))
    · simp only [joinEnds,hchild]
      intro z hz
      obtain ⟨hd,he⟩ := mixed d e ⟨hz.2,hz.1⟩
      exact ⟨he,hd⟩
    · simp only [joinEnds,hchild]
      exact mixed e d
    · simpa only [joinEnds,hchild] using hlocal.edges e d (fun he => hed (congrArg Sum.inr he))
  · rintro (e | e) (v | v) hl hr hv
    · exact hforeign e v (fun he => hl (congrArg Sum.inl he))
        (fun he => hr (congrArg Sum.inl he)) hv
    · have ht := (hkeep e e.2 ⟨hm v v.2.1 v.2.2,hv⟩).1
      change F x = Join.pos 0 at hfx
      change F a = Join.pos 3 at hfa
      simp only [mem_insert_iff, mem_singleton_iff, ← hfx, ← hfa] at ht
      exact ht.elim (fun he => v.2.1 (hlocal.injective he))
        (fun he => v.2.2 (hlocal.injective he))
    · simp only [joinEnds,hchild] at hv
      have ht : Join.pos v ∈ ({Join.pos 0, Join.pos 3} : Set Point) := by
        by_cases h₁ : v = 0
        · simp [h₁]
        by_cases h₂ : v = 3
        · simp [h₂]
        exact (hclear v h₁ h₂ (hregion e hv)).elim
      have hh := hterminal ht e hv
      simp only [mem_insert_iff,mem_singleton_iff] at hh
      exact hh.elim (fun he => hl (hinj (he.trans (hchild _).symm)))
        (fun he => hr (hinj (he.trans (hchild _).symm)))
    · simp only [joinEnds,hchild] at hv
      have hh := point_mem_ends hlocal (e := e) (v := v.val) hv
      simp only [mem_insert_iff,mem_singleton_iff] at hh
      exact hh.elim (fun he => hl (hinj (he.trans (hchild _).symm)))
        (fun he => hr (hinj (he.trans (hchild _).symm)))
  · norm_num [Q,Join.pos]
  · norm_num [Q,Join.pos]
  · rintro (v | v) hl hr
    · have hl' : v ≠ 0 := fun he => hl (congrArg Sum.inl he)
      have hr' : v ≠ 1 := fun he => hr (congrArg Sum.inl he)
      change 0 < (Join.pos v).2
      fin_cases v <;> norm_num [Join.pos,Matrix.cons_val_zero,Matrix.cons_val_succ] at *
    · exact hside v v.2.1 v.2.2

end FractionalPlanar.Recursion
