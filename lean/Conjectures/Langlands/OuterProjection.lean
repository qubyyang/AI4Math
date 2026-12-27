import Mathlib.Algebra.Group.Subgroup.Ker

/-- In the nonlinear transfer manuscript, the factorization of the outer
projection identifies its kernel with the pullback of the target kernel and
remains valid after precomposition. -/
theorem Conjectures.Langlands.OuterProjection : (by
  classical
  exact ∀ (G H : Type) [Group G] [Group H] (D W : Type) [Group D] [Group W] (f : G →* H) (p : G →* D) (q : H →* D), q.comp f=p → q.ker.comap f=p.ker ∧ ∀ σ : W →* G, q.comp (f.comp σ)=p.comp σ) := by
  intro G H _ _ D W _ _ f p q h
  subst p
  constructor
  · ext x
    rfl
  · intro σ
    rfl
