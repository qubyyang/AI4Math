import Mathlib.Data.Finset.Disjoint

theorem Conjectures.SteinerFourFiveTwentyOne.LinkSaturatedCut : (by
    classical
    exact
      ∀ M : Finset (Finset (Fin 21)), (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) →
      ∀ S : Finset (Fin 21), (∀ x ∈ S, ∃ e ∈ M, x ∈ e ∧ e ⊆ S) → ∀ e ∈ M, e ⊆ S ∨ Disjoint e S) := by
  classical
  intro M hM S hS e he
  by_cases hd : Disjoint e S
  · exact Or.inr hd
  · obtain ⟨x, hxe, hxS⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨f, hf, hxf, hfS⟩ := hS x hxS
    have hef : e = f := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hM e he f hf hne)) hxe hxf
    subst f
    exact Or.inl hfS
