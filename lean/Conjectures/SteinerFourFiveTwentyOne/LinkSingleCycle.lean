import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Order

theorem Conjectures.SteinerFourFiveTwentyOne.LinkSingleCycle : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ E : Finset (Finset (Fin 21)),
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      X.card = 16 → (∀ S, closed S → ∃ n : ℕ, S.card = 2 * n) →
      (∀ S, closed S → S.card ≠ 2 ∧ S.card ≠ 4 ∧ S.card ≠ 6 ∧ S.card ≠ 8 ∧
        S.card ≠ 10 ∧ S.card ≠ 12 ∧ S.card ≠ 14) →
      ∀ S, closed S → S.Nonempty → S = X) := by
  classical
  intro X E
  dsimp only
  intro hX hEven hExcluded S hS hNonempty
  have hSubset : S ⊆ X := hS.1
  have hUpper : S.card ≤ X.card := Finset.card_le_card hSubset
  have hPositive : 0 < S.card := Finset.card_pos.mpr hNonempty
  obtain ⟨n, hn⟩ := hEven S hS
  obtain ⟨h2, h4, h6, h8, h10, h12, h14⟩ := hExcluded S hS
  exact Finset.eq_of_subset_of_card_le hSubset (by omega)
