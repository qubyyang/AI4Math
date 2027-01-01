import Mathlib.Data.Finset.Card

theorem Conjectures.SteinerFourFiveTwentyOne.LinkLongCut : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ E : Finset (Finset (Fin 21)),
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      X.card = 16 → closed X → (∀ S T, closed S → closed T → closed (S \ T)) →
      (∀ S, closed S → S.card ≠ 2 ∧ S.card ≠ 4 ∧ S.card ≠ 6) →
      ∀ S, closed S → S.card ≠ 10 ∧ S.card ≠ 12 ∧ S.card ≠ 14) := by
  classical
  intro X E
  dsimp only
  intro hX hclosed hdiff hsmall S hS
  have hcomp := hsmall (X \ S) (hdiff X S hclosed hS)
  rw [Finset.card_sdiff_of_subset hS.1, hX] at hcomp
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h] at hcomp
    exact hcomp.2.2 rfl
  · intro h
    rw [h] at hcomp
    exact hcomp.2.1 rfl
  · intro h
    rw [h] at hcomp
    exact hcomp.1 rfl
