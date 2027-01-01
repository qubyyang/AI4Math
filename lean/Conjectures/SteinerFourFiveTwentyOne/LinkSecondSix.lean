import Mathlib.Data.Finset.Card

theorem Conjectures.SteinerFourFiveTwentyOne.LinkSecondSix : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ E : Finset (Finset (Fin 21)),
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      X.card = 16 → closed X → (∀ S T, closed S → closed T → closed (S \ T)) →
      ∀ U V, closed U → closed V → U.card = 4 → V.card = 6 → Disjoint U V →
      closed ((X \ U) \ V) ∧ ((X \ U) \ V).card = 6) := by
  classical
  intro X E
  dsimp only
  intro hXCard hXClosed hDiff U V hU hV hUCard hVCard hDisjoint
  have hUX : U ⊆ X := hU.1
  have hVSubset : V ⊆ X \ U := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hV.1 hx, fun hxu => Finset.disjoint_left.mp hDisjoint hxu hx⟩
  refine ⟨hDiff (X \ U) V (hDiff X U hXClosed hU) hV, ?_⟩
  calc
    ((X \ U) \ V).card = (16 - 4) - 6 := by
      rw [Finset.card_sdiff_of_subset hVSubset, Finset.card_sdiff_of_subset hUX,
        hXCard, hUCard, hVCard]
    _ = 6 := rfl
