import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkShortCut : (by
    classical
    exact
      ∀ X : Finset (Fin 21), X.card = 16 → ∀ E : Finset (Finset (Fin 21)), (∀ e ∈ E, e ⊆ X) →
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      let n := fun m : ℕ => ((X.powersetCard m).filter (fun S => ∀ e ∈ E, e ⊆ S ∨ Disjoint e S)).card
      let k := if 3 ≤ n 4 then 1 else if 2 ≤ n 4 then 2 else if 1 ≤ n 4 then
        (if 1 ≤ n 6 then 3 else 4) else if 1 ≤ n 6 then 5 else if 1 ≤ n 8 then 6 else 7
      6 ≤ k → ∀ S, closed S → S.card ≠ 4 ∧ S.card ≠ 6) := by
  classical
  intro X _ E _ closed n k hk S hS
  change S ⊆ X ∧ (∀ e ∈ E, e ⊆ S ∨ Disjoint e S) at hS
  have hcount (m : ℕ) (hm : S.card = m) : 1 ≤ n m := by
    have hmem : S ∈ (X.powersetCard m).filter (fun T => ∀ e ∈ E, e ⊆ T ∨ Disjoint e T) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS.1, hm⟩, hS.2⟩
    exact Finset.one_le_card.mpr ⟨S, hmem⟩
  by_cases h3 : 3 ≤ n 4
  · simp [k, h3] at hk
  by_cases h2 : 2 ≤ n 4
  · simp [k, h3, h2] at hk
  by_cases h4 : 1 ≤ n 4
  · by_cases h6 : 1 ≤ n 6 <;> simp [k, h3, h2, h4, h6] at hk
  by_cases h6 : 1 ≤ n 6
  · simp [k, h3, h2, h4, h6] at hk
  exact ⟨fun hm => h4 (hcount 4 hm), fun hm => h6 (hcount 6 hm)⟩
