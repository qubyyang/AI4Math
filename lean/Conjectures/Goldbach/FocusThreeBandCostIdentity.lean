import Mathlib

theorem Conjectures.Goldbach.FocusThreeBandCostIdentity : (∀ C B₀ B₁ B₂ : Finset ℕ, B₀ ⊆ C → B₁ ⊆ C → B₂ ⊆ C →
      (B₀.card + B₁.card + B₂.card <
          C.card + (B₀ ∩ B₁).card + (B₁ ∩ B₂).card ↔
        (B₀ ∪ B₁ ∪ B₂).card + ((B₀ ∩ B₂) \ B₁).card < C.card)) := by
  intro C B₀ B₁ B₂ _ _ _
  have h1 := Finset.card_union_add_card_inter (B₀ ∪ B₁) B₂
  have h2 := Finset.card_union_add_card_inter B₀ B₁
  have h3 := Finset.card_union_add_card_inter (B₀ ∩ B₂) (B₁ ∩ B₂)
  have h4 : (B₀ ∪ B₁) ∩ B₂ = (B₀ ∩ B₂) ∪ (B₁ ∩ B₂) := Finset.union_inter_distrib_right B₀ B₁ B₂
  have h5 : (B₀ ∩ B₂) ∩ (B₁ ∩ B₂) = B₀ ∩ B₁ ∩ B₂ := by
    ext x; simp [and_comm, and_left_comm, and_assoc]
  have h6 := Finset.card_sdiff_add_card_inter (B₀ ∩ B₂) B₁
  have h7 : (B₀ ∩ B₂) ∩ B₁ = B₀ ∩ B₁ ∩ B₂ := by
    ext x; simp [and_comm, and_left_comm, and_assoc]
  rw [h4] at h1
  rw [h5] at h3
  rw [h7] at h6
  omega
