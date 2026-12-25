import Mathlib.Algebra.Group.Basic

theorem Conjectures.MolsTen.AbelianOrthomorphismMate : (∀ (G : Type) [AddCommGroup G] (φ : G → G), (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, φ r₁ - r₁ = φ r₂ - r₂ → r₁ = r₂) → (∀ r c₁ c₂ : G, r + c₁ = r + c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : G, r₁ + c = r₂ + c → r₁ = r₂) ∧ (∀ r c₁ c₂ : G, φ r + c₁ = φ r + c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : G, φ r₁ + c = φ r₂ + c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : G, r₁ + c₁ = r₂ + c₂ → φ r₁ + c₁ = φ r₂ + c₂ → r₁ = r₂ ∧ c₁ = c₂)) := by
  intro G _ φ hφ hdiff
  refine ⟨fun _ _ _ h => add_left_cancel h,
    fun _ _ _ h => add_right_cancel h,
    fun _ _ _ h => add_left_cancel h,
    fun r₁ r₂ _ h => hφ r₁ r₂ (add_right_cancel h), ?_⟩
  intro r₁ c₁ r₂ c₂ hsum hmate
  have hr : r₁ = r₂ := by
    apply hdiff
    calc
      φ r₁ - r₁ = (φ r₁ + c₁) - (r₁ + c₁) := (add_sub_add_right_eq_sub _ _ _).symm
      _ = (φ r₂ + c₂) - (r₂ + c₂) := by rw [hmate, hsum]
      _ = φ r₂ - r₂ := add_sub_add_right_eq_sub _ _ _
  rw [hr] at hsum
  exact ⟨hr, add_left_cancel hsum⟩
