import Mathlib

theorem Conjectures.GeneralizedRamanujan.GenericSlice : (by
  classical
  exact ∀ (G X Y : Type) [Group G] [MulAction G X] (χ : G →* ℂˣ) (W : X → Y → ℂ), (∀ g x y, W (g • x) y = (χ g : ℂ) * W x y) → (∃ x y, W x y ≠ 0) → ∃ y, (∃ x, W x y ≠ 0) ∧ ∀ g x, W (g • x) y = (χ g : ℂ) * W x y) := by
  intro G X Y _ _ χ W equivariant nonzero
  obtain ⟨x, y, hxy⟩ := nonzero
  exact ⟨y, ⟨x, hxy⟩, fun g x' => equivariant g x' y⟩
