import Mathlib

theorem Conjectures.Goldbach.RedARoughThreeFactorProductSandwich : (∀ u v : ℕ,
  Nat.Prime u → Nat.Prime v → u < v →
  u * u < u * v ∧ u * v < v * v ∧ u ∣ u * v ∧ v ∣ u * v) := by
  intro u v hu hv huv
  have h₁ : u * u < u * v := Nat.mul_lt_mul_of_pos_left huv hu.pos
  have h₂ : u * v < v * v := Nat.mul_lt_mul_of_pos_right huv hv.pos
  refine ⟨h₁, h₂, ⟨v, rfl⟩, ⟨u, ?_⟩⟩
  exact Nat.mul_comm u v
