import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

theorem Conjectures.MolsTen.DecisionTreeSortingLowerBound : (∀ (n d : ℕ) (f : Equiv.Perm (Fin n) → (Fin d → Bool)), Function.Injective f → Nat.factorial n ≤ 2 ^ d) := by
  intro n d f hf
  simpa only [Fintype.card_perm, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf
