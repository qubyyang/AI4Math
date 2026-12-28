import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsOkProductSquarefree : (let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); ∀ j k : ℕ, ok j k → Squarefree (j * k)) := by
  dsimp only
  rintro j k ⟨-, -, hj, hk, hcop, -⟩
  exact (Nat.squarefree_mul hcop).2 ⟨hj, hk⟩
