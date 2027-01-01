import Mathlib

theorem Conjectures.RationalDistanceSquare.ThirteenClasses : (by
  classical
  exact ∀ x y : ZMod 13,
    (IsSquare (x ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + (y - 1) ^ 2) ∧
      IsSquare (x ^ 2 + (y - 1) ^ 2)) ↔
    ((x = 0 ∨ x = 1) ∧ (y = 4 ∨ y = 5 ∨ y = 9 ∨ y = 10)) ∨
    ((y = 0 ∨ y = 1) ∧ (x = 4 ∨ x = 5 ∨ x = 9 ∨ x = 10)) ∨
    (x = 7 ∧ (y = 5 ∨ y = 9)) ∨ (y = 7 ∧ (x = 5 ∨ x = 9))) := by
  unfold IsSquare
  first
    | decide
    | letI (p : ZMod 13 → Prop) [DecidablePred p] :
          Decidable (∃ r, p r) := Fintype.decidableExistsFintype
      letI (p : ZMod 13 → Prop) [DecidablePred p] :
          Decidable (∀ r, p r) := Fintype.decidableForallFintype
      decide
    | simp only [ZMod]
      decide
