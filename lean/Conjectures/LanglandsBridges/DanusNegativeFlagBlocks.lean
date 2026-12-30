import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

theorem Conjectures.LanglandsBridges.DanusNegativeFlagBlocks : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [CharP R 2],
      let F := fun x : Fin 11 → R =>
        ![x 1,x 2+x 3,x 4,x 4+x 5,x 6+x 7,x 7,x 8,x 8,x 9,x 10,0]
      (∀ x, (F x = 0 ↔ ∃ a b : R, x = ![a,0,b,b,0,0,0,0,0,0,0])) ∧
      ∀ y, ((∃ x, F x = y) ↔ y 6 = y 7 ∧ y 10 = 0)) := by
  intro R ringR charR F
  constructor
  · intro x
    constructor
    · intro hx
      have row (i : Fin 11) : F x i = 0 := congrFun hx i
      have h1 : x 1 = 0 := row 0
      have h23 : x 2 + x 3 = 0 := row 1
      have h2 : x 2 = x 3 := CharTwo.add_eq_zero.mp h23
      have h4 : x 4 = 0 := row 2
      have h45 : x 4 + x 5 = 0 := row 3
      have h5 : x 5 = 0 := by simpa only [h4, zero_add] using h45
      have h7 : x 7 = 0 := row 5
      have h67 : x 6 + x 7 = 0 := row 4
      have h6 : x 6 = 0 := by simpa only [h7, add_zero] using h67
      have h8 : x 8 = 0 := row 6
      have h9 : x 9 = 0 := row 8
      have h10 : x 10 = 0 := row 9
      refine ⟨x 0, x 3, ?_⟩
      funext i
      fin_cases i <;> first
        | rfl
        | exact h1
        | exact h2
        | exact h4
        | exact h5
        | exact h6
        | exact h7
        | exact h8
        | exact h9
        | exact h10
    · intro hx
      obtain ⟨a, b, rfl⟩ := hx
      funext i
      fin_cases i <;> first
        | rfl
        | exact CharTwo.add_self_eq_zero b
        | exact add_zero (0 : R)
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := hy
      have h6 : x 8 = y 6 := congrFun hx (6 : Fin 11)
      have h7 : x 8 = y 7 := congrFun hx (7 : Fin 11)
      have h10 : (0 : R) = y 10 := congrFun hx (10 : Fin 11)
      exact ⟨h6.symm.trans h7, h10.symm⟩
    · intro hy
      obtain ⟨h67, h10⟩ := hy
      refine ⟨![0, y 0, y 1, 0, y 2, y 2 + y 3, y 4 + y 5, y 5, y 6, y 8, y 9], ?_⟩
      funext i
      fin_cases i <;> first
        | rfl
        | exact add_zero (y 1)
        | exact CharTwo.add_cancel_left (y 2) (y 3)
        | exact CharTwo.add_cancel_right (y 4) (y 5)
        | exact h67
        | exact h10.symm
