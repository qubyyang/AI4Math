import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

theorem Conjectures.MolsTen.MacwilliamsCharacterOrthogonality : (∀ (n : ℕ) (a : Fin n → ZMod 2), a ≠ 0 → ∑ x : Fin n → ZMod 2, (if ∑ i, a i * x i = 0 then (1 : ℝ) else -1) = 0) := by
  intro n a ha
  have binary (z : ZMod 2) : z = 0 ∨ z = 1 := by
    by_cases hz : z = 0
    · exact Or.inl hz
    · have hv : z.val = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ z.val_lt)
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero z).mp h))))
      right
      calc
        z = (z.val : ZMod 2) := (ZMod.natCast_zmod_val z).symm
        _ = 1 := by simp [hv]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply ha
    funext i
    apply Classical.byContradiction
    intro hi
    exact h ⟨i, hi⟩
  have haj : a j = 1 := (binary (a j)).resolve_left hj
  let b : Fin n → ZMod 2 := fun i => if i = j then 1 else 0
  let D : (Fin n → ZMod 2) → ZMod 2 := fun x => ∑ i, a i * x i
  have hb : D b = 1 := by
    simp [D, b, mul_ite, haj]
  have hD (x : Fin n → ZMod 2) : D (x + b) = D x + 1 := by
    calc
      D (x + b) = D x + D b := by
        simp only [D, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      _ = D x + 1 := by rw [hb]
  let f : (Fin n → ZMod 2) → ℝ := fun x => if D x = 0 then 1 else -1
  have flip (x : Fin n → ZMod 2) : f (x + b) = -f x := by
    have hone : (1 : ZMod 2) + 1 = 0 := by decide
    change (if D (x + b) = 0 then (1 : ℝ) else -1) =
      -(if D x = 0 then (1 : ℝ) else -1)
    rw [hD]
    rcases binary (D x) with hx | hx <;> simp [hx, hone]
  let S : ℝ := ∑ x, f x
  change S = 0
  have hS : S = -S := by
    calc
      S = ∑ x, f (x + b) := (Equiv.sum_comp (Equiv.addRight b) f).symm
      _ = ∑ x, -f x := Finset.sum_congr rfl (fun x _ => flip x)
      _ = -S := Finset.sum_neg_distrib f
  apply add_self_eq_zero.mp
  calc
    S + S = S + (-S) := congrArg (fun t => S + t) hS
    _ = 0 := add_neg_cancel S
