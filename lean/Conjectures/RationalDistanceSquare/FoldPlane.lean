import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring.Basic

theorem Conjectures.RationalDistanceSquare.FoldPlane : (by
  classical
  exact ∀ X Y N : ℤ,
    0 < N → Nat.gcd (Int.gcd X Y) N.natAbs = 1 →
    (IsSquare (X ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + (Y - N) ^ 2) ∧
      IsSquare (X ^ 2 + (Y - N) ^ 2)) →
    ∃ U V : ℤ, U ≤ V ∧ 2 * V ≤ N ∧
      Nat.gcd (Int.gcd U V) N.natAbs = 1 ∧
      IsSquare (U ^ 2 + V ^ 2) ∧
      IsSquare ((U - N) ^ 2 + V ^ 2) ∧
      IsSquare ((U - N) ^ 2 + (V - N) ^ 2) ∧
      IsSquare (U ^ 2 + (V - N) ^ 2)) := by
  intro X Y N _ hg hs
  let Good (a b : ℤ) : Prop :=
    Nat.gcd (Int.gcd a b) N.natAbs = 1 ∧
    IsSquare (a ^ 2 + b ^ 2) ∧
    IsSquare ((a - N) ^ 2 + b ^ 2) ∧
    IsSquare ((a - N) ^ 2 + (b - N) ^ 2) ∧
    IsSquare (a ^ 2 + (b - N) ^ 2)
  have gcdReflect (a b : ℤ) :
      Nat.gcd (Int.gcd (N - a) b) N.natAbs = Nat.gcd (Int.gcd a b) N.natAbs := by
    calc
      Nat.gcd (Int.gcd (N - a) b) N.natAbs = Int.gcd (Int.gcd (N - a) b : ℤ) N := rfl
      _ = Int.gcd (N - a) (Int.gcd b N : ℤ) := Int.gcd_assoc (N - a) b N
      _ = Int.gcd a (Int.gcd b N : ℤ) :=
        Int.gcd_sub_left_left_of_dvd a (Int.gcd_dvd_right b N)
      _ = Int.gcd (Int.gcd a b : ℤ) N := (Int.gcd_assoc a b N).symm
      _ = Nat.gcd (Int.gcd a b) N.natAbs := rfl
  have reflectFirst {a b : ℤ} (h : Good a b) : Good (N - a) b := by
    rcases h with ⟨hg', h₁, h₂, h₃, h₄⟩
    have hnear : (N - a) ^ 2 = (a - N) ^ 2 := by ring1
    have hfar : (N - a - N) ^ 2 = a ^ 2 := by ring1
    exact ⟨by simpa only [gcdReflect a b] using hg',
      by simpa only [hnear] using h₂,
      by simpa only [hfar] using h₁,
      by simpa only [hfar] using h₄,
      by simpa only [hnear] using h₃⟩
  have swapGood {a b : ℤ} (h : Good a b) : Good b a := by
    rcases h with ⟨hg', h₁, h₂, h₃, h₄⟩
    exact ⟨by rwa [Int.gcd_comm b a],
      by rwa [Int.add_comm (b ^ 2) (a ^ 2)],
      by rwa [Int.add_comm ((b - N) ^ 2) (a ^ 2)],
      by rwa [Int.add_comm ((b - N) ^ 2) ((a - N) ^ 2)],
      by rwa [Int.add_comm (b ^ 2) ((a - N) ^ 2)]⟩
  have foldFirst {a b : ℤ} (h : Good a b) : Good (min a (N - a)) b := by
    rcases Int.le_total a (N - a) with hab | hba
    · rw [Int.min_eq_left hab]
      exact h
    · rw [Int.min_eq_right hba]
      exact reflectFirst h
  have foldBound (a : ℤ) : 2 * min a (N - a) ≤ N := by
    have hsum : a + (N - a) = N := by ring1
    have h := Int.add_le_add (Int.min_le_left a (N - a)) (Int.min_le_right a (N - a))
    simpa only [Int.two_mul, hsum] using h
  let A := min X (N - X)
  let B := min Y (N - Y)
  have hXY : Good X Y := ⟨hg, hs⟩
  have hAY : Good A Y := foldFirst hXY
  have hBA : Good B A := foldFirst (swapGood hAY)
  rcases Int.le_total A B with h | h
  · exact ⟨A, B, h, foldBound Y, swapGood hBA⟩
  · exact ⟨B, A, h, foldBound X, hBA⟩
