import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.FiveSecondStep : (by
  classical
  exact ∀ X Y N : ℤ,
    25 ∣ N → ¬ 5 ∣ X → ¬ 5 ∣ Y →
    (IsSquare (X ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + (Y - N) ^ 2) ∧
      IsSquare (X ^ 2 + (Y - N) ^ 2)) →
    125 ∣ N) := by
  have zeroRoot : ∀ x y r : ZMod 5, x ≠ 0 → y ≠ 0 →
      x ^ 2 + y ^ 2 = r ^ 2 → r = 0 := by decide
  have squareResidue : ∀ r : ZMod 5, r ^ 2 ∈ ({0, 1, 4} : Finset (ZMod 5)) := by
    decide
  have impossible : ∀ t p q : ZMod 5, p ≠ 0 → q ≠ 0 → p ^ 2 + q ^ 2 = 0 →
      t ∈ ({0, 1, 4} : Finset (ZMod 5)) →
      t + p ∈ ({0, 1, 4} : Finset (ZMod 5)) →
      t + q ∈ ({0, 1, 4} : Finset (ZMod 5)) →
      t + p + q ∈ ({0, 1, 4} : Finset (ZMod 5)) → False := by decide
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro X Y N hN hX hY hs
  obtain ⟨n, rfl⟩ := hN
  rcases hs with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  have hx : (X : ZMod 5) ≠ 0 := fun h =>
    hX ((ZMod.intCast_zmod_eq_zero_iff_dvd X 5).mp h)
  have hy : (Y : ZMod 5) ≠ 0 := fun h =>
    hY ((ZMod.intCast_zmod_eq_zero_iff_dvd Y 5).mp h)
  have haMod : (X : ZMod 5) ^ 2 + (Y : ZMod 5) ^ 2 = (a : ZMod 5) ^ 2 := by
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul, pow_two] using
      congrArg (fun z : ℤ => (z : ZMod 5)) ha
  have hxy : (X : ZMod 5) ^ 2 + (Y : ZMod 5) ^ 2 = 0 := by
    simp only [haMod, zeroRoot _ _ _ hx hy haMod, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have h25 : ((25 : ℤ) : ZMod 5) = 0 := by decide
  have shiftCast (z : ℤ) : ((z - 25 * n : ℤ) : ZMod 5) = (z : ZMod 5) := by
    simp only [Int.cast_sub, Int.cast_mul, h25, zero_mul, sub_zero]
  have rootDvd (x y r : ℤ) (h : x ^ 2 + y ^ 2 = r * r)
      (hx' : (x : ZMod 5) = (X : ZMod 5)) (hy' : (y : ZMod 5) = (Y : ZMod 5)) :
      5 ∣ r := by
    have hr : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 = (r : ZMod 5) * (r : ZMod 5) := by
      simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul] using
        congrArg (fun z : ℤ => (z : ZMod 5)) h
    rw [hx', hy', hxy] at hr
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r 5).mp (eq_zero_of_mul_self_eq_zero hr.symm)
  obtain ⟨a₀, rfl⟩ := rootDvd X Y a ha rfl rfl
  obtain ⟨b₀, rfl⟩ := rootDvd (X - 25 * n) Y b hb (shiftCast X) rfl
  obtain ⟨c₀, rfl⟩ := rootDvd (X - 25 * n) (Y - 25 * n) c hc (shiftCast X) (shiftCast Y)
  obtain ⟨d₀, rfl⟩ := rootDvd X (Y - 25 * n) d hd rfl (shiftCast Y)
  have unscale (r s k : ℤ)
      (h : (5 * r) * (5 * r) - (5 * s) * (5 * s) = 25 * k) :
      r ^ 2 = s ^ 2 + k := by
    refine mul_right_injective₀ (show (25 : ℤ) ≠ 0 by decide) ?_
    calc
      25 * r ^ 2 = ((5 * r) * (5 * r) - (5 * s) * (5 * s)) + (5 * s) * (5 * s) := by ring
      _ = 25 * (s ^ 2 + k) := by rw [h]; ring
  have hB : b₀ ^ 2 = a₀ ^ 2 + (25 * n ^ 2 - 2 * n * X) := by
    apply unscale
    rw [← hb, ← ha]
    ring
  have hC : c₀ ^ 2 = b₀ ^ 2 + (25 * n ^ 2 - 2 * n * Y) := by
    apply unscale
    rw [← hc, ← hb]
    ring
  have hD : d₀ ^ 2 = a₀ ^ 2 + (25 * n ^ 2 - 2 * n * Y) := by
    apply unscale
    rw [← hd, ← ha]
    ring
  let k : ZMod 5 := -(((2 : ℤ) : ZMod 5) * (n : ZMod 5))
  have castIncrement (z : ℤ) :
      ((25 * n ^ 2 - 2 * n * z : ℤ) : ZMod 5) = k * (z : ZMod 5) := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, h25, zero_mul, zero_sub, k, neg_mul]
  have castStep (r s z : ℤ) (h : r ^ 2 = s ^ 2 + (25 * n ^ 2 - 2 * n * z)) :
      (r : ZMod 5) ^ 2 = (s : ZMod 5) ^ 2 + k * (z : ZMod 5) := by
    simpa only [Int.cast_pow, Int.cast_add, castIncrement] using
      congrArg (fun z : ℤ => (z : ZMod 5)) h
  have hBz := castStep b₀ a₀ X hB
  have hDz := castStep d₀ a₀ Y hD
  have hCz : (c₀ : ZMod 5) ^ 2 = (a₀ : ZMod 5) ^ 2 + k * (X : ZMod 5) + k * (Y : ZMod 5) :=
    (castStep c₀ b₀ Y hC).trans (congrArg (fun v : ZMod 5 => v + k * (Y : ZMod 5)) hBz)
  by_contra h125
  have hn : (n : ZMod 5) ≠ 0 := by
    intro hn
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp hn
    exact h125 ⟨m, by rw [hm]; ring⟩
  have hk : k ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by decide) hn)
  have hIncrements : (k * (X : ZMod 5)) ^ 2 + (k * (Y : ZMod 5)) ^ 2 = 0 := by
    calc
      _ = k ^ 2 * ((X : ZMod 5) ^ 2 + (Y : ZMod 5) ^ 2) := by ring
      _ = 0 := by rw [hxy, mul_zero]
  exact impossible _ _ _ (mul_ne_zero hk hx) (mul_ne_zero hk hy) hIncrements
    (squareResidue (a₀ : ZMod 5))
    (by simpa only [← hBz] using squareResidue (b₀ : ZMod 5))
    (by simpa only [← hDz] using squareResidue (d₀ : ZMod 5))
    (by simpa only [← hCz] using squareResidue (c₀ : ZMod 5))
