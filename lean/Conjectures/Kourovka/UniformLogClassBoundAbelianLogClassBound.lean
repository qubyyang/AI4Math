import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundAbelianLogClassBound : (∀ (G : Type) [CommGroup G] [Finite G], Real.logb 2 (Nat.card G : ℝ) ≤ (Nat.card (ConjClasses G) : ℝ)) := by
  intro G _ _
  have hcard : Nat.card (ConjClasses G) = Nat.card G := by
    symm
    refine Nat.card_congr (Equiv.ofBijective ConjClasses.mk ⟨?_, ?_⟩)
    · intro a b hab
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hab
      rcases hab with ⟨c, hc⟩
      simpa [mul_comm, mul_assoc] using hc
    · intro x
      refine Quot.inductionOn x fun a => ⟨a, rfl⟩
  rw [hcard]
  have hpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := Nat.card G)).le
