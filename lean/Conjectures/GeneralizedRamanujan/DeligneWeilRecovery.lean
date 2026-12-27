import Mathlib

/-- The recovery step in C3 of the generic temperedness manuscript
(`04-temperedness/paper.md`, line 336 in revision `9eae387a1d9a97f76bf88f0f92381f17e39277b2`).
Every Weil–SL₂ pair is a corrected Weil element times an element of the
second factor, so the same conjugator works on the whole product. -/
theorem Conjectures.GeneralizedRamanujan.DeligneWeilRecovery : (by
  classical
  exact ∀ (W H : Type) [Group W] [Group H] (f g : W × Matrix.SpecialLinearGroup (Fin 2) ℂ →* H) (d : W → Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : H), (∀ s, a * f (1,s) = g (1,s) * a) → (∀ w, a * f (w,d w) = g (w,d w) * a) → ∀ t, a * f t = g t * a) := by
  intro W H _ _ f g d a hSL hWeil t
  rcases t with ⟨w, s⟩
  let r := (d w)⁻¹ * s
  have hfactor : (w, d w) * (1, r) = (w, s) := by
    change (w * 1, d w * ((d w)⁻¹ * s)) = (w, s)
    rw [mul_one, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← hfactor, map_mul f, map_mul g]
  calc
    a * (f (w, d w) * f (1, r)) = (a * f (w, d w)) * f (1, r) :=
      (mul_assoc _ _ _).symm
    _ = (g (w, d w) * a) * f (1, r) := by rw [hWeil w]
    _ = g (w, d w) * (a * f (1, r)) := mul_assoc _ _ _
    _ = g (w, d w) * (g (1, r) * a) := by rw [hSL r]
    _ = (g (w, d w) * g (1, r)) * a := (mul_assoc _ _ _).symm
