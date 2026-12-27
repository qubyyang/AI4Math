import Mathlib.Analysis.SpecificLimits.Normed

/-- The polynomially weighted geometric tail used in the exceptional-descent manuscript
is summable. Shift the polynomial-geometric series by one and divide by `r`. -/
theorem Conjectures.Langlands.ConeTail : (by
  classical
  exact ∀ A : ℕ, ∀ r : ℝ, 0 < r → r < 1 → Summable (fun j : ℕ => (1+(j:ℝ))^A * r^j)) := by
  intro A r hr hr₁
  have hn : ‖r‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_pos hr]
  have hs : Summable (fun j : ℕ => (j : ℝ)^A * r^j) :=
    summable_pow_mul_geometric_of_norm_lt_one A hn
  have ht : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ)^A * r^(j + 1)) :=
    (summable_nat_add_iff 1).2 hs
  refine (ht.mul_right r⁻¹).congr fun j => ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm (j : ℝ) 1, pow_succ r j,
    mul_assoc ((1 + (j : ℝ))^A), mul_assoc (r^j), mul_inv_cancel₀ hr.ne', mul_one]
