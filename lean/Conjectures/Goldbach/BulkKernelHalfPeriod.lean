import Mathlib

theorem Conjectures.Goldbach.BulkKernelHalfPeriod : (by
  classical
  exact let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
    let K := fun (n : ℕ) (t : ℝ) =>
      (∑ j ∈ Finset.range (L n),
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)
    ∀ (n : ℕ) (t : ℝ), K n (t + 1 / 2) = K n t ∧ K n 0 = 1) := by
  intro L K n t
  dsimp [K]
  constructor
  · apply congrArg (fun x : ℝ => x / (L n : ℝ))
    apply Finset.sum_congr rfl
    intro j hj
    rw [show 2 * Real.pi * (2 : ℝ) ^ (j + 1) * (t + 1 / 2) =
        2 * Real.pi * (2 : ℝ) ^ (j + 1) * t +
          (((2 : ℕ) ^ j : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast
      rw [pow_succ (2 : ℝ) j]
      ring]
    first
    | exact Real.cos_add_nat_mul_two_pi _ _
    | simpa only [mul_comm] using
        (Real.cos_add_nat_mul_two_pi (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t) ((2 : ℕ) ^ j))
    | exact Real.cos_add_int_mul_two_pi _ (Int.ofNat ((2 : ℕ) ^ j))
    | rw [mul_comm (((2 : ℕ) ^ j : ℕ) : ℝ)]
      simp
  · simp only [mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    apply div_self
    have h : 0 < max 1 (Nat.log 2 n / 2) :=
      lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    change (↑(max 1 (Nat.log 2 n / 2)) : ℝ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt h)
