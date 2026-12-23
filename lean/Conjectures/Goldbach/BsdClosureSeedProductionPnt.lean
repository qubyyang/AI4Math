import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedProductionPnt : (by classical exact ∀ x y : ℝ, x ≤ y → (∑' p : Nat.Primes, if Real.log p.val ≤ x then Real.log p.val else 0) ≤ (∑' p : Nat.Primes, if Real.log p.val ≤ y then Real.log p.val else 0)) := by
  intro x y hxy
  have hsumm : ∀ z : ℝ, Summable (fun p : Nat.Primes => if Real.log p.val ≤ z then Real.log p.val else 0) := by
    intro z
    have hfin : {p : Nat.Primes | Real.log p.val ≤ z}.Finite := by
      have hsub : {p : Nat.Primes | Real.log p.val ≤ z} ⊆ {p : Nat.Primes | p.val ≤ Nat.floor (Real.exp z)} := by
        intro p hp
        have h1 : (p.val : ℝ) ≤ Real.exp z := by
          have hppos : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
          calc (p.val : ℝ) = Real.exp (Real.log p.val) := (Real.exp_log hppos).symm
            _ ≤ Real.exp z := Real.exp_le_exp.mpr hp
        exact Nat.le_floor h1
      exact (Set.finite_Iic (Nat.floor (Real.exp z))).preimage (fun a _ b _ h => Subtype.ext h) |>.subset hsub
    refine summable_of_ne_finset_zero (s := hfin.toFinset) ?_
    intro p hp
    have : ¬ Real.log p.val ≤ z := fun h => hp (hfin.mem_toFinset.mpr h)
    simp [this]
  refine (hsumm x).tsum_le_tsum ?_ (hsumm y)
  intro p
  by_cases h1 : Real.log p.val ≤ x
  · have h2 : Real.log p.val ≤ y := le_trans h1 hxy
    simp [h1, h2]
  · simp only [if_neg h1]
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
    · exact le_rfl
