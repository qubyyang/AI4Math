import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Ideal.Operations

theorem Conjectures.LanglandsBridges.DanusEndpointAnnihilatorExponent : (by
  classical
  exact
    ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
      (I : Ideal R) (F : ℕ → Submodule R M) (a : ℕ → ℕ) (n : ℕ),
      F 0 = ⊥ → F n = ⊤ →
      (∀ i < n, ∀ r ∈ I^(a i), ∀ x ∈ F (i+1), r • x ∈ F i) →
      ∀ r ∈ I^(∑ i ∈ Finset.range n, a i), ∀ x : M, r • x = 0) := by
  intro R M _ _ _ I F a n hzero htop hstep
  have annihilates : ∀ k ≤ n, ∀ r ∈ I ^ (∑ i ∈ Finset.range k, a i),
      ∀ x ∈ F k, r • x = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ r _ x hx
      have hx0 : x = 0 := by
        simpa only [hzero, Submodule.mem_bot] using hx
      rw [hx0, smul_zero]
    | succ k ih =>
      intro hk r hr x hx
      have hlt : k < n := Nat.lt_of_succ_le hk
      have hr' : r ∈ I ^ (∑ i ∈ Finset.range k, a i) * I ^ a k := by
        rw [Finset.sum_range_succ] at hr
        by_cases ha : a k = 0
        · have hone : (1 : R) ∈ I ^ a k := by
            rw [ha, Submodule.pow_zero, Ideal.one_eq_top]
            exact Submodule.mem_top
          rw [ha, Nat.add_zero] at hr
          simpa only [mul_one] using Ideal.mul_mem_mul hr hone
        · rw [Submodule.pow_add I ha] at hr
          exact hr
      refine Submodule.mul_induction_on (C := fun s : R => s • x = 0) hr' ?_ ?_
      · intro p hp q hq
        rw [mul_smul]
        exact ih (Nat.le_of_lt hlt) p hp (q • x) (hstep k hlt q hq x hx)
      · intro p q hp hq
        rw [add_smul, hp, hq, add_zero]
  intro r hr x
  have hx : x ∈ F n := by
    rw [htop]
    exact Submodule.mem_top
  exact annihilates n (Nat.le_refl n) r hr x hx
