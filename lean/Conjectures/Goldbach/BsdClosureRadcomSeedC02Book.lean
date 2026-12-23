import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedC02Book : (by classical exact ∀ {B : ℤ} (pos : 0 < B) {N : ℕ} (u : Fin N → ℤ) (b : ∀ i, |u i| < B), let r := ∑ i : Fin N, B ^ i.val * u i; |r| < B^N ∧ (r = 0 → ∀ i, u i = 0)) := by
  intro B pos N
  induction N with
  | zero =>
    intro u b
    dsimp
    refine ⟨by simp, ?_⟩
    intro _ i
    exact Fin.elim0 i
  | succ n ih =>
    intro u b
    dsimp
    have hsplit : ∑ i : Fin (n + 1), B ^ i.val * u i =
        u 0 + B * ∑ i : Fin n, B ^ i.val * u i.succ := by
      rw [Fin.sum_univ_succ]
      simp [pow_succ', mul_assoc, Finset.mul_sum]
    rw [hsplit]
    obtain ⟨hbound, hzero⟩ := ih (fun i => u i.succ) (fun i => b i.succ)
    set r' := ∑ i : Fin n, B ^ i.val * u i.succ
    have h0 : |u 0| < B := b 0
    have hB0 : |B| = B := abs_of_pos pos
    constructor
    · have htri : |u 0 + B * r'| ≤ |u 0| + |B * r'| := abs_add_le _ _
      rw [abs_mul, hB0] at htri
      have hpow : B ^ (n + 1) = B * B ^ n := by rw [pow_succ']
      nlinarith
    · intro hsum
      have hdvd : B ∣ u 0 := ⟨-r', by linarith⟩
      have hnat : (u 0).natAbs < B.natAbs := by
        rw [← Int.ofNat_lt]
        simpa [Int.natCast_natAbs, hB0] using h0
      have hu0 : u 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hnat
      have hr' : r' = 0 := by
        have hBr : B * r' = 0 := by linarith
        exact (mul_eq_zero.mp hBr).resolve_left (ne_of_gt pos)
      intro i
      refine Fin.cases hu0 ?_ i
      intro j
      exact hzero hr' j
