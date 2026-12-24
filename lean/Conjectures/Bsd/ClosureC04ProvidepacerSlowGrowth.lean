import Mathlib.Analysis.SpecificLimits.Normed
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Filter

theorem Conjectures.Bsd.ClosureC04ProvidepacerSlowGrowth : (∀ (d H : ℕ) {r : ℝ} (hr : 1 < r) (f : ℕ → ℕ) (hf : 0 < f 0) (hp : ∀ n, f n ≤ (n+1)^d), ∃ n, (f (n+H) : ℝ) < r * f n) := by
  intro d H r hr f hf hp
  by_contra h
  have step (n : ℕ) : r * (f n : ℝ) ≤ f (n + H) :=
    le_of_not_gt fun hn => h ⟨n, hn⟩
  have hr0 : 0 < r := zero_lt_one.trans hr
  have lower (k : ℕ) : r ^ k ≤ (f (k * H) : ℝ) := by
    induction k with
    | zero =>
      rw [pow_zero, zero_mul]
      exact_mod_cast Nat.succ_le_of_lt hf
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (step (k * H))
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d hr).mul_const
    (((H : ℝ) + 1) ^ d)
  rw [zero_mul] at lim
  obtain ⟨k, hk, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  change (k : ℝ) ^ d / r ^ k * ((H : ℝ) + 1) ^ d < 1 at hsmall
  rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hr0 k), one_mul, ← mul_pow] at hsmall
  have hbase : k * H + 1 ≤ k * (H + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left hk _
  have upper : f (k * H) ≤ (k * (H + 1)) ^ d :=
    (hp (k * H)).trans (Nat.pow_le_pow_left hbase d)
  exact (not_lt_of_ge (lower k)) (lt_of_le_of_lt (by exact_mod_cast upper) hsmall)
