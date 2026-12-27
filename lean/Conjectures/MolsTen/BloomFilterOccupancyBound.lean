import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic

theorem Conjectures.MolsTen.BloomFilterOccupancyBound : (∀ (m : ℝ) (t s : ℕ), 1 < m → t ≤ s → 0 ≤ (1 - 1 / m) ^ t ∧ (1 - 1 / m) ^ t ≤ 1 ∧ (1 - 1 / m) ^ s ≤ (1 - 1 / m) ^ t ∧ 0 ≤ m * (1 - (1 - 1 / m) ^ t) ∧ m * (1 - (1 - 1 / m) ^ t) ≤ m) := by
  intro m t s hm hts
  have hm_pos : 0 < m := lt_trans zero_lt_one hm
  have hbase_nonneg : 0 ≤ 1 - 1 / m :=
    sub_nonneg.mpr ((div_le_one₀ hm_pos).mpr hm.le)
  have hbase_le_one : 1 - 1 / m ≤ 1 :=
    sub_le_self _ (div_nonneg zero_le_one hm_pos.le)
  have hpow_nonneg : 0 ≤ (1 - 1 / m) ^ t := pow_nonneg hbase_nonneg t
  have hpow_le_one : (1 - 1 / m) ^ t ≤ 1 := pow_le_one₀ hbase_nonneg hbase_le_one
  refine ⟨hpow_nonneg, hpow_le_one, pow_le_pow_of_le_one hbase_nonneg hbase_le_one hts,
    mul_nonneg hm_pos.le (sub_nonneg.mpr hpow_le_one), ?_⟩
  calc
    m * (1 - (1 - 1 / m) ^ t) ≤ m * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hpow_nonneg) hm_pos.le
    _ = m := mul_one m
