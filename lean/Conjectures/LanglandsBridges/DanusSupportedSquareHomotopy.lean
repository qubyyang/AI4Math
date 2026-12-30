import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Range

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusSupportedSquareHomotopy : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (d A B H : Module.End k V) (U : Submodule k V),
      d*d = 0 → Commute d A → Commute d B →
      A - B = d*H + H*d → (∀ x ∈ U, B x ∈ U) → LinearMap.range H ≤ U →
      ∀ n : ℕ, let K := ∑ i ∈ Finset.range n, B^i * H * A^(n-1-i)
        A^n - B^n = d*K + K*d ∧ LinearMap.range K ≤ U) := by
  classical
  intro k V _ _ _ d A B H U _ hdA hdB hAB hBU hHU n
  dsimp only
  constructor
  · symm
    calc
      _ = ∑ i ∈ Finset.range n,
          (d * (B ^ i * H * A ^ (n - 1 - i)) + (B ^ i * H * A ^ (n - 1 - i)) * d) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
      _ = ∑ i ∈ Finset.range n, B ^ i * (A - B) * A ^ (n - 1 - i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        let p := n - 1 - i
        change d * (B ^ i * H * A ^ p) + (B ^ i * H * A ^ p) * d =
          B ^ i * (A - B) * A ^ p
        have hleft : d * (B ^ i * H * A ^ p) = B ^ i * (d * H) * A ^ p := by
          rw [← mul_assoc d (B ^ i * H) (A ^ p), ← mul_assoc d (B ^ i) H,
            (hdB.pow_right i).eq, mul_assoc (B ^ i) d H]
        have hright : (B ^ i * H * A ^ p) * d = B ^ i * (H * d) * A ^ p := by
          rw [mul_assoc (B ^ i * H) (A ^ p) d, (hdA.pow_right p).symm.eq,
            ← mul_assoc (B ^ i * H) d (A ^ p), mul_assoc (B ^ i) H d]
        rw [hleft, hright, hAB, mul_add, add_mul]
      _ = ∑ i ∈ Finset.range n, (B ^ i * A ^ (n - i) - B ^ (i + 1) * A ^ (n - (i + 1))) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        have hnext : n - 1 - i = n - (i + 1) := by
          rw [Nat.sub_sub, Nat.add_comm 1 i]
        have hprev : n - i = (n - 1 - i) + 1 := by
          rw [hnext, ← Nat.sub_sub]
          exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hi'))).symm
        rw [mul_sub, sub_mul, hprev, pow_succ' A, pow_succ B,
          ← mul_assoc (B ^ i) A, ← hnext]
      _ = A ^ n - B ^ n := by
        simpa only [Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one] using
          (Finset.sum_range_sub' (fun i : ℕ => B ^ i * A ^ (n - i)) n)
  · intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    rw [LinearMap.sum_apply]
    refine U.sum_mem ?_
    intro i _
    change (B ^ i) (H ((A ^ (n - 1 - i)) x)) ∈ U
    exact Module.End.pow_apply_mem_of_forall_mem i hBU _
      (hHU (LinearMap.mem_range_self H _))
