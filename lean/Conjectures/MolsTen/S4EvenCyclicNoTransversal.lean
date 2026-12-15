import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

theorem Conjectures.MolsTen.S4EvenCyclicNoTransversal : (by
  classical
  exact (∀ (k : ℕ) (hk : 0 < k) (σ : Fin (2 * k) → Fin (2 * k)),
    Function.Bijective σ → ¬ Function.Bijective (fun r : Fin (2 * k) => (⟨(r.val + (σ r).val) % (2 * k), Nat.mod_lt _ (Nat.mul_pos (by decide) hk)⟩ : Fin (2 * k))))) := by
  classical
  intro k hk σ hσ hτ
  let τ : Fin (2 * k) → Fin (2 * k) := fun r =>
    ⟨(r.val + (σ r).val) % (2 * k), Nat.mod_lt _ (Nat.mul_pos (by decide) hk)⟩
  let total : ℕ := ∑ r : Fin (2 * k), r.val
  let quotients : ℕ := ∑ r : Fin (2 * k), (r.val + (σ r).val) / (2 * k)
  have hcols : (∑ r : Fin (2 * k), (σ r).val) = total :=
    hσ.sum_comp Fin.val
  have hsymbols : (∑ r : Fin (2 * k), (τ r).val) = total :=
    hτ.sum_comp Fin.val
  have hsplit : total + (2 * k) * quotients = total + total := by
    calc
      _ = ∑ r : Fin (2 * k),
          ((τ r).val + (2 * k) * ((r.val + (σ r).val) / (2 * k))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsymbols]
      _ = ∑ r : Fin (2 * k), (r.val + (σ r).val) :=
        Finset.sum_congr rfl fun r _ => Nat.mod_add_div _ _
      _ = _ := by rw [Finset.sum_add_distrib, hcols]
  have htotal : (2 * k) * quotients = total := Nat.add_left_cancel hsplit
  have hgauss : total * 2 = (2 * k) * (2 * k - 1) := by
    change (∑ r : Fin (2 * k), r.val) * 2 = _
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id_mul_two]
  have hparity : quotients * 2 = 2 * k - 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos Nat.zero_lt_two hk)
    rw [← Nat.mul_assoc, htotal, hgauss]
  omega
