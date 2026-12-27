import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.GroupWithZero.Basic

theorem Conjectures.Goldbach.SurplusAffineMarks : (by
  classical
  exact
    ∀ N n : ℕ, 1 ≤ n → n ≤ N →
      (n.primeFactors.filter fun r => N < r^3).card ≤ 2) := by
  classical
  intro N n hn hnN
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨ha_mem, ha_cube⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb_mem, hb_cube⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc_mem, hc_cube⟩ := Finset.mem_filter.mp hc
  have hsub : ({a, b, c} : Finset ℕ) ⊆ n.primeFactors := by
    simp [Finset.insert_subset_iff, ha_mem, hb_mem, hc_mem]
  have ha_notMem : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
  have hb_notMem : b ∉ ({c} : Finset ℕ) := by simp [hbc]
  have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans
    (Nat.prod_primeFactors_dvd n)
  have hprod : a * (b * c) ∣ n := by
    simpa only [Finset.prod_insert ha_notMem, Finset.prod_insert hb_notMem,
      Finset.prod_singleton] using hd
  have hle : a * (b * c) ≤ N :=
    (Nat.le_of_dvd hn hprod).trans hnN
  have hN : 0 < N := lt_of_lt_of_le (Nat.zero_lt_one.trans_le hn) hnN
  have hbc_cube : N * N < b ^ 3 * c ^ 3 :=
    (mul_lt_mul_of_pos_right hb_cube hN).trans
      (mul_lt_mul_of_pos_left hc_cube (hN.trans hb_cube))
  have hcube : N ^ 3 < (a * (b * c)) ^ 3 := by
    rw [mul_pow, mul_pow]
    calc
      N ^ 3 = N * (N * N) := by simp [pow_succ, mul_assoc]
      _ < a ^ 3 * (N * N) := mul_lt_mul_of_pos_right ha_cube (mul_pos hN hN)
      _ < a ^ 3 * (b ^ 3 * c ^ 3) := mul_lt_mul_of_pos_left hbc_cube (hN.trans ha_cube)
  exact (not_lt_of_ge (pow_le_pow_left₀ (Nat.zero_le _) hle 3)) hcube
