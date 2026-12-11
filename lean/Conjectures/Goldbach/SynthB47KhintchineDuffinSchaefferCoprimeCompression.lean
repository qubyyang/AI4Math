import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47KhintchineDuffinSchaefferCoprimeCompression : (letI := Classical.propDecidable;
∀ (psi : ℕ → ℝ) (Q M : ℕ) (c alpha : ℝ),
  (∀ q : ℕ, 0 ≤ psi q) → 2 ≤ Q → 2 ≤ M → 0 < c → 0 < alpha →
  let P : Finset ℕ := (Finset.Icc 1 Q).filter (fun p => Nat.Prime p);
  ((1 : ℝ) / 2 * Finset.sum P (fun p => (p : ℝ) * psi p) ≤ Finset.sum P (fun p => (Nat.totient p : ℝ) * psi p)) ∧
  ((∀ q ∈ Finset.Icc (M + 1) (2 * M), psi q ≤ c / ((q : ℝ) ^ 2 * (Real.log ((q : ℝ) + 2)) ^ alpha)) →
    Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun q => (Nat.totient q : ℝ) * psi q) ≤ c / (Real.log ((M : ℝ) + 2)) ^ alpha)) := by
  intro psi Q M c alpha hpsi _ hM hc halpha P
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [P, Finset.mem_filter] at hp
    have hp_prime : Nat.Prime p := hp.2
    have hphi : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.totient_prime hp_prime, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.2 hp_prime.two_le
    have hcoeff : (1 : ℝ) / 2 * (p : ℝ) ≤ (Nat.totient p : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (hpsi p)
    linarith
  · intro hbound
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) hM)
    have hlogM_pos : 0 < Real.log ((M : ℝ) + 2) := Real.log_pos (by linarith)
    have hpowM_pos : 0 < (Real.log ((M : ℝ) + 2)) ^ alpha := Real.rpow_pos_of_pos hlogM_pos alpha
    have hterm : ∀ q ∈ Finset.Icc (M + 1) (2 * M),
        (Nat.totient q : ℝ) * psi q ≤ c / ((M : ℝ) * (Real.log ((M : ℝ) + 2)) ^ alpha) := by
      intro q hq
      have hMq_nat : M ≤ q := le_trans (Nat.le_succ M) (Finset.mem_Icc.1 hq).1
      have hMq : (M : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 hMq_nat
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hM_pos hMq
      have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 (Nat.totient_le q)
      have hlog_le : Real.log ((M : ℝ) + 2) ≤ Real.log ((q : ℝ) + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hpow_le : (Real.log ((M : ℝ) + 2)) ^ alpha ≤ (Real.log ((q : ℝ) + 2)) ^ alpha :=
        Real.rpow_le_rpow hlogM_pos.le hlog_le halpha.le
      have hpowq_pos : 0 < (Real.log ((q : ℝ) + 2)) ^ alpha := lt_of_lt_of_le hpowM_pos hpow_le
      have h1 : (Nat.totient q : ℝ) * psi q ≤
          (q : ℝ) * (c / ((q : ℝ) ^ 2 * (Real.log ((q : ℝ) + 2)) ^ alpha)) :=
        mul_le_mul hphi_le (hbound q hq) (hpsi q) hq_pos.le
      have h2 : (q : ℝ) * (c / ((q : ℝ) ^ 2 * (Real.log ((q : ℝ) + 2)) ^ alpha)) =
          c / ((q : ℝ) * (Real.log ((q : ℝ) + 2)) ^ alpha) := by
        field_simp [hq_pos.ne', hpowq_pos.ne']
      have hden_le : (M : ℝ) * (Real.log ((M : ℝ) + 2)) ^ alpha ≤
          (q : ℝ) * (Real.log ((q : ℝ) + 2)) ^ alpha :=
        mul_le_mul hMq hpow_le hpowM_pos.le hq_pos.le
      have h3 : c / ((q : ℝ) * (Real.log ((q : ℝ) + 2)) ^ alpha) ≤
          c / ((M : ℝ) * (Real.log ((M : ℝ) + 2)) ^ alpha) :=
        div_le_div_of_nonneg_left hc.le (mul_pos hM_pos hpowM_pos) hden_le
      linarith
    have hcard : (Finset.Icc (M + 1) (2 * M)).card = M := by
      rw [Nat.card_Icc]
      have h1 : 2 * M + 1 - (M + 1) = M := by
        rw [Nat.add_sub_add_right, two_mul, Nat.add_sub_cancel]
      exact h1
    calc Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun q => (Nat.totient q : ℝ) * psi q)
        ≤ Finset.sum (Finset.Icc (M + 1) (2 * M))
            (fun _ => c / ((M : ℝ) * (Real.log ((M : ℝ) + 2)) ^ alpha)) :=
          Finset.sum_le_sum hterm
      _ = (M : ℝ) * (c / ((M : ℝ) * (Real.log ((M : ℝ) + 2)) ^ alpha)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = c / (Real.log ((M : ℝ) + 2)) ^ alpha := by
          field_simp [hM_pos.ne', hpowM_pos.ne']
