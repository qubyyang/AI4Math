import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47DuffinSchaefferBakerMinorArcL2Survival : (letI := Classical.propDecidable;
∀ (Q : ℕ) (delta B M_tot M_maj M_min C0 mu X eta : ℝ),
  1 ≤ Q → 0 < delta → 0 < B → 0 < M_tot → 0 ≤ M_maj → 0 ≤ M_min →
  1 ≤ C0 → 2 ≤ mu → 1 < X → 0 < eta → eta < 1 / (mu + 1) →
  (M_tot = M_maj + M_min) →
  (M_maj ≤ (Finset.sum (Finset.Icc 1 Q) (fun q => (Nat.totient q : ℝ) * (2 * delta))) * B ^ 2) →
  (2 * delta * (Q : ℝ) ^ 2 * B ^ 2 ≤ M_tot / 2) →
  (C0 < X ^ (1 - (mu + 1) * eta)) →
  (M_tot / 2 ≤ M_min) ∧ (X ^ (eta - 1) < 1 / (C0 * (X ^ eta) ^ mu))) := by
  intro Q delta B M_tot M_maj M_min C0 mu X eta _hQ hdelta _hB _hMtot _hMmaj _hMmin hC0 _hmu hX
    _heta _heta_ub hsum hMmaj_ub hhalf hC0_lt
  constructor
  · have htot_sum :
        Finset.sum (Finset.Icc 1 Q) (fun q => (Nat.totient q : ℝ) * (2 * delta)) ≤
          2 * delta * (Q : ℝ) ^ 2 := by
      calc
        Finset.sum (Finset.Icc 1 Q) (fun q => (Nat.totient q : ℝ) * (2 * delta))
          ≤ Finset.sum (Finset.Icc 1 Q) (fun _ => (Q : ℝ) * (2 * delta)) := by
              refine Finset.sum_le_sum fun q hq => ?_
              rw [Finset.mem_Icc] at hq
              have hle : (Nat.totient q : ℝ) ≤ (Q : ℝ) := by
                exact_mod_cast (Nat.totient_le q).trans hq.2
              exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (Q : ℝ) * ((Q : ℝ) * (2 * delta)) := by
              simp [Nat.card_Icc]
        _ = 2 * delta * (Q : ℝ) ^ 2 := by ring
    have hMmaj_le : M_maj ≤ 2 * delta * (Q : ℝ) ^ 2 * B ^ 2 :=
      hMmaj_ub.trans (mul_le_mul_of_nonneg_right htot_sum (sq_nonneg B))
    linarith
  · have hXpos : 0 < X := by linarith
    have hXeta_pos : 0 < X ^ eta := Real.rpow_pos_of_pos hXpos eta
    have hXetamu_pos : 0 < (X ^ eta) ^ mu := Real.rpow_pos_of_pos hXeta_pos mu
    have hC0pos : 0 < C0 := by linarith
    have hden_pos : 0 < C0 * (X ^ eta) ^ mu := mul_pos hC0pos hXetamu_pos
    rw [lt_div_iff₀ hden_pos]
    have hfac_pos : 0 < X ^ (eta - 1) * (X ^ eta) ^ mu :=
      mul_pos (Real.rpow_pos_of_pos hXpos (eta - 1)) hXetamu_pos
    have hmul : X ^ (eta - 1) * (C0 * (X ^ eta) ^ mu) <
        X ^ (eta - 1) * (X ^ (1 - (mu + 1) * eta) * (X ^ eta) ^ mu) := by
      have h1 : C0 * (X ^ (eta - 1) * (X ^ eta) ^ mu) <
          X ^ (1 - (mu + 1) * eta) * (X ^ (eta - 1) * (X ^ eta) ^ mu) :=
        mul_lt_mul_of_pos_right hC0_lt hfac_pos
      linarith
    have heq : X ^ (eta - 1) * (X ^ (1 - (mu + 1) * eta) * (X ^ eta) ^ mu) = 1 := by
      rw [← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      have hexp : eta - 1 + (1 - (mu + 1) * eta + eta * mu) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    exact hmul.trans_eq heq
