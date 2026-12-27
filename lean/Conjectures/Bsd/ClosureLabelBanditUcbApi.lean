import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBanditUcbApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {mu muhat b mustar : ℝ}, 0 ≤ b → muhat - b ≤ mu → mu ≤ muhat + b → mustar ≤ muhat + b → mustar - mu ≤ 2 * b ∧ 0 ≤ muhat + b - mu ∧ muhat + b - mu ≤ 2 * b) ∧ (∀ {eps k : ℝ}, 0 ≤ eps → eps ≤ 1 → 1 ≤ k → ((1 - eps) + eps / k) + (k - 1) * (eps / k) = 1 ∧ eps / k ≤ (1 - eps) + eps / k ∧ (1 - eps) + eps / k ≤ 1 ∧ 0 ≤ eps / k) ∧ (∀ {T n1 n2 mu1 mu2 mustar : ℝ}, n1 + n2 = T → T * mustar - (n1 * mu1 + n2 * mu2) = n1 * (mustar - mu1) + n2 * (mustar - mu2) ∧ (mu1 ≤ mustar → mu2 ≤ mustar → 0 ≤ n1 → 0 ≤ n2 → 0 ≤ n1 * (mustar - mu1) + n2 * (mustar - mu2))) ∧ (∀ {C n : ℝ}, 0 ≤ C → 0 < n → C / (2 * n) = (C / n) / 2 ∧ C / (4 * n) = (C / n) / 4 ∧ C / (2 * n) ≤ C / n ∧ 0 ≤ C / n))) := by
  intro R ringR metricR α β instα instβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro mu muhat b mustar hb hlo hhi hstar
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro eps k heps heps_one hk
    have hk_pos : 0 < k := by linarith
    have hdiv : eps / k ≤ eps := by
      apply (div_le_iff₀ hk_pos).2
      have hprod := mul_nonneg heps (sub_nonneg.mpr hk)
      nlinarith only [hprod]
    refine ⟨?_, by linarith, by linarith, div_nonneg heps hk_pos.le⟩
    field_simp [ne_of_gt hk_pos] <;> ring
  · intro T n1 n2 mu1 mu2 mustar hT
    constructor
    · rw [← hT]
      ring
    · intro hmu1 hmu2 hn1 hn2
      exact add_nonneg (mul_nonneg hn1 (sub_nonneg.mpr hmu1))
        (mul_nonneg hn2 (sub_nonneg.mpr hmu2))
  · intro C n hC hn
    have hn_ne : n ≠ 0 := ne_of_gt hn
    have hhalf : C / (2 * n) = (C / n) / 2 := by
      field_simp [hn_ne] <;> ring
    have hquarter : C / (4 * n) = (C / n) / 4 := by
      field_simp [hn_ne] <;> ring
    have hdiv : 0 ≤ C / n := div_nonneg hC hn.le
    refine ⟨hhalf, hquarter, ?_, hdiv⟩
    rw [hhalf]
    linarith
