import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelCopulaFrechetApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {u v : ℝ}, u * 1 = u ∧ 1 * v = v ∧ u * 0 = 0 ∧ 0 * v = 0) ∧ (∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → max (u + v - 1) 0 ≤ u * v ∧ u * v ≤ min u v) ∧ (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → min u 1 = u ∧ max (u + 1 - 1) 0 = u ∧ min u 0 = 0 ∧ max (u + 0 - 1) 0 = 0) ∧ (∀ {c d : ℝ}, 0 ≤ c → 0 ≤ d → 0 < c + d → (c - d) / (c + d) ≤ 1 ∧ -1 ≤ (c - d) / (c + d) ∧ (c - d) / (c + d) = 1 - 2 * d / (c + d)))) := by
  intro R instRing instMetric α β instα instβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    exact ⟨mul_one u, one_mul v, mul_zero u, zero_mul v⟩
  · intro u v hu hu₁ hv hv₁
    have hprod : 0 ≤ (1 - u) * (1 - v) :=
      mul_nonneg (sub_nonneg.mpr hu₁) (sub_nonneg.mpr hv₁)
    refine ⟨max_le ?_ (mul_nonneg hu hv), le_min ?_ ?_⟩
    · nlinarith only [hprod]
    · simpa only [mul_one] using (mul_le_mul_of_nonneg_left hv₁ hu)
    · simpa only [one_mul] using (mul_le_mul_of_nonneg_right hu₁ hv)
  · intro u hu hu₁
    refine ⟨min_eq_left hu₁, ?_, min_eq_right hu, ?_⟩
    · simpa only [add_sub_cancel_right] using (max_eq_left hu)
    · exact max_eq_right (by linarith only [hu₁])
  · intro c d hc hd hcd
    refine ⟨(div_le_iff₀ hcd).2 ?_, (le_div_iff₀ hcd).2 ?_, ?_⟩
    · linarith only [hd]
    · linarith only [hc]
    · field_simp [ne_of_gt hcd] <;> ring
