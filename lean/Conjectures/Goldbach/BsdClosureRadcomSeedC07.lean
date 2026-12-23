import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedC07 : (by classical exact ∀ {μ : MeasureTheory.Measure ℝ} {F : ℕ → ℝ → ℝ} {M : ℝ}, (∀ n t, 0 ≤ F n t) → Monotone F → (∀ n, Measurable (F n)) → (∀ n, MeasureTheory.Integrable (F n) μ) → (∀ n, (∫ t, F n t ∂μ) ≤ M) → ∃ H, (∀ t, 0 ≤ H t) ∧ MeasureTheory.Integrable H μ ∧ (∫ t, H t ∂μ) ≤ M ∧ ∀ᵐ t ∂μ, ∀ n, F n t ≤ H t) := by
  intro μ F M hnonneg hmono hmeas hint hbound
  have hM_nonneg : 0 ≤ M := le_trans (MeasureTheory.integral_nonneg (hnonneg 0)) (hbound 0)
  let G : ℝ → ENNReal := fun t => ⨆ n, ENNReal.ofReal (F n t)
  have hG_meas : Measurable G := Measurable.iSup (fun n => (hmeas n).ennreal_ofReal)
  have hF_mono : Monotone (fun n t => ENNReal.ofReal (F n t)) := fun m n hmn t =>
    ENNReal.ofReal_le_ofReal (hmono hmn t)
  have hlint_le : ∫⁻ t, G t ∂μ ≤ ENNReal.ofReal M := by
    change ∫⁻ t, ⨆ n, ENNReal.ofReal (F n t) ∂μ ≤ ENNReal.ofReal M
    rw [MeasureTheory.lintegral_iSup (fun n => (hmeas n).ennreal_ofReal) hF_mono]
    refine iSup_le (fun n => ?_)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint n)
      (Filter.Eventually.of_forall (hnonneg n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hlint_ne_top : ∫⁻ t, G t ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le
  have hG_lt : ∀ᵐ t ∂μ, G t < ⊤ := MeasureTheory.ae_lt_top hG_meas hlint_ne_top
  have hH_int : MeasureTheory.Integrable (fun t => (G t).toReal) μ := by
    refine ⟨hG_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
    exact lt_of_le_of_lt (MeasureTheory.lintegral_mono (fun _ => ENNReal.ofReal_toReal_le)) hlint_ne_top.lt_top
  refine ⟨fun t => (G t).toReal, fun _ => ENNReal.toReal_nonneg, hH_int, ?_, ?_⟩
  · have h1 : ENNReal.ofReal (∫ t, (G t).toReal ∂μ) = ∫⁻ t, ENNReal.ofReal (G t).toReal ∂μ :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hH_int
        (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    have h2 : ∫⁻ t, ENNReal.ofReal (G t).toReal ∂μ ≤ ∫⁻ t, G t ∂μ :=
      MeasureTheory.lintegral_mono (fun _ => ENNReal.ofReal_toReal_le)
    have h3 : ENNReal.ofReal (∫ t, (G t).toReal ∂μ) ≤ ENNReal.ofReal M :=
      h1.le.trans (h2.trans hlint_le)
    exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp h3
  · filter_upwards [hG_lt] with t ht n
    have hle : ENNReal.ofReal (F n t) ≤ G t := le_iSup (fun m => ENNReal.ofReal (F m t)) n
    have := ENNReal.toReal_mono ht.ne hle
    rwa [ENNReal.toReal_ofReal (hnonneg n t)] at this
