import Mathlib

theorem Conjectures.Bsd.DeltaMinNonzeroApi : (∀ (K : Type*) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; Δmin ≠ ⊥ ∧ 0 < Δmin.absNorm ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin)) := by
  intro K _ _ _ W _
  dsimp only
  have hne : (finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) ≠ ⊥ := by
    by_cases h : (Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).Finite
    · rw [finprod_eq_prod _ h]
      exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hpos : 0 < (finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
  refine ⟨hne, hpos, ?_⟩
  exact Nat.finite_of_card_ne_zero (by simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hpos.ne')
