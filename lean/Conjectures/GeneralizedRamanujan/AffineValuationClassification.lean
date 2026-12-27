import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Valuation.Discrete.Basic

open IsDedekindDomain

/-- The affine place classification used in C3 of the function-field temperedness
manuscript. Contracting the maximal ideal recovers the affine prime, and
localizing at that prime recovers the valuation subring in the fraction field. -/
theorem Conjectures.GeneralizedRamanujan.AffineValuationClassification : (by
  classical
  exact ∀ (R F : Type) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F], let S := {w : ValuationSubring F // IsDiscreteValuationRing w ∧ ∀ r : R, algebraMap R F r ∈ w}; ∃ e : IsDedekindDomain.HeightOneSpectrum R ≃ S, ∀ P, (e P).val = (P.valuation F).valuationSubring) := by
  classical
  intro R F _ _ _ _ _
  let S := {w : ValuationSubring F // IsDiscreteValuationRing w ∧
    ∀ r : R, algebraMap R F r ∈ w}
  change ∃ e : HeightOneSpectrum R ≃ S, ∀ P, (e P).val = (P.valuation F).valuationSubring
  let forward : HeightOneSpectrum R → S := fun P =>
    ⟨(P.valuation F).valuationSubring, (P.valuation F).valuationSubring_isDiscreteValuationRing,
      fun r => (Valuation.mem_valuationSubring_iff _ _).mpr
        (HeightOneSpectrum.valuation_le_one (K := F) P r)⟩
  have hinj : Function.Injective forward := by
    intro P Q h
    exact HeightOneSpectrum.valuationSubring_valuation_injective (K := F)
      (congrArg Subtype.val h)
  have hsurj : Function.Surjective forward := by
    rintro ⟨w, hw, hR⟩
    let f : R →+* w := (algebraMap R F).codRestrict w hR
    let p : Ideal R := (IsLocalRing.maximalIdeal w).comap f
    have hcenter (r : R) : r ∈ p ↔ algebraMap R F r ∈ w.nonunits :=
      (ValuationSubring.coe_mem_nonunits_iff (A := w) (a := f r)).symm
    have hmax : IsLocalRing.maximalIdeal w ≠ ⊥ :=
      @IsDiscreteValuationRing.not_a_field' w _ _ hw
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff (IsLocalRing.maximalIdeal w)).mp hmax
    have haF0 : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨n, d, hd, hfrac⟩ := IsFractionRing.div_surjective R (a : F)
    have hdF : algebraMap R F d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    have hmul : f d * a = f n := by
      apply Subtype.ext
      change algebraMap R F d * (a : F) = algebraMap R F n
      rw [mul_comm]
      exact (eq_div_iff_mul_eq hdF).mp hfrac.symm
    have hn : n ∈ p := by
      change f n ∈ IsLocalRing.maximalIdeal w
      rw [← hmul]
      exact (IsLocalRing.maximalIdeal w).mul_mem_left (f d) ha
    have hn0 : n ≠ 0 := by
      intro h
      apply haF0
      simpa [h] using hfrac.symm
    let P : HeightOneSpectrum R := ⟨p, inferInstance, (Submodule.ne_bot_iff p).mpr ⟨n, hn, hn0⟩⟩
    have htop : w ≠ ⊤ := by
      intro h
      have hainv : (a : F)⁻¹ ∉ w :=
        ((w.mem_nonunits_iff_or).mp
          ((ValuationSubring.coe_mem_nonunits_iff (A := w)).mpr ha)).resolve_left haF0
      exact hainv (Eq.mpr (congrArg (fun B : ValuationSubring F => (a : F)⁻¹ ∈ B) h)
        (ValuationSubring.mem_top ((a : F)⁻¹)))
    have hle : P.valuationSubringAtPrime F ≤ w := by
      intro x hx
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring (K := F) P] at hx
      obtain ⟨b, s, hxs⟩ := P.exists_primeCompl_mul_eq_of_integer x
        ((Valuation.mem_valuationSubring_iff _ _).mp hx)
      have hs : (s : R) ∉ p := s.property
      have hs0 : algebraMap R F (s : R) ≠ 0 := by
        intro h
        have hs' : (s : R) = 0 :=
          IsFractionRing.injective R F (h.trans (map_zero (algebraMap R F)).symm)
        exact hs (hs'.symm ▸ p.zero_mem)
      have hsinv : (algebraMap R F (s : R))⁻¹ ∈ w := by
        by_contra h
        exact hs ((hcenter s).mpr ((w.mem_nonunits_iff_or).mpr (Or.inr h)))
      have heq : x = algebraMap R F b * (algebraMap R F (s : R))⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hs0).mpr hxs
      rw [heq]
      exact mul_mem (hR b) hsinv
    refine ⟨P, Subtype.ext ?_⟩
    change (P.valuation F).valuationSubring = w
    rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring (K := F) P]
    exact ValuationSubring.eq_of_le_of_ne_top _ hle htop
  exact ⟨Equiv.ofBijective forward ⟨hinj, hsurj⟩, fun _ => rfl⟩
