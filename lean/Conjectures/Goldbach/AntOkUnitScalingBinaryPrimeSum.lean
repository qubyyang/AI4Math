import Mathlib.NumberTheory.NumberField.Basic

theorem Conjectures.Goldbach.AntOkUnitScalingBinaryPrimeSum : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (u z : NumberField.RingOfIntegers K),
    IsUnit u →
    ((∃ p q : NumberField.RingOfIntegers K, Prime p ∧ Prime q ∧ p + q = z) ↔
     (∃ p q : NumberField.RingOfIntegers K, Prime p ∧ Prime q ∧ p + q = u * z))) := by
  intro K _ _ u z hu
  obtain ⟨u', rfl⟩ := hu
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    refine ⟨(u' : NumberField.RingOfIntegers K) * p, (u' : NumberField.RingOfIntegers K) * q, ?_, ?_, ?_⟩
    · exact ((associated_unit_mul_left p (u' : NumberField.RingOfIntegers K) u'.isUnit).symm).prime hp
    · exact ((associated_unit_mul_left q (u' : NumberField.RingOfIntegers K) u'.isUnit).symm).prime hq
    · rw [← mul_add, hpq]
  · rintro ⟨p, q, hp, hq, hpq⟩
    refine ⟨((u'⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K) * p,
      ((u'⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K) * q, ?_, ?_, ?_⟩
    · exact ((associated_unit_mul_left p ((u'⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K) u'⁻¹.isUnit).symm).prime hp
    · exact ((associated_unit_mul_left q ((u'⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K) u'⁻¹.isUnit).symm).prime hq
    · rw [← mul_add, hpq, Units.inv_mul_cancel_left]
