import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

open Ideal NumberField

theorem Conjectures.Goldbach.AntCycloFiveTwoInertNormSixteen : (by
  classical
  exact (Ideal.span ({(2 : NumberField.RingOfIntegers (CyclotomicField 5 ℚ))} :
      Set (NumberField.RingOfIntegers (CyclotomicField 5 ℚ)))).IsPrime ∧
    (Ideal.span ({(2 : NumberField.RingOfIntegers (CyclotomicField 5 ℚ))} :
      Set (NumberField.RingOfIntegers (CyclotomicField 5 ℚ)))).absNorm = 16) := by
  let K := CyclotomicField 5 ℚ
  have : NeZero (5 : ℚ) := ⟨by decide⟩
  have : IsCyclotomicExtension {5} ℚ K :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  let R := RingOfIntegers K
  let I : Ideal R := span {(2 : R)}
  let p : Ideal ℤ := span {(2 : ℤ)}
  change I.IsPrime ∧ I.absNorm = 16
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : p.IsPrime := (span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).2
    (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have : p.IsMaximal := IsPrime.isMaximal inferInstance
    (span_singleton_eq_bot.not.mpr (by decide : (2 : ℤ) ≠ 0))
  obtain ⟨P, hPmax, hPover⟩ := exists_maximal_ideal_liesOver_of_isIntegral p (S := R)
  have : P.IsPrime := hPmax.isPrime
  have : P.LiesOver p := hPover
  have horder : orderOf (2 : ZMod 5) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hdegree : P.inertiaDeg ℤ = 4 := by
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 2 K P
      (by decide : ¬ (2 : ℕ) ∣ 5)]
    exact horder
  have hPnorm : P.absNorm = 16 := by
    rw [← pow_inertiaDeg 2 P, hdegree]
    rfl
  have hInorm : I.absNorm = 16 := by
    change (span {((2 : ℕ) : R)}).absNorm = 16
    rw [absNorm_span_natCast, RingOfIntegers.rank,
      IsCyclotomicExtension.Rat.finrank 5 K]
    decide
  have hle : I ≤ P := by
    have hm : p.map (algebraMap ℤ R) ≤ P :=
      map_le_iff_le_comap.mpr ((liesOver_iff P p).mp hPover).le
    simpa [p, I, map_span] using hm
  obtain ⟨J, hJ⟩ := (dvd_iff_le.mpr hle : P ∣ I)
  have hJnorm : 16 = 16 * J.absNorm := by
    simpa [hInorm, hPnorm] using congrArg Ideal.absNorm hJ
  have hJtop : J = ⊤ := absNorm_eq_one_iff.mp (by omega)
  rw [hJtop, ← Ideal.one_eq_top, mul_one] at hJ
  exact ⟨hJ ▸ inferInstance, hInorm⟩
