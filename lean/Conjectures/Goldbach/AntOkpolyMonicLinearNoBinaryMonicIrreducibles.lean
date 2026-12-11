import Mathlib.NumberTheory.NumberField.Basic

theorem Conjectures.Goldbach.AntOkpolyMonicLinearNoBinaryMonicIrreducibles : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K),
    ¬ ∃ g h : Polynomial (NumberField.RingOfIntegers K),
      g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
      Polynomial.X + Polynomial.C c = g + h) := by
  intro K _ _ c
  rintro ⟨g, h, hg, hh, hgi, hhi, hsum⟩
  have hnonzero : g.leadingCoeff + h.leadingCoeff ≠ 0 := by
    rw [hg.leadingCoeff, hh.leadingCoeff, one_add_one_eq_two]
    exact two_ne_zero
  have hmax : max g.degree h.degree = 1 := by
    rw [← Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero hnonzero, ← hsum,
      Polynomial.degree_X_add_C]
  have degree_one (p : Polynomial (NumberField.RingOfIntegers K))
      (hp : p.Monic) (hi : Irreducible p) (hle : p.degree ≤ 1) : p.natDegree = 1 := by
    have hle' : p.natDegree ≤ 1 := Polynomial.natDegree_le_iff_degree_le.mpr hle
    have hne : p.natDegree ≠ 0 := by
      intro hzero
      exact hi.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hp hzero ▸ isUnit_one)
    omega
  have hg1 := degree_one g hg hgi (by simpa only [hmax] using le_max_left g.degree h.degree)
  have hh1 := degree_one h hh hhi (by simpa only [hmax] using le_max_right g.degree h.degree)
  have hgc : g.coeff 1 = 1 := by rw [← hg1, Polynomial.coeff_natDegree, hg.leadingCoeff]
  have hhc : h.coeff 1 = 1 := by rw [← hh1, Polynomial.coeff_natDegree, hh.leadingCoeff]
  have hleft : (Polynomial.X + Polynomial.C c).coeff 1 = 1 := by simp
  rw [hsum, Polynomial.coeff_add, hgc, hhc] at hleft
  exact one_ne_zero (add_left_cancel (hleft.trans (add_zero 1).symm))
