import Mathlib.Algebra.Polynomial.FieldDivision

open Polynomial in
theorem Conjectures.LanglandsBridges.DanusComplementaryDivisorTangent : (by
  classical
  exact
    ∀ (k : Type) [Field k] (u : Polynomial k) (l : ℕ),
      u.eval 0 ≠ 0 →
      ∀ h : Polynomial k, ∃! a : Polynomial k,
        a.degree < l ∧ Polynomial.X^l ∣ h - u*a) := by
  classical
  intro k inst u l hu h
  let q : Polynomial k := X ^ l
  have hq : q.Monic := monic_X_pow l
  have hqdeg : q.degree = l := degree_X_pow l
  have hnot : ¬ (X : Polynomial k) ∣ u := by
    intro hd
    exact hu ((coeff_zero_eq_eval_zero u).symm.trans (X_dvd_iff.mp hd))
  have hcop : IsCoprime q u := (irreducible_X.coprime_pow_of_not_dvd l hnot).symm
  obtain ⟨s, t, hst⟩ := hcop.symm
  let a := (s * h).modByMonic q
  let d := (s * h).divByMonic q
  have ha : a = s * h - q * d := modByMonic_eq_sub_mul_div (s * h) q
  have hadeg : a.degree < l := by
    simpa only [hqdeg] using degree_modByMonic_lt (s * h) hq
  have hadvd : q ∣ h - u * a := by
    refine ⟨t * h + u * d, ?_⟩
    calc
      h - u * a = (s * u + t * q) * h - u * (s * h - q * d) := by
        rw [hst, one_mul, ha]
      _ = _ := by ring
  refine ⟨a, ⟨hadeg, hadvd⟩, ?_⟩
  rintro b ⟨hbdeg, hbdvd⟩
  have hmul : q ∣ u * (b - a) := by
    have hsub := dvd_sub hadvd hbdvd
    rwa [show (h - u * a) - (h - u * b) = u * (b - a) by ring] at hsub
  have hdeg : (b - a).degree < q.degree := by
    rw [hqdeg]
    exact (degree_sub_le b a).trans_lt (max_lt_iff.mpr ⟨hbdeg, hadeg⟩)
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_left hmul) hdeg)
