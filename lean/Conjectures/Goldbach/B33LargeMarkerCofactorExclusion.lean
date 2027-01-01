import Mathlib

theorem Conjectures.Goldbach.B33LargeMarkerCofactorExclusion : (∀ n m1 m2 a1 a2 d1 d2 U B2 B3 K1 K2 : ℕ,
  Even n → 4 ≤ n → m1 ≤ n → m2 ≤ n →
  U ≤ B2 → B2 ≤ B3 → K1 ≤ K2 →
  B2 < a1 → a1 ≤ B3 → U < m1 / a1 → a1 ∣ m1 → d1 ∣ a1 → d1 ≤ U →
  B2 < a2 → a2 ≤ B3 → U < m2 / a2 → a2 ∣ m2 → d2 ∣ a2 → d2 ≤ U →
  ¬ (min (m1 / a1) (m2 / a2) ≤ K1 ∨ max (m1 / a1) (m2 / a2) ≤ K2) →
  K1 < min (m1 / a1) (m2 / a2) ∧ K2 < max (m1 / a1) (m2 / a2) ∧
  K1 < m1 / a1 ∧ K1 < m2 / a2 ∧
  (K2 < m1 / a1 ∨ K2 < m2 / a2) ∧
  min (m1 / a1) (m2 / a2) ≤ max (m1 / a1) (m2 / a2) ∧
  K1 < max (m1 / a1) (m2 / a2) ∧
  0 < a1 ∧ 0 < a2 ∧ 0 < m1 ∧ 0 < m2 ∧
  1 ≤ d1 ∧ 1 ≤ d2 ∧ d1 < a1 ∧ d2 < a2 ∧
  d1 ∣ m1 ∧ d2 ∣ m2 ∧ a1 ≤ m1 ∧ a2 ≤ m2 ∧ m1 ≤ n ∧ m2 ≤ n ∧
  m1 = a1 * (m1 / a1) ∧ m2 = a2 * (m2 / a2) ∧
  U < m1 / a1 ∧ U < m2 / a2 ∧
  a1 * (K1 + 1) ≤ m1 ∧ a2 * (K1 + 1) ≤ m2 ∧
  (B2 + 1) * (K1 + 1) ≤ m1 ∧ (B2 + 1) * (K1 + 1) ≤ m2) := by
  intro n m1 m2 a1 a2 d1 d2 U B2 B3 K1 K2 _ _ hm1 hm2 hUB _ hK ha1 _ hU1 hv1 hd1 hD1 ha2 _ hU2 hv2 hd2 hD2 h
  have hlo : K1 < min (m1 / a1) (m2 / a2) :=
    lt_of_not_ge (fun hh => h (Or.inl hh))
  have hhi : K2 < max (m1 / a1) (m2 / a2) :=
    lt_of_not_ge (fun hh => h (Or.inr hh))
  have hq1 : K1 < m1 / a1 := lt_of_lt_of_le hlo (min_le_left _ _)
  have hq2 : K1 < m2 / a2 := lt_of_lt_of_le hlo (min_le_right _ _)
  have hq : K2 < m1 / a1 ∨ K2 < m2 / a2 := by
    by_cases hh : K2 < m1 / a1
    · exact Or.inl hh
    · exact Or.inr (lt_of_not_ge (fun hj => (not_le_of_gt hhi) (max_le (le_of_not_gt hh) hj)))
  have hminmax : min (m1 / a1) (m2 / a2) ≤ max (m1 / a1) (m2 / a2) :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  have hap1 : 0 < a1 := by omega
  have hap2 : 0 < a2 := by omega
  have he1 : m1 = a1 * (m1 / a1) := by
    simpa [Nat.mul_comm] using (Nat.mul_div_cancel' hv1).symm
  have he2 : m2 = a2 * (m2 / a2) := by
    simpa [Nat.mul_comm] using (Nat.mul_div_cancel' hv2).symm
  have hp1 : 0 < m1 := by
    rw [he1]
    exact Nat.mul_pos hap1 (by omega)
  have hp2 : 0 < m2 := by
    rw [he2]
    exact Nat.mul_pos hap2 (by omega)
  have hdp1 : 1 ≤ d1 := by
    by_contra hh
    have hz : d1 = 0 := by omega
    have hz' : a1 = 0 := by simpa [hz] using hd1
    omega
  have hdp2 : 1 ≤ d2 := by
    by_contra hh
    have hz : d2 = 0 := by omega
    have hz' : a2 = 0 := by simpa [hz] using hd2
    omega
  have hb1 : a1 * (K1 + 1) ≤ m1 :=
    he1.symm ▸ Nat.mul_le_mul_left a1 (by omega)
  have hb2 : a2 * (K1 + 1) ≤ m2 :=
    he2.symm ▸ Nat.mul_le_mul_left a2 (by omega)
  exact ⟨hlo, hhi, hq1, hq2, hq, hminmax, lt_of_le_of_lt hK hhi,
    hap1, hap2, hp1, hp2, hdp1, hdp2, by omega, by omega,
    dvd_trans hd1 hv1, dvd_trans hd2 hv2, Nat.le_of_dvd hp1 hv1,
    Nat.le_of_dvd hp2 hv2, hm1, hm2, he1, he2, hU1, hU2, hb1, hb2,
    le_trans (Nat.mul_le_mul_right (K1 + 1) (by omega)) hb1,
    le_trans (Nat.mul_le_mul_right (K1 + 1) (by omega)) hb2⟩
