import Mathlib

theorem Conjectures.CenterManuscripts.HqqContactDivisibility : (by
  classical
  exact let G := fun x : ℚ => (x^2-1)*(x^2-9)*(x^2-25); let M : ℚ → ℕ := fun x : ℚ => ∏ p ∈ ((G x).num.natAbs.primeFactors.filter fun p => 25 < p ∧ Odd ((G x).num.natAbs.factorization p)), p; let test := fun (g u : ℚ) => ∃ s t z : ℚ, (g-u^2)*(1-g^2*s^4)*(1-g^2*t^4)=g*z^2; (∀ c : ℚ, c ≠ 0 → (∃ s t z : ℚ, (1-c)*(s^4-c^2)*(t^4-c^2)=z^2) → IsSquare c.den) → ∀ x u : ℚ, u ≠ 0 → test (G x) u → G x ≠ 0 ∧ M x ∣ u.num.natAbs) := by
  classical
  intro G M test hSquare x u hu htest
  let g : ℚ := G x
  change ∃ s t z : ℚ, (g - u ^ 2) * (1 - g ^ 2 * s ^ 4) *
    (1 - g ^ 2 * t ^ 4) = g * z ^ 2 at htest
  obtain ⟨s, t, z, htest⟩ := htest
  have hg : g ≠ 0 := by
    intro hg0
    have hneg : -(u ^ 2) = 0 := by simpa [hg0] using htest
    exact (pow_ne_zero 2 hu) (neg_eq_zero.mp hneg)
  let c : ℚ := u ^ 2 / g
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero 2 hu) hg
  have hcTest : ∃ a b w : ℚ, (1 - c) * (a ^ 4 - c ^ 2) * (b ^ 4 - c ^ 2) = w ^ 2 := by
    refine ⟨u * s, u * t, z * c ^ 2, ?_⟩
    have hcOne : 1 - c = (g - u ^ 2) / g := by
      dsimp only [c]
      field_simp [hg] <;> ring
    have hcFactor (r : ℚ) : (u * r) ^ 4 - c ^ 2 =
        -(c ^ 2) * (1 - g ^ 2 * r ^ 4) := by
      dsimp only [c]
      field_simp [hg] <;> ring
    rw [hcOne, hcFactor s, hcFactor t]
    calc
      (g - u ^ 2) / g * (-(c ^ 2) * (1 - g ^ 2 * s ^ 4)) *
          (-(c ^ 2) * (1 - g ^ 2 * t ^ 4)) =
          ((g - u ^ 2) * (1 - g ^ 2 * s ^ 4) * (1 - g ^ 2 * t ^ 4)) *
            (c ^ 4 / g) := by ring
      _ = (z * c ^ 2) ^ 2 := by
        rw [htest]
        field_simp [hg] <;> ring
  have hcDen : IsSquare c.den := hSquare c hc hcTest
  let contacts := g.num.natAbs.primeFactors.filter
    (fun p => 25 < p ∧ Odd (g.num.natAbs.factorization p))
  change g ≠ 0 ∧ (∏ p ∈ contacts, p) ∣ u.num.natAbs
  refine ⟨hg, ?_⟩
  have hsubset : contacts ⊆ u.num.natAbs.primeFactors := by
    intro p hpContact
    change p ∈ g.num.natAbs.primeFactors.filter
      (fun q => 25 < q ∧ Odd (g.num.natAbs.factorization q)) at hpContact
    obtain ⟨hpMem, _, hpOdd⟩ := Finset.mem_filter.mp hpContact
    obtain ⟨hp, hpg, hgNum⟩ := Nat.mem_primeFactors.mp hpMem
    haveI : Fact p.Prime := ⟨hp⟩
    refine hp.mem_primeFactors ?_ (by simpa using Rat.num_ne_zero.mpr hu)
    by_contra hpu
    have hgDenNot : ¬ p ∣ g.den := by
      intro h
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpg h g.reduced
    have hgVal : padicValRat p g = (g.num.natAbs.factorization p : ℤ) := by
      rw [padicValRat_def, padicValInt, multiplicity_eq_zero_of_not_dvd hgDenNot,
        ← Nat.factorization_def g.num.natAbs hp, Nat.cast_zero, sub_zero]
    have huVal : padicValRat p u ≤ 0 := by
      rw [padicValRat_def, padicValInt, multiplicity_eq_zero_of_not_dvd hpu]
      omega
    have hcVal : padicValRat p c = 2 * padicValRat p u - padicValRat p g := by
      change padicValRat p (u ^ 2 / g) = _
      rw [padicValRat.div (pow_ne_zero 2 hu) hg, padicValRat.pow] <;> norm_num
    have hgPos := hp.factorization_pos_of_dvd hgNum hpg
    have hcNeg : padicValRat p c < 0 := by omega
    have hcNumZero : padicValInt p c.num = 0 := by
      rcases Rat.num_or_den_zero_padicVal c hp with h | h
      · exact h
      · rw [padicValRat_def, h] at hcNeg
        omega
    have hcEven : Even (multiplicity p c.den) := by
      rw [← Nat.factorization_def c.den hp]
      exact Nat.isSquare_iff_even_factorization.mp hcDen p hp
    have hcValNegDen : padicValRat p c = -(multiplicity p c.den : ℤ) := by
      rw [padicValRat_def, hcNumZero, Nat.cast_zero, zero_sub]
    obtain ⟨k, hk⟩ := hpOdd
    obtain ⟨l, hl⟩ := hcEven
    omega
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsubset).trans
    (Nat.prod_primeFactors_dvd _)
