import Mathlib

theorem Conjectures.MolsTen.ViterbiPathProductBound : (∀ (n : ℕ) (a b : Fin n → ℝ) (c : ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ 1) → 0 ≤ c → c ≤ 1 → 0 ≤ (∏ i, a i) * ∏ i, b i ∧ (∏ i, a i) * ∏ i, b i ≤ 1 ∧ ∏ i, (a i * b i) = (∏ i, a i) * ∏ i, b i ∧ c * ∏ i, a i ≤ ∏ i, a i ∧ ∏ i, (c * a i) = c ^ n * ∏ i, a i ∧ ∏ i, (a i * b i) ≤ ∏ i, a i) := by
  intro n a b c ha0 ha1 hb0 hb1 hc0 hc1
  have hpa0 : 0 ≤ ∏ i, a i := Finset.prod_nonneg (fun i _ => ha0 i)
  have hpb0 : 0 ≤ ∏ i, b i := Finset.prod_nonneg (fun i _ => hb0 i)
  have hpa1 : ∏ i, a i ≤ 1 := Finset.prod_le_one₀ (fun i _ => ha0 i) (fun i _ => ha1 i)
  have hpb1 : ∏ i, b i ≤ 1 := Finset.prod_le_one₀ (fun i _ => hb0 i) (fun i _ => hb1 i)
  have hmul_eq : ∏ i, (a i * b i) = (∏ i, a i) * ∏ i, b i := Finset.prod_mul_distrib
  have hcpa : c * (∏ i, a i) ≤ ∏ i, a i := by
    calc
      c * (∏ i, a i) ≤ 1 * (∏ i, a i) := mul_le_mul_of_nonneg_right hc1 hpa0
      _ = ∏ i, a i := one_mul _
  have hca_eq : ∏ i, (c * a i) = c ^ n * ∏ i, a i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlast : ∏ i, (a i * b i) ≤ ∏ i, a i := by
    rw [hmul_eq]
    calc
      (∏ i, a i) * ∏ i, b i ≤ (∏ i, a i) * 1 := mul_le_mul_of_nonneg_left hpb1 hpa0
      _ = ∏ i, a i := mul_one _
  have hprod_le : (∏ i, a i) * ∏ i, b i ≤ 1 := by
    calc
      (∏ i, a i) * ∏ i, b i ≤ (∏ i, a i) * 1 := mul_le_mul_of_nonneg_left hpb1 hpa0
      _ = ∏ i, a i := mul_one _
      _ ≤ 1 := hpa1
  exact ⟨mul_nonneg hpa0 hpb0, hprod_le, hmul_eq, hcpa, hca_eq, hlast⟩
