import Mathlib

/-- The tensor-spectrum step in the temperedness manuscript
(`function-field-ramanujan-and-reciprocity/04-temperedness/paper.md`):
the power sum of the pairwise products is the product of the two power sums. -/
theorem Conjectures.Langlands.TensorSpectrum : (by
  classical
  exact ∀ (n m k : ℕ) (a : Fin n → ℂ) (b : Fin m → ℂ), 0 < k → (∑ p : Fin n × Fin m, (a p.1*b p.2)^k)=(∑ i, a i^k)*(∑ j, b j^k)) := by
  classical
  intro n m k a b _hk
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  simp only [mul_pow]
