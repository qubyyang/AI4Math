import Mathlib

theorem Conjectures.MolsTen.JacksonNetworkTrafficEquationIdentity : (∀ (n : ℕ) (lam gam : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (rho : ℝ), (∀ i, 0 ≤ lam i) → (∀ i j, 0 ≤ P i j) → (∀ j, lam j = gam j + ∑ i, lam i * P i j) → (∀ i, ∑ j, P i j ≤ rho) → ∑ j, lam j = (∑ j, gam j) + ∑ i, lam i * (∑ j, P i j) ∧ ∑ i, lam i * (∑ j, P i j) ≤ rho * ∑ i, lam i ∧ (1 - rho) * ∑ j, lam j ≤ ∑ j, gam j ∧ ∑ j, ∑ i, lam i * P i j = ∑ i, lam i * (∑ j, P i j)) := by
  intro n lam gam P rho hlam hP htraffic hrho
  have h4 : ∑ j, ∑ i, lam i * P i j = ∑ i, lam i * (∑ j, P i j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  have h1 : ∑ j, lam j = (∑ j, gam j) + ∑ i, lam i * (∑ j, P i j) := by
    calc
      ∑ j, lam j = ∑ j, (gam j + ∑ i, lam i * P i j) :=
        Finset.sum_congr rfl fun j _ => htraffic j
      _ = (∑ j, gam j) + ∑ j, ∑ i, lam i * P i j := by rw [Finset.sum_add_distrib]
      _ = (∑ j, gam j) + ∑ i, lam i * (∑ j, P i j) := by rw [h4]
  have h2 : ∑ i, lam i * (∑ j, P i j) ≤ rho * ∑ i, lam i := by
    calc
      ∑ i, lam i * (∑ j, P i j) ≤ ∑ i, lam i * rho :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrho i) (hlam i)
      _ = (∑ i, lam i) * rho := by rw [← Finset.sum_mul]
      _ = rho * ∑ i, lam i := by rw [mul_comm]
  have h3 : (1 - rho) * ∑ j, lam j ≤ ∑ j, gam j := by linarith
  exact ⟨h1, h2, h3, h4⟩
