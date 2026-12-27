import Mathlib

theorem Conjectures.MolsTen.DiffusionNoiseScheduleProductBound : (∀ (n : ℕ) (alpha : Fin n → ℝ), (∀ i, 0 < alpha i) → (∀ i, alpha i ≤ 1) → 0 < ∏ i, alpha i ∧ ∏ i, alpha i ≤ 1 ∧ 0 ≤ 1 - ∏ i, alpha i ∧ 1 - ∏ i, alpha i < 1) := by
  intro n alpha hpos hle
  have hprod_pos : 0 < ∏ i, alpha i := Finset.prod_pos fun i _ => hpos i
  have hprod_le : ∏ i, alpha i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => le_of_lt (hpos i)) (fun i _ => hle i)
  exact ⟨hprod_pos, hprod_le, by linarith, by linarith⟩
