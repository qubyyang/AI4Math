import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreSidonSetMinimalAdditiveEnergyCharacterization : (letI := Classical.propDecidable;
∀ (A : Finset ℕ), let P := A ×ˢ A; let S := P.image (fun p => p.1 + p.2); let r := fun s : ℕ => (P.filter (fun p => p.1 + p.2 = s)).card; (∀ s ∈ S, r s ≤ 2) → Finset.sum S (fun s => (r s : ℝ) ^ 2) ≤ 2 * (A.card : ℝ) ^ 2 ∧ (A.card : ℝ) ^ 2 ≤ 2 * (S.card : ℝ)) := by
  intro A
  dsimp only
  intro hSidon
  set P := A ×ˢ A
  set S := @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (fun p : ℕ × ℕ => p.1 + p.2) P
  set r := fun s : ℕ =>
    (@Finset.filter (ℕ × ℕ) (fun p => p.1 + p.2 = s) (fun p => Classical.propDecidable (p.1 + p.2 = s)) P).card
  have hsum_nat : ∑ s ∈ S, r s = A.card ^ 2 := by
    have hfiber :
        ∑ s ∈ S, r s = P.card :=
      (@Finset.card_eq_sum_card_fiberwise _ _ (fun a b => Classical.propDecidable (a = b))
        (fun p : ℕ × ℕ => p.1 + p.2) P S
        (fun p hp => (@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b))).2 ⟨p, hp, rfl⟩)).symm
    rw [hfiber, Finset.card_product, sq]
  have hsum_real : ∑ s ∈ S, (r s : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast hsum_nat
  constructor
  · calc
      Finset.sum S (fun s => (r s : ℝ) ^ 2)
          ≤ Finset.sum S (fun s => 2 * (r s : ℝ)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hr : (r s : ℝ) ≤ 2 := by exact_mod_cast hSidon s hs
            have hr0 : 0 ≤ (r s : ℝ) := Nat.cast_nonneg _
            nlinarith
      _ = 2 * ∑ s ∈ S, (r s : ℝ) := by rw [← Finset.mul_sum]
      _ = 2 * (A.card : ℝ) ^ 2 := by rw [hsum_real]
  · calc
      (A.card : ℝ) ^ 2 = ∑ s ∈ S, (r s : ℝ) := hsum_real.symm
      _ ≤ ∑ _s ∈ S, (2 : ℝ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            exact_mod_cast hSidon s hs
      _ = 2 * (S.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
