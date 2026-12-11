import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreAdditiveEnergyRepresentationL2CauchyLower : (letI := Classical.propDecidable;
∀ (A : Finset ℕ), let P := A ×ˢ A; let S := P.image (fun p => p.1 + p.2); let r := fun s : ℕ => (P.filter (fun p => p.1 + p.2 = s)).card; Finset.sum S r = A.card ^ 2 ∧ (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * Finset.sum S (fun s => (r s : ℝ) ^ 2)) := by
  intro A P S r
  have hsum : Finset.sum S r = A.card ^ 2 := by
    have hfib : P.card = ∑ s ∈ S, (P.filter (fun p => p.1 + p.2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2) (s := P) (t := S)
        (fun p hp => by
          rw [Finset.mem_coe] at hp ⊢
          convert Finset.mem_image_of_mem (fun p : ℕ × ℕ => p.1 + p.2) hp)
    have hfib' : Finset.sum S r = P.card := by convert hfib.symm
    rw [hfib', Finset.card_product, sq]
  refine ⟨hsum, ?_⟩
  have hsumR : ∑ s ∈ S, (r s : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast hsum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (r s : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsumR] at hcs
  calc (A.card : ℝ) ^ 4
      = ((A.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (S.card : ℝ) * ∑ s ∈ S, (r s : ℝ) ^ 2 := hcs
