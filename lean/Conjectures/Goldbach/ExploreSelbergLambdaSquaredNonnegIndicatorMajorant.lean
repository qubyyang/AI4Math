import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreSelbergLambdaSquaredNonnegIndicatorMajorant : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (P : ℕ) (lam : ℕ → ℝ), lam 1 = 1 → (∀ n ∈ A, Nat.Coprime n P → (Finset.sum (Nat.divisors (Nat.gcd n P)) lam) ^ 2 = 1) ∧ (((A.filter (fun n => Nat.Coprime n P)).card : ℝ) ≤ Finset.sum A (fun n => (Finset.sum (Nat.divisors (Nat.gcd n P)) lam) ^ 2))) := by
  intro A P lam hlam1
  have hcop : ∀ n ∈ A, Nat.Coprime n P → (Finset.sum (Nat.divisors (Nat.gcd n P)) lam) ^ 2 = 1 := by
    intro n _ hcop
    rw [hcop.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton, hlam1, one_pow]
  refine ⟨hcop, ?_⟩
  let F : Finset ℕ := @Finset.filter ℕ (fun n => Nat.Coprime n P) (fun _ => Classical.propDecidable _) A
  have hFsum : (F.card : ℝ) = Finset.sum F (fun n => (Finset.sum (Nat.divisors (Nat.gcd n P)) lam) ^ 2) := by
    have h1 : Finset.sum F (fun n => (Finset.sum (Nat.divisors (Nat.gcd n P)) lam) ^ 2) = Finset.sum F (fun _ => (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hn
      exact hcop n hn'.1 hn'.2
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (F.card : ℝ) ≤ _
  rw [hFsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (@Finset.filter_subset _ _ (fun _ => Classical.propDecidable _) A) fun n _ _ => sq_nonneg _
