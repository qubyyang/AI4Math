import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

theorem Conjectures.Goldbach.SynthB49DeligneSquarefreeDivisorDomination : (letI := Classical.propDecidable;
∀ (S : Finset ℕ) (f : ℕ → ℝ),
  (∀ p : ℕ, Nat.Prime p → |f p| ≤ 2) →
  (∀ n ∈ S, Squarefree n ∧ 0 < n ∧ |f n| = Finset.prod n.primeFactors (fun p => |f p|)) →
  (∀ n ∈ S, |f n| ≤ (2 : ℝ) ^ n.primeFactors.card) ∧
  ((Finset.sum S (fun n => |f n|)) ^ 2 ≤ (S.card : ℝ) * Finset.sum S (fun n => (4 : ℝ) ^ n.primeFactors.card))) := by
  intro S f hfp hS
  have hdom : ∀ n ∈ S, |f n| ≤ (2 : ℝ) ^ n.primeFactors.card := by
    intro n hn
    rw [(hS n hn).2.2]
    have hbound : ∀ s : Finset ℕ, (∀ p ∈ s, |f p| ≤ 2) →
        Finset.prod s (fun p => |f p|) ≤ (2 : ℝ) ^ s.card := by
      intro s
      refine Finset.induction_on s (by simp) fun a t hat ih hs => ?_
      rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
      have ha : |f a| ≤ 2 := hs a (Finset.mem_insert_self a t)
      have ht : Finset.prod t (fun p => |f p|) ≤ (2 : ℝ) ^ t.card :=
        ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hprod0 : 0 ≤ Finset.prod t (fun p => |f p|) :=
        Finset.prod_nonneg fun p _ => abs_nonneg (f p)
      exact mul_le_mul ha ht hprod0 (by norm_num)
    exact hbound n.primeFactors fun p hp => hfp p (Nat.prime_of_mem_primeFactors hp)
  refine ⟨hdom, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => |f n|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_le : Finset.sum S (fun n => |f n| ^ 2) ≤
      Finset.sum S (fun n => (4 : ℝ) ^ n.primeFactors.card) := by
    refine Finset.sum_le_sum fun n hn => ?_
    calc
      |f n| ^ 2 ≤ ((2 : ℝ) ^ n.primeFactors.card) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg (f n)) (hdom n hn) 2
      _ = ((2 : ℝ) ^ 2) ^ n.primeFactors.card := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (4 : ℝ) ^ n.primeFactors.card := by norm_num
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
