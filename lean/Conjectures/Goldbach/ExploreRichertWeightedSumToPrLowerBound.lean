import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    (∏ p ∈ n.primeFactors, p) = n := by
  have h1 : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    have h0 := Nat.prod_factorization_pow_eq_self hn
    simpa [Finsupp.prod, Nat.support_factorization] using h0
  refine Eq.trans ?_ h1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_mem : Nat.Prime p ∧ p ∣ n ∧ n ≠ 0 := Nat.mem_primeFactors.1 hp
  have hle : n.factorization p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ n.factorization p := by omega
    have hdvd : p ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd n p)
    have hdvd' : p * p ∣ n := by simpa [sq] using hdvd
    exact hp_mem.1.ne_one (Nat.isUnit_iff.1 (hsq p hdvd'))
  have hne : n.factorization p ≠ 0 := by
    exact Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])
  have heq : n.factorization p = 1 := by omega
  rw [heq, pow_one]

theorem Conjectures.Goldbach.ExploreRichertWeightedSumToPrLowerBound : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (r : ℕ) (y : ℝ),
  1 ≤ r → 2 ≤ y →
  (∀ n ∈ A, 2 ≤ n ∧ Squarefree n ∧ (n : ℝ) < y ^ r) →
  (∑ n ∈ A,
    (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
      (1 - Real.log (p : ℝ) / Real.log y))) ≤
    ((A.filter (fun n : ℕ => n.primeFactors.card ≤ r)).card : ℝ)) := by
  intro A r y _hr hy hA
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hterm :
      ∀ n ∈ A,
        (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
            (1 - Real.log (p : ℝ) / Real.log y)) ≤
          if n.primeFactors.card ≤ r then (1 : ℝ) else 0 := by
    intro n hnA
    rcases hA n hnA with ⟨hn2, hsq, hny⟩
    set S := n.primeFactors
    set S₁ := S.filter (fun p : ℕ => (p : ℝ) < y)
    by_cases hcard : S.card ≤ r
    · simp only [hcard, ↓reduceIte]
      have hnonneg : 0 ≤ ∑ p ∈ S₁, (1 - Real.log (p : ℝ) / Real.log y) := by
        refine Finset.sum_nonneg fun p hp => ?_
        have hp' : p ∈ S ∧ (p : ℝ) < y := by
          simpa [S₁] using hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          have hp2 : Nat.Prime p := (Nat.mem_primeFactors.1 hp'.1).1
          exact_mod_cast hp2.pos
        have hlogp : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp_pos (le_of_lt hp'.2)
        have hdiv : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy).2 hlogp
        linarith
      linarith
    · simp only [hcard, ↓reduceIte]
      have hcard_ge : (r : ℝ) + 1 ≤ (S.card : ℝ) := by
        have : r + 1 ≤ S.card := by omega
        exact_mod_cast this
      have hsum_le :
          (∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y)) ≤
            ∑ p ∈ S₁, (1 - Real.log (p : ℝ) / Real.log y) := by
        have hsub : S₁ ⊆ S := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hsub]
        have hsdiff_nonpos : ∑ p ∈ S \ S₁, (1 - Real.log (p : ℝ) / Real.log y) ≤ 0 := by
          refine Finset.sum_nonpos fun p hp => ?_
          rw [Finset.mem_sdiff] at hp
          have hnotlt : ¬ ((p : ℝ) < y) := by
            intro hlt
            apply hp.2
            exact Finset.mem_filter.2 ⟨hp.1, hlt⟩
          have hyle : y ≤ (p : ℝ) := le_of_not_gt hnotlt
          have hlogy_le : Real.log y ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by linarith) hyle
          have hdiv : 1 ≤ Real.log (p : ℝ) / Real.log y := (one_le_div hlogy).2 hlogy_le
          linarith
        linarith
      have hprod : (∏ p ∈ S, (p : ℝ)) = (n : ℝ) := by
        have hnat := prod_primeFactors_eq_of_squarefree (by omega) hsq
        simpa [S, Nat.cast_prod] using congrArg (Nat.cast (R := ℝ)) hnat
      have hlog_sum : (∑ p ∈ S, Real.log (p : ℝ)) = Real.log (n : ℝ) := by
        rw [← Real.log_prod, hprod]
        intro p hp
        have hp2 : Nat.Prime p := (Nat.mem_primeFactors.1 hp).1
        exact_mod_cast hp2.ne_zero
      have hsum_eval :
          (∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y)) =
            (S.card : ℝ) - Real.log (n : ℝ) / Real.log y := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div,
            hlog_sum]
      have hlogn_lt : Real.log (n : ℝ) < (r : ℝ) * Real.log y := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hlt : Real.log (n : ℝ) < Real.log (y ^ r) := Real.log_lt_log hn_pos hny
        rwa [Real.log_pow] at hlt
      have hdiv_lt : Real.log (n : ℝ) / Real.log y < (r : ℝ) :=
        (div_lt_iff₀ hlogy).2 hlogn_lt
      linarith
  have hle :
      (∑ n ∈ A,
          (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
            (1 - Real.log (p : ℝ) / Real.log y))) ≤
        ((A.filter (fun n : ℕ => n.primeFactors.card ≤ r)).card : ℝ) := by
    calc
      (∑ n ∈ A,
          (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
            (1 - Real.log (p : ℝ) / Real.log y)))
          ≤ ∑ n ∈ A, (if n.primeFactors.card ≤ r then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
      _ = ((A.filter (fun n : ℕ => n.primeFactors.card ≤ r)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_eq :
      (@Finset.filter ℕ (fun n : ℕ => n.primeFactors.card ≤ r)
          (fun n => Classical.propDecidable (n.primeFactors.card ≤ r)) A).card =
        (A.filter (fun n : ℕ => n.primeFactors.card ≤ r)).card :=
    congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  rw [hcard_eq]
  exact hle
