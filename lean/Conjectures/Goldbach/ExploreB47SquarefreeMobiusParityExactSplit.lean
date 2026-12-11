import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreB47SquarefreeMobiusParityExactSplit : (letI := Classical.propDecidable;
∀ (S : Finset ℕ) (delta : ℝ),
  (∀ n ∈ S, Squarefree n ∧ 0 < n) → 0 ≤ delta →
  let S_even : Finset ℕ := S.filter (fun n => Even n.primeFactors.card);
  let S_odd : Finset ℕ := S.filter (fun n => ¬ Even n.primeFactors.card);
  let M_sum : ℝ := Finset.sum S (fun n => (ArithmeticFunction.moebius n : ℝ));
  (S_even.card + S_odd.card = S.card) ∧
  (M_sum = (S_even.card : ℝ) - (S_odd.card : ℝ)) ∧
  (|M_sum| ≤ delta * (S.card : ℝ) →
    ((1 - delta) / 2) * (S.card : ℝ) ≤ (S_even.card : ℝ) ∧
    ((1 - delta) / 2) * (S.card : ℝ) ≤ (S_odd.card : ℝ) ∧
    (S_even.card : ℝ) ≤ ((1 + delta) / 2) * (S.card : ℝ) ∧
    (S_odd.card : ℝ) ≤ ((1 + delta) / 2) * (S.card : ℝ))) := by
  intro S delta hS _hdelta S_even S_odd M_sum
  have hcard : S_even.card + S_odd.card = S.card := by
    have h := Finset.sum_filter_add_sum_filter_not S
      (fun n : ℕ => Even n.primeFactors.card) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    convert h
  have hmoeb : ∀ n ∈ S,
      (ArithmeticFunction.moebius n : ℝ) = (-1 : ℝ) ^ n.primeFactors.card := by
    intro n hn
    obtain ⟨hsq, hpos⟩ := hS n hn
    have hnodup : n.primeFactorsList.Nodup :=
      (Nat.squarefree_iff_nodup_primeFactorsList hpos.ne').mp hsq
    have hcf : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
      rw [ArithmeticFunction.cardFactors_apply, Nat.primeFactors,
        List.toFinset_card_of_nodup hnodup]
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, hcf]
    push_cast
    rfl
  have hMsum : M_sum = (S_even.card : ℝ) - (S_odd.card : ℝ) := by
    have hsplit :
        Finset.sum S_even (fun n => (ArithmeticFunction.moebius n : ℝ)) +
        Finset.sum S_odd (fun n => (ArithmeticFunction.moebius n : ℝ)) = M_sum := by
      have h := Finset.sum_filter_add_sum_filter_not S
        (fun n : ℕ => Even n.primeFactors.card)
        (fun n => (ArithmeticFunction.moebius n : ℝ))
      convert h
    have heven : Finset.sum S_even (fun n => (ArithmeticFunction.moebius n : ℝ)) =
        (S_even.card : ℝ) := by
      have hterm : ∀ n ∈ S_even, (ArithmeticFunction.moebius n : ℝ) = 1 := by
        intro n hn
        have hmem : n ∈ S ∧ Even n.primeFactors.card := by
          have h := (@Finset.mem_filter ℕ (fun n => Even n.primeFactors.card)
            (fun _ => Classical.propDecidable _) S n).mp hn
          exact h
        rw [hmoeb n hmem.1, hmem.2.neg_one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hodd : Finset.sum S_odd (fun n => (ArithmeticFunction.moebius n : ℝ)) =
        -(S_odd.card : ℝ) := by
      have hterm : ∀ n ∈ S_odd, (ArithmeticFunction.moebius n : ℝ) = -1 := by
        intro n hn
        have hmem : n ∈ S ∧ ¬ Even n.primeFactors.card := by
          have h := (@Finset.mem_filter ℕ (fun n => ¬ Even n.primeFactors.card)
            (fun _ => Classical.propDecidable _) S n).mp hn
          exact h
        have hodd_card : Odd n.primeFactors.card := Nat.not_even_iff_odd.mp hmem.2
        rw [hmoeb n hmem.1, hodd_card.neg_one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    linarith
  refine ⟨hcard, hMsum, ?_⟩
  intro hbound
  have hcardR : (S_even.card : ℝ) + (S_odd.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hcard
  have habs := abs_le.mp hbound
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
